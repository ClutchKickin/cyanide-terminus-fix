//
//  DSKeepAlive.m
//  Cyanide
//

#import "DSKeepAlive.h"
#import "LogTextView.h"
#import "SettingsViewController.h"
#import "TaskRop/Exception.h"
#import <AVFoundation/AVFoundation.h>
#import <CoreFoundation/CoreFoundation.h>
#import <UIKit/UIKit.h>
#import <mach/mach.h>
#import <os/proc.h>

static AVAudioPlayer *gKeepAlivePlayer;
static BOOL gKeepAliveRunning = NO;
static BOOL gKeepAliveObserversInstalled = NO;
// mtefix13: bounded UIBackgroundTask held across an audio interruption. iOS
// suspends an app whose silent audio was interrupted; keeping the app alive
// for a short window lets Siri / notification sounds / short clips come and
// go without suspending Cyanide (and the parked SpringBoard session) at all.
// Capped well below UIKit's ~30 s background-task watchdog, ended on every
// exit path (interruption ended, foreground, window elapsed, expiry, disable).
static const int64_t kKeepAliveInterruptionGraceSeconds = 25;
static const int kKeepAliveInterruptionGraceRetries = 3;
static UIBackgroundTaskIdentifier gKeepAliveGraceTask = (UIBackgroundTaskIdentifier)-1;
static uint64_t gKeepAliveGraceGeneration = 0;
static dispatch_source_t gKeepAliveMemoryPressureSource = nil;

static NSObject *ds_keepalive_lock(void)
{
    static NSObject *lock = nil;
    static dispatch_once_t onceToken;
    dispatch_once(&onceToken, ^{
        lock = [NSObject new];
    });
    return lock;
}

static void ds_append_u16(NSMutableData *data, uint16_t value)
{
    uint16_t le = CFSwapInt16HostToLittle(value);
    [data appendBytes:&le length:sizeof(le)];
}

static void ds_append_u32(NSMutableData *data, uint32_t value)
{
    uint32_t le = CFSwapInt32HostToLittle(value);
    [data appendBytes:&le length:sizeof(le)];
}

static NSURL *ds_keepalive_wav_url(void)
{
    NSArray<NSURL *> *caches = [[NSFileManager defaultManager] URLsForDirectory:NSCachesDirectory
                                                                      inDomains:NSUserDomainMask];
    NSURL *dir = caches.firstObject ?: [NSURL fileURLWithPath:NSTemporaryDirectory() isDirectory:YES];
    return [dir URLByAppendingPathComponent:@"ds_keepalive_silence.wav"];
}

static BOOL ds_keepalive_ensure_wav(NSURL *url)
{
    if ([[NSFileManager defaultManager] fileExistsAtPath:url.path]) return YES;

    const uint32_t sampleRate = 44100;
    const uint16_t channels = 1;
    const uint16_t bitsPerSample = 16;
    const uint16_t blockAlign = channels * (bitsPerSample / 8);
    const uint32_t durationSeconds = 1;
    const uint32_t dataSize = sampleRate * durationSeconds * blockAlign;
    const uint32_t byteRate = sampleRate * blockAlign;

    NSMutableData *wav = [NSMutableData dataWithCapacity:44 + dataSize];
    [wav appendBytes:"RIFF" length:4];
    ds_append_u32(wav, 36 + dataSize);
    [wav appendBytes:"WAVE" length:4];
    [wav appendBytes:"fmt " length:4];
    ds_append_u32(wav, 16);
    ds_append_u16(wav, 1);
    ds_append_u16(wav, channels);
    ds_append_u32(wav, sampleRate);
    ds_append_u32(wav, byteRate);
    ds_append_u16(wav, blockAlign);
    ds_append_u16(wav, bitsPerSample);
    [wav appendBytes:"data" length:4];
    ds_append_u32(wav, dataSize);
    [wav appendData:[NSMutableData dataWithLength:dataSize]];

    NSError *error = nil;
    if (![wav writeToURL:url options:NSDataWritingAtomic error:&error]) {
        log_user("[WARN] Keep Alive could not create its silent audio file: %s\n",
                 error.localizedDescription.UTF8String);
        return NO;
    }
    return YES;
}

static void ds_keepalive_deactivate_session(void)
{
    [[AVAudioSession sharedInstance] setActive:NO
                                    withOptions:AVAudioSessionSetActiveOptionNotifyOthersOnDeactivation
                                          error:nil];
}

// Arm the AVAudioSession + player. Assumes the global lock is held. On a
// failure after the session was activated it is deactivated again, so a
// failed arm doesn't leave an active playback session with nothing playing.
static BOOL ds_keepalive_arm_locked(void)
{
    NSError *error = nil;
    AVAudioSession *session = [AVAudioSession sharedInstance];
    if (![session setCategory:AVAudioSessionCategoryPlayback
                  withOptions:AVAudioSessionCategoryOptionMixWithOthers
                        error:&error]) {
        log_user("[WARN] Keep Alive audio session failed: %s\n", error.localizedDescription.UTF8String);
        return NO;
    }
    if (![session setActive:YES error:&error]) {
        log_user("[WARN] Keep Alive could not activate audio: %s\n", error.localizedDescription.UTF8String);
        return NO;
    }

    if (!gKeepAlivePlayer) {
        NSURL *url = ds_keepalive_wav_url();
        if (!ds_keepalive_ensure_wav(url)) {
            ds_keepalive_deactivate_session();
            return NO;
        }

        AVAudioPlayer *player = [[AVAudioPlayer alloc] initWithContentsOfURL:url error:&error];
        if (!player) {
            log_user("[WARN] Keep Alive audio player failed: %s\n", error.localizedDescription.UTF8String);
            ds_keepalive_deactivate_session();
            return NO;
        }
        player.numberOfLoops = -1;
        player.volume = 0.0f;
        [player prepareToPlay];
        gKeepAlivePlayer = player;
    }

    if (!gKeepAlivePlayer.isPlaying && ![gKeepAlivePlayer play]) {
        log_user("[WARN] Keep Alive audio player refused to start.\n");
        ds_keepalive_deactivate_session();
        return NO;
    }
    return YES;
}

static void ds_keepalive_grace_end(const char *reason);

static void ds_keepalive_revive(NSString *reason)
{
    @synchronized (ds_keepalive_lock()) {
        if (!gKeepAliveRunning) return;
        if (gKeepAlivePlayer && gKeepAlivePlayer.isPlaying) return;
        if (ds_keepalive_arm_locked()) {
            log_user("[APP] Keep Alive revived (%s).\n", reason.UTF8String);
            // Audio is playing again, so the interruption grace is no longer
            // needed; release it now instead of waiting for the window.
            ds_keepalive_grace_end("keep alive resumed");
        } else {
            log_user("[WARN] Keep Alive revive failed (%s); StatBar updates may pause until app foreground.\n",
                     reason.UTF8String);
        }
    }
}

static void ds_keepalive_rebuild(NSString *reason)
{
    @synchronized (ds_keepalive_lock()) {
        if (!gKeepAliveRunning) return;
        // mediaservicesd restarted — every audio object we hold is invalid.
        [gKeepAlivePlayer stop];
        gKeepAlivePlayer = nil;
        if (ds_keepalive_arm_locked()) {
            log_user("[APP] Keep Alive rebuilt after %s.\n", reason.UTF8String);
        } else {
            log_user("[WARN] Keep Alive rebuild failed after %s.\n", reason.UTF8String);
        }
    }
}

// mtefix13: log-only memory diagnostics. Nothing here changes behavior; it
// records the app's footprint and jetsam headroom at lifecycle and pressure
// events so a future suspension/kill can be explained instead of guessed.
static void ds_log_memory_state(const char *tag)
{
    task_vm_info_data_t vmInfo;
    mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
    kern_return_t kr = task_info(mach_task_self(), TASK_VM_INFO,
                                 (task_info_t)&vmInfo, &count);
    unsigned long long footprintMB =
        (kr == KERN_SUCCESS) ? (vmInfo.phys_footprint >> 20) : 0ULL;
    unsigned long long availableMB =
        (unsigned long long)os_proc_available_memory() >> 20;
    log_user("[APP] Memory %s: footprint=%lluMB available=%lluMB\n",
             tag ?: "state", footprintMB, availableMB);
}

// mtefix13: bounded interruption grace window. Main-queue only (UIKit
// background tasks), guarded by generation so a stale timer/expiry can never
// end a newer task. The timer ends the task at 25 s, before the ~30 s watchdog.
static void ds_keepalive_grace_end(const char *reason)
{
    void (^endTask)(void) = ^{
        @synchronized (ds_keepalive_lock()) {
            if (gKeepAliveGraceTask == UIBackgroundTaskInvalid) return;
            UIBackgroundTaskIdentifier task = gKeepAliveGraceTask;
            gKeepAliveGraceTask = UIBackgroundTaskInvalid;
            gKeepAliveGraceGeneration++;
            [[UIApplication sharedApplication] endBackgroundTask:task];
            log_user("[APP] Interruption grace ended (%s).\n", reason ?: "unknown");
        }
    };

    if ([NSThread isMainThread]) {
        endTask();
    } else {
        dispatch_async(dispatch_get_main_queue(), endTask);
    }
}

static void ds_keepalive_grace_begin(void)
{
    void (^beginTask)(void) = ^{
        @synchronized (ds_keepalive_lock()) {
            if (!gKeepAliveRunning) return;
            if (gKeepAliveGraceTask != UIBackgroundTaskInvalid) {
                // A new interruption began while a window was already held
                // (e.g. Siri, then a video starts playing): release the old
                // task and open a fresh 25 s window from this interruption,
                // so overlapping interruptions get a full window from their
                // latest start. Our own timer and iOS's expiration handler
                // still guarantee the task is always ended.
                UIBackgroundTaskIdentifier previous = gKeepAliveGraceTask;
                gKeepAliveGraceTask = UIBackgroundTaskInvalid;
                gKeepAliveGraceGeneration++;
                [[UIApplication sharedApplication] endBackgroundTask:previous];
                log_user("[APP] Interruption grace restarted for a new interruption.\n");
            }
            UIApplication *app = [UIApplication sharedApplication];
            __block UIBackgroundTaskIdentifier task = UIBackgroundTaskInvalid;
            task = [app beginBackgroundTaskWithName:@"cyanide.keepalive.interruption"
                                  expirationHandler:^{
                dispatch_async(dispatch_get_main_queue(), ^{
                    @synchronized (ds_keepalive_lock()) {
                        if (gKeepAliveGraceTask != task) return;
                        gKeepAliveGraceTask = UIBackgroundTaskInvalid;
                        gKeepAliveGraceGeneration++;
                        [[UIApplication sharedApplication] endBackgroundTask:task];
                        log_user("[WARN] Interruption grace expired by iOS; app may suspend until the interruption ends.\n");
                    }
                });
            }];
            if (task == UIBackgroundTaskInvalid) {
                log_user("[WARN] Interruption grace could not be acquired; app may suspend during the interruption.\n");
                return;
            }
            gKeepAliveGraceTask = task;
            uint64_t generation = ++gKeepAliveGraceGeneration;
            log_user("[APP] Interruption grace started (task=%lu, %llds, keepAlive=%d).\n",
                     (unsigned long)task, (long long)kKeepAliveInterruptionGraceSeconds,
                     ds_keepalive_is_running() ? 1 : 0);
            dispatch_after(dispatch_time(DISPATCH_TIME_NOW,
                                         kKeepAliveInterruptionGraceSeconds * NSEC_PER_SEC),
                           dispatch_get_main_queue(), ^{
                @synchronized (ds_keepalive_lock()) {
                    if (gKeepAliveGraceGeneration != generation || gKeepAliveGraceTask != task) return;
                    gKeepAliveGraceTask = UIBackgroundTaskInvalid;
                    gKeepAliveGraceGeneration++;
                    [[UIApplication sharedApplication] endBackgroundTask:task];
                    log_user("[APP] Interruption grace ended (window elapsed).\n");
                }
            });
        }
    };

    if ([NSThread isMainThread]) {
        beginTask();
    } else {
        dispatch_async(dispatch_get_main_queue(), beginTask);
    }
}

// mtefix13: bounded revive retry for interruption-ended. iOS can still be
// releasing the audio session at the instant the notification fires; retry
// up to kKeepAliveInterruptionGraceRetries times, one second apart.
static void ds_keepalive_revive_with_retry(NSString *reason, int attemptsLeft)
{
    @synchronized (ds_keepalive_lock()) {
        if (!gKeepAliveRunning) return;
        if (gKeepAlivePlayer && gKeepAlivePlayer.isPlaying) return;
        if (ds_keepalive_arm_locked()) {
            log_user("[APP] Keep Alive revived (%s).\n", reason.UTF8String);
            // Audio is actually playing again: only now is the interruption
            // grace no longer needed. If a second interruption is still
            // active the revive fails and the window keeps running.
            ds_keepalive_grace_end("keep alive resumed");
            settings_background_live_arm("Keep Alive resumed");
            return;
        }
        if (attemptsLeft <= 0) {
            log_user("[WARN] Keep Alive revive failed (%s); StatBar updates may pause until app foreground.\n",
                     reason.UTF8String);
            return;
        }
        log_user("[APP] Keep Alive revive retry (%s): %d left.\n", reason.UTF8String, attemptsLeft);
    }
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)NSEC_PER_SEC),
                   dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
        ds_keepalive_revive_with_retry(reason, attemptsLeft - 1);
    });
}

static void ds_keepalive_install_observers_once(void)
{
    if (gKeepAliveObserversInstalled) return;
    gKeepAliveObserversInstalled = YES;

    NSNotificationCenter *nc = [NSNotificationCenter defaultCenter];

    [nc addObserverForName:AVAudioSessionInterruptionNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
        NSNumber *typeNum = note.userInfo[AVAudioSessionInterruptionTypeKey];
        NSNumber *reasonNum = note.userInfo[AVAudioSessionInterruptionReasonKey];
        NSNumber *optionNum = note.userInfo[AVAudioSessionInterruptionOptionKey];
        if (typeNum.unsignedIntegerValue == AVAudioSessionInterruptionTypeBegan) {
            log_user("[APP] Audio interruption began (reason=%lu, options=%lu, keepAlive=%d).\n",
                     (unsigned long)reasonNum.unsignedIntegerValue,
                     (unsigned long)optionNum.unsignedIntegerValue,
                     ds_keepalive_is_running() ? 1 : 0);
            ds_log_memory_state("interruption began");
            // The silent audio stopped: iOS may suspend Cyanide now, so no
            // live-tweak call may be started in the background.
            excport_gate_set_background_live(false);
            ds_keepalive_grace_begin();
        }
        if (typeNum.unsignedIntegerValue == AVAudioSessionInterruptionTypeEnded) {
            log_user("[APP] Audio interruption ended (options=%lu, keepAlive=%d).\n",
                     (unsigned long)optionNum.unsignedIntegerValue,
                     ds_keepalive_is_running() ? 1 : 0);
            // Do NOT end the grace here: with overlapping interruptions iOS can
            // report an end while another interruption is still active. The
            // grace is released by the revive-success path below, or by the
            // 25 s timer / foreground / disable, whichever comes first.
            // iOS posts this when the interrupting audio finishes (call hung up,
            // Siri dismissed, alarm dismissed). Reactivate even if the OS didn't
            // set AVAudioSessionInterruptionOptionShouldResume — silent keepalive
            // doesn't get that hint reliably on iOS 18.
            ds_keepalive_revive_with_retry(@"interruption ended", kKeepAliveInterruptionGraceRetries);
            settings_background_live_arm("Keep Alive resumed");
        }
    }];

    [nc addObserverForName:AVAudioSessionMediaServicesWereResetNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
        (void)note;
        ds_keepalive_rebuild(@"mediaservices reset");
    }];

    [nc addObserverForName:AVAudioSessionRouteChangeNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
        NSNumber *reasonNum = note.userInfo[AVAudioSessionRouteChangeReasonKey];
        AVAudioSessionRouteChangeReason reason =
            (AVAudioSessionRouteChangeReason)reasonNum.unsignedIntegerValue;
        if (reason == AVAudioSessionRouteChangeReasonOldDeviceUnavailable ||
            reason == AVAudioSessionRouteChangeReasonNewDeviceAvailable ||
            reason == AVAudioSessionRouteChangeReasonOverride) {
            // iOS's default is to pause on OldDeviceUnavailable (headphones
            // unplugged, AirPods out of ear). We don't want that for the
            // silent assertion.
            ds_keepalive_revive(@"route change");
        }
    }];

    [nc addObserverForName:UIApplicationDidBecomeActiveNotification
                    object:nil
                     queue:[NSOperationQueue mainQueue]
                usingBlock:^(NSNotification *note) {
        (void)note;
        ds_keepalive_grace_end("app became active");
        ds_keepalive_revive(@"app became active");
    }];

    // mtefix13: log-only memory diagnostics. None of these handlers change
    // behavior; they only record what the system reported.
    [nc addObserverForName:UIApplicationWillEnterForegroundNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
        (void)note;
        ds_keepalive_grace_end("will enter foreground");
        ds_log_memory_state("will enter foreground");
    }];

    [nc addObserverForName:UIApplicationDidEnterBackgroundNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
        (void)note;
        ds_log_memory_state("entered background");
    }];

    [nc addObserverForName:UIApplicationDidReceiveMemoryWarningNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
        (void)note;
        log_user("[WARN] Memory warning received (keepAlive=%d).\n",
                 ds_keepalive_is_running() ? 1 : 0);
        ds_log_memory_state("memory warning");
    }];

    if (!gKeepAliveMemoryPressureSource) {
        dispatch_source_t source = dispatch_source_create(
            DISPATCH_SOURCE_TYPE_MEMORYPRESSURE, 0,
            DISPATCH_MEMORYPRESSURE_WARN | DISPATCH_MEMORYPRESSURE_CRITICAL,
            dispatch_get_global_queue(QOS_CLASS_UTILITY, 0));
        if (source) {
            dispatch_source_set_event_handler(source, ^{
                unsigned long flags = (unsigned long)dispatch_source_get_data(source);
                const char *level = (flags & DISPATCH_MEMORYPRESSURE_CRITICAL) ? "critical"
                                  : (flags & DISPATCH_MEMORYPRESSURE_WARN) ? "warn" : "normal";
                log_user("[APP] Memory pressure %s (flags=%#lx, keepAlive=%d).\n",
                         level, flags, ds_keepalive_is_running() ? 1 : 0);
                ds_log_memory_state(level);
            });
            dispatch_resume(source);
            gKeepAliveMemoryPressureSource = source;
        }
    }
}

void ds_keepalive_apply_enabled(BOOL enabled)
{
    @synchronized (ds_keepalive_lock()) {
        // mtefix13: install the observers on the first call regardless of the
        // setting so the log-only diagnostics (interruption, memory) always run.
        ds_keepalive_install_observers_once();

        if (!enabled) {
            BOOL wasArmed = gKeepAlivePlayer || gKeepAliveRunning;
            [gKeepAlivePlayer stop];
            gKeepAlivePlayer = nil;
            gKeepAliveRunning = NO;
            // Unconditional: an arm that failed part-way (player never built)
            // may still have left the session active.
            ds_keepalive_deactivate_session();
            if (wasArmed) {
                log_user("[APP] Keep Alive disabled; app-side tweak feeds can pause when minimized.\n");
            }
            // @synchronized is recursive on this thread; grace_end only hops
            // to the main queue when called from another thread.
            ds_keepalive_grace_end("keep alive disabled");
            return;
        }

        if (gKeepAliveRunning && gKeepAlivePlayer.isPlaying) return;

        if (!ds_keepalive_arm_locked()) return;

        gKeepAliveRunning = YES;
    }
}

void ds_keepalive_release_idle(void)
{
    @synchronized (ds_keepalive_lock()) {
        if (!gKeepAlivePlayer && !gKeepAliveRunning) return;
        [gKeepAlivePlayer stop];
        gKeepAlivePlayer = nil;
        gKeepAliveRunning = NO;
        ds_keepalive_deactivate_session();
        log_user("[APP] Keep Alive released: nothing needs Cyanide in the background.\n");
    }
}

BOOL ds_keepalive_is_running(void)
{
    @synchronized (ds_keepalive_lock()) {
        return gKeepAliveRunning && gKeepAlivePlayer.isPlaying;
    }
}
