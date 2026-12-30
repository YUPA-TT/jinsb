#ifndef TERMINUS_KASLR_SLIDE_H
#define TERMINUS_KASLR_SLIDE_H

#include <stdint.h>
#include "kernel_layout.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef void (*KSLideLogCallback)(void *context, const char *message);

typedef enum {
    KSLideStatusPass = 0,
    KSLideStatusNotFound = 1,
    KSLideStatusKernelcacheUnavailable = 2,
    KSLideStatusTriggerUnavailable = 3,
    KSLideStatusError = -1,
} KSLideStatus;

typedef struct {
    uint64_t slide;
    uint64_t staticKernelBase;
    uint64_t runtimeKernelBase;
    KRWKernelLayout kernelLayout;
} KSLideResult;

/* Optional expectation for the kernelcache file. Zero/empty fields are
 * ignored. When set, the file is checked before parsing so that a truncated
 * or wrong-build download is reported as such instead of as a parse failure. */
typedef struct {
    uint64_t expectedSize;
    char expectedSha256[65];
} KSLideKernelcacheExpectation;

KSLideStatus kslide_resolve(const char *kernelcachePath,
                            const char *writableDirectory,
                            unsigned timeoutSeconds,
                            KSLideLogCallback callback,
                            void *callbackContext,
                            KSLideResult *result);

KSLideStatus kslide_resolve_ex(const char *kernelcachePath,
                               const char *writableDirectory,
                               unsigned timeoutSeconds,
                               const KSLideKernelcacheExpectation *expect,
                               KSLideLogCallback callback,
                               void *callbackContext,
                               KSLideResult *result);

const char *kslide_last_reason(void);

#ifdef __cplusplus
}
#endif

#endif
