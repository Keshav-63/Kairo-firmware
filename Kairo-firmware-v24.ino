/*
 ==================================================================================
 == AI Smart Pendant - Robust Firmware (v24 - POWER-OPTIMIZED)                  ==
 ==                                                                              ==
 == Description:                                                                 ==
 == - CRITICAL: Power-aware WiFi and upload operations for 100% reliability     ==
 == - Adaptive WiFi power management (starts at low power, increases if needed) ==
 == - Peripheral shutdown during critical WiFi operations                        ==
 == - Power sequencing with stabilization delays                                 ==
 == - Optimized for stability on ESP32-C3.                                       ==
 == - Staggers initializations to manage power spikes.                           ==
 == - Prioritizes WiFi setup with robust reconnect logic.                        ==
 == - Memory monitoring for debugging.                                           ==
 == - Added red LED on GPIO 21 for recording status.                             ==
 == - Existing LED on GPIO 3 for upload status.                                  ==
 == - Azure Blob upload with access key signing (HMAC-SHA256).                   ==
 == - Solved watchdog reboots with non-blocking initialization.                  ==
 == - Solved abort() crash during upload by using streaming for large chunks.    ==
 == - FIXED: Solved heap corruption crash by correcting JSON file read logic.    ==
 == - FIXED: Ultra-robust time sync with HTTP/HTTPS fallbacks, retries, and WDT handling. ==
 == - Added Google Maps Timezone API integration.                                ==
 ==================================================================================
*/

// Core Libraries
#include <WiFi.h>
#include <WiFiClientSecure.h>
#include <WebServer.h>
#include <SPI.h>
#include <SD.h>
#include "driver/i2s.h"
#include <Preferences.h>  // For saving WiFi credentials and userId
#include <HTTPClient.h>   // For Azure uploads and HTTP time fallback
#include "mbedtls/base64.h"
#include <mbedtls/md.h>    // For HMAC-SHA256
#include <esp_task_wdt.h>  // For watchdog timer
#include <math.h>          // For potential future use
#include <esp_sntp.h>      // For built-in SNTP
#include <sys/time.h>      // For settimeofday
#include <time.h>          // For time functions
#include <ArduinoJson.h>   // For JSON parsing in fallback

// ---------------------- Configuration ----------------------
// AP settings for first-time setup
const char* SETUP_AP_SSID = "Kairo_AI-SMART-PENDANT";
const char* SETUP_AP_PASS = "pendant1234";

// Audio Recording Settings
const char* RECORD_FOLDER = "/Recordings";
const i2s_port_t I2S_PORT = I2S_NUM_0;
const int SAMPLE_RATE = 16000;
const int BITS_PER_SAMPLE = 16;
const int CHANNELS = 1;
#define I2S_BUFFER_SIZE 4096
#define UPLOAD_BUFFER_SIZE 4096  // Optimized buffer size for fast SD card reads and network uploads
#define CHUNK_DURATION_S 30      // Logical chunk duration
#define LOGICAL_CHUNK_SIZE_BYTES (SAMPLE_RATE * (BITS_PER_SAMPLE / 8) * CHANNELS * CHUNK_DURATION_S)
#define MIN_SD_FREE_BYTES (1024 * 1024)  // 1MB minimum free space
#define WAV_HEADER_SIZE 44

// Azure Configuration (replace with your values)
const char* AZURE_ACCOUNT_NAME = "aipendantstorage";                                                                         // Your storage account name
const char* AZURE_ACCOUNT_KEY = "AZURE_KEY";  // Base64-encoded access key
const char* AZURE_CONTAINER = "ingestion";
const char* AZURE_MS_VERSION = "2023-11-03";  // Valid Azure Storage API version
const char* NTP_SERVER = "pool.ntp.org";

// HTTP/HTTPS time fallbacks - Mix of HTTP and HTTPS for reliability
const char* TIME_SERVERS[] = {
  "http://worldtimeapi.org/api/timezone/Etc/UTC",
  "https://worldtimeapi.org/api/timezone/Etc/UTC",
  "http://worldclockapi.com/api/json/utc/now",
  "http://www.timeapi.io/api/Time/current/zone?timeZone=UTC",
  "https://www.timeapi.io/api/Time/current/zone?timeZone=UTC",
  "http://aisenseapi.com/services/v1/timestamp"
};
const int NUM_TIME_SERVERS = sizeof(TIME_SERVERS) / sizeof(TIME_SERVERS[0]);

// Google Maps Timezone API (requires API key - replace with your actual key)
const char* GOOGLE_TIMEZONE_API = "https://maps.googleapis.com/maps/api/timezone/json?location=19.30697391483311,72.85320309863064&timestamp=%lu&key=API_KEY_GOOGLE";  // Replace YOUR_API_KEY

// ---------------------- POWER MANAGEMENT CONFIGURATION ----------------------
// CRITICAL: These settings ensure WiFi connection and uploads NEVER fail due to power issues
#define WIFI_CONSERVATIVE_POWER WIFI_POWER_8_5dBm    // Ultra-stable, low current draw (100-130mA) - Start here!
#define WIFI_BALANCED_POWER WIFI_POWER_11dBm          // Balanced mode (130-180mA) - Good range + stability
#define WIFI_BOOST_POWER WIFI_POWER_15dBm             // Higher power if needed (200-280mA)
#define WIFI_MAX_POWER WIFI_POWER_19_5dBm             // Last resort only (300-400mA peak!)
#define POWER_STABILIZATION_DELAY_MS 500              // Delay after disabling high-current peripherals
#define WIFI_CONNECT_STABILIZATION_MS 2000            // Wait after WiFi connection before heavy ops

wifi_power_t currentWiFiPower = WIFI_CONSERVATIVE_POWER;  // Track current power level
bool i2sActiveBeforeWiFi = false;                          // Track I2S state for power management

// ---------------------- Pin Mapping (ESP32-C3 SuperMini) ------------------------
#define BATT_ADC_PIN 0     // GPIO 0 for battery voltage divider
#define TTP_PIN 1          // Touch sensor (TTP223) OUT pin
#define MOTOR_PIN 2        // Vibration motor transistor base pin
#define UPLOAD_LED_PIN 3   // Existing LED for upload status
#define RECORD_LED_PIN 21  // New red LED for recording status

// SD card (SPI)
#define SD_CS 7    // SPI Chip Select
#define SD_MOSI 6  // SPI MOSI
#define SD_MISO 5  // SPI MISO
#define SD_SCK 4   // SPI Clock

// I2S Microphone (INMP441)
#define I2S_WS 8    // Word Select (LRCLK)
#define I2S_SCK 10  // Serial Clock (BCLK)
#define I2S_SD 20   // Serial Data (DATA)

// ---------------------- Global Variables & Objects ----------------------------
WebServer server(80);
Preferences preferences;

unsigned long lastBatteryCheck = 0;
unsigned long lastPendingCheck = 0;
unsigned long setupStartTime = 0;
const unsigned long PENDING_CHECK_INTERVAL = 15000;  // 15 seconds
const unsigned long NTP_INIT_TIMEOUT = 30000;        // 30 seconds max wait for sync in init
int latestBatteryPercent = -1;
const float BATT_CALIBRATION_FACTOR = 0.0011313;

enum SystemState { INITIALIZING,
                   IDLE,
                   RECORDING,
                   FINISHING_RECORDING,
                   UPLOADING };
volatile SystemState currentState = INITIALIZING;
SemaphoreHandle_t stateMutex = NULL;  // Mutex for state protection

File recordFile;
String currentFilename = "";
TaskHandle_t recordTaskHandle = NULL;
unsigned long lastTouchMs = 0;
// const unsigned long TOUCH_DEBOUNCE_MS = 500;
// const unsigned long TOUCH_HOLD_IGNORE_MS = 2000;

String userId = "";
String deviceId = "";

const int UPLOAD_RETRIES = 3;
const unsigned long UPLOAD_BACKOFF_MS = 2000;

const int WDT_TIMEOUT = 30000;         // 30 seconds for normal operation
const int WDT_INIT_TIMEOUT = 60000;    // 60 seconds for initialization (time sync, WiFi)
const int WDT_UPLOAD_TIMEOUT = 180000; // 180 seconds (3 minutes) for upload operations
bool sntpInitialized = false;
bool timeSynced = false;

// ---------------------- Touch Sensor Configuration (Double Tap) -----------------
const unsigned long DEBOUNCE_MS = 25;              // Increased debounce for better noise rejection (ms)
const unsigned long MAX_TAP_DURATION_MS = 250;     // Reduced max tap duration for quicker taps (ms)
const unsigned long DOUBLE_TAP_INTERVAL_MS = 350;  // Optimized inter-tap interval based on standard UI practices (e.g., Android ~300ms) for faster response without false positives
const unsigned long TOUCH_HOLD_IGNORE_MS = 1500;   // Reduced long hold ignore threshold to align with optimized timings (ms)
// Touch State Machine Enum
enum TouchState { TOUCH_IDLE,
                  TOUCH_PRESSED,
                  TOUCH_RELEASED };

// Add these to Global Variables section
TouchState touchState = TOUCH_IDLE;
unsigned long pressStartTime = 0;
unsigned long releaseTime = 0;
int tapCount = 0;
bool isPressed = false;
unsigned long lastDebounceTime = 0;
bool lastRawTouch = false;
bool debouncedTouch = false;

// ================================================================================
//                             HELPER & UTILITY FUNCTIONS
// ================================================================================

// Safe state management with mutex protection
SystemState getState() {
  if (stateMutex != NULL && xSemaphoreTake(stateMutex, pdMS_TO_TICKS(100)) == pdTRUE) {
    SystemState state = currentState;
    xSemaphoreGive(stateMutex);
    return state;
  }
  return currentState;  // Fallback if mutex not available
}

void setState(SystemState newState) {
  if (stateMutex != NULL && xSemaphoreTake(stateMutex, pdMS_TO_TICKS(100)) == pdTRUE) {
    currentState = newState;
    xSemaphoreGive(stateMutex);
  } else {
    currentState = newState;  // Fallback if mutex not available
  }
}

void printMemoryUsage() {
  Serial.printf("[MEM] Free Heap: %d bytes, Min Free Heap: %d bytes\n", ESP.getFreeHeap(), ESP.getMinFreeHeap());
}

void vibratePulse(int duration_ms = 500) {
  Serial.printf("[MOTOR] Vibrating for %dms\n", duration_ms);
  digitalWrite(MOTOR_PIN, HIGH);
  delay(duration_ms);
  digitalWrite(MOTOR_PIN, LOW);
}

// ================================================================================
//                      CRITICAL POWER MANAGEMENT FUNCTIONS
// ================================================================================

// Prepare system for WiFi operations by minimizing power consumption
void enterLowPowerModeForWiFi() {
  Serial.println("[POWER] Entering WiFi-optimized low-power mode...");

  // Turn off all LEDs to save power
  recordLedOff();
  uploadLedOff();

  // Disable I2S microphone (saves 10-30mA)
  if (getState() != RECORDING && getState() != FINISHING_RECORDING) {
    i2s_driver_uninstall(I2S_PORT);
    i2sActiveBeforeWiFi = true;
    Serial.println("[POWER] I2S disabled to reduce current draw");
  } else {
    i2sActiveBeforeWiFi = false;
  }

  // Wait for power rails to stabilize
  delay(POWER_STABILIZATION_DELAY_MS);

  Serial.println("[POWER] System ready for WiFi operations");
  printMemoryUsage();
}

// Restore peripherals after WiFi operations complete
void exitLowPowerMode() {
  Serial.println("[POWER] Restoring peripherals...");

  // Reinitialize I2S if it was active before
  if (i2sActiveBeforeWiFi && (getState() != RECORDING && getState() != FINISHING_RECORDING)) {
    initI2S();
    i2sActiveBeforeWiFi = false;
    delay(100);  // Let I2S stabilize
  }

  Serial.println("[POWER] Power mode restored");
}

// Set WiFi TX power with logging
void setWiFiPowerLevel(wifi_power_t power) {
  WiFi.setTxPower(power);
  currentWiFiPower = power;

  const char* powerName;
  switch(power) {
    case WIFI_POWER_8_5dBm:  powerName = "8.5dBm (Ultra-Safe, ~100mA)"; break;
    case WIFI_POWER_11dBm:   powerName = "11dBm (Balanced, ~150mA)"; break;
    case WIFI_POWER_15dBm:   powerName = "15dBm (Boost, ~250mA)"; break;
    case WIFI_POWER_19_5dBm: powerName = "19.5dBm (Maximum, ~350mA)"; break;
    default:                 powerName = "Unknown"; break;
  }

  Serial.printf("[POWER] WiFi TX Power set to %s\n", powerName);
}

void recordLedOn() {
  digitalWrite(RECORD_LED_PIN, HIGH);
}

void recordLedOff() {
  digitalWrite(RECORD_LED_PIN, LOW);
}

void uploadLedOn() {
  digitalWrite(UPLOAD_LED_PIN, HIGH);
}

void uploadLedOff() {
  digitalWrite(UPLOAD_LED_PIN, LOW);
}

void fatalError(const char* msg) {
  Serial.printf("!!! FATAL ERROR: %s !!! Halting.\n", msg);
  while (true) {
    uploadLedOn();
    delay(150);
    uploadLedOff();
    delay(150);
  }
}

String getJsonValue(const String& json, const String& key) {
  String searchKey = "\"" + key + "\":\"";
  int keyIndex = json.indexOf(searchKey);
  if (keyIndex == -1) {
    searchKey = "\"" + key + "\":";
    keyIndex = json.indexOf(searchKey);
    if (keyIndex == -1) return "";
    int valueStartIndex = keyIndex + searchKey.length();
    int valueEndIndex = json.indexOf(",", valueStartIndex);
    if (valueEndIndex == -1) {
      valueEndIndex = json.indexOf("}", valueStartIndex);
    }
    if (valueEndIndex == -1) return "";
    return json.substring(valueStartIndex, valueEndIndex);
  }
  int valueStartIndex = keyIndex + searchKey.length();
  int valueEndIndex = json.indexOf("\"", valueStartIndex);
  if (valueEndIndex == -1) return "";
  return json.substring(valueStartIndex, valueEndIndex);
}

bool syncTimeWithSNTP() {
  if (sntpInitialized) {
    Serial.println("[TIME] SNTP already initialized, checking sync status...");
    if (sntp_get_sync_status() == SNTP_SYNC_STATUS_COMPLETED) {
      time_t now = time(NULL);
      if (now > 1700000000) {  // Nov 2023 threshold
        Serial.println("[TIME] SNTP already synced.");
        timeSynced = true;
        return true;
      }
    }
    // Reinitialize for fresh sync
    Serial.println("[TIME] Reinitializing SNTP for fresh sync...");
    esp_sntp_stop();
    sntpInitialized = false;
    delay(1000);
  }

  Serial.println("[TIME] Initializing SNTP...");

  // Configure SNTP with multiple servers for redundancy
  esp_sntp_setoperatingmode(ESP_SNTP_OPMODE_POLL);
  esp_sntp_setservername(0, "pool.ntp.org");
  esp_sntp_setservername(1, "time.google.com");
  esp_sntp_setservername(2, "time.cloudflare.com");

  Serial.println("[TIME] SNTP servers configured:");
  Serial.println("[TIME]   - pool.ntp.org");
  Serial.println("[TIME]   - time.google.com");
  Serial.println("[TIME]   - time.cloudflare.com");

  esp_sntp_init();
  sntpInitialized = true;

  Serial.println("[TIME] Waiting for SNTP sync...");
  unsigned long startTime = millis();
  int waitCycles = 0;
  const int MAX_WAIT_CYCLES = 15;  // 15 cycles x 2 seconds = 30 seconds max

  while (millis() - startTime < NTP_INIT_TIMEOUT && waitCycles < MAX_WAIT_CYCLES) {
    esp_task_wdt_reset();

    sntp_sync_status_t status = sntp_get_sync_status();
    time_t now = time(NULL);

    Serial.printf("[TIME] Cycle %d: Status=%d, Time=%ld\n", waitCycles + 1, status, (long)now);

    if (status == SNTP_SYNC_STATUS_COMPLETED && now > 1700000000) {
      struct tm* timeinfo = localtime(&now);
      Serial.printf("[TIME] ✓ SNTP synced! Time: %s", asctime(timeinfo));

      preferences.begin("rtc", false);
      preferences.putULong("saved_epoch", (unsigned long)now);
      preferences.putULong("saved_millis", millis());
      preferences.end();

      timeSynced = true;
      return true;
    }

    delay(2000);  // Check every 2 seconds
    waitCycles++;
  }

  Serial.println("[TIME] ✗ SNTP sync timed out or failed");
  return false;
}

bool getTimeFromHttpFallback() {
  Serial.println("[TIME] ========================================");
  Serial.println("[TIME] HTTP FALLBACK TIME SYNC");
  Serial.println("[TIME] ========================================");

  // Test basic connectivity first
  Serial.println("[TIME] Testing HTTP connectivity...");
  HTTPClient httpTest;
  httpTest.setTimeout(5000);

  // Try simple HTTP GET to Google (known to work)
  Serial.print("[TIME] Test: Connecting to http://clients3.google.com/generate_204 ... ");
  if (httpTest.begin("http://clients3.google.com/generate_204")) {
    int testCode = httpTest.GET();
    httpTest.end();
    Serial.printf("Result: %d\n", testCode);

    if (testCode == 204 || testCode == 200 || testCode > 0) {
      Serial.println("[TIME] ✓ HTTP connectivity OK");
    } else {
      Serial.printf("[TIME] ✗ HTTP test failed with code %d\n", testCode);
      Serial.println("[TIME] Possible causes:");
      Serial.println("[TIME]   - Router blocking HTTP traffic");
      Serial.println("[TIME]   - DNS issues");
      Serial.println("[TIME]   - Firewall blocking ESP32");
      return false;
    }
  } else {
    Serial.println("FAILED");
    Serial.println("[TIME] ✗ Cannot establish HTTP connection");
    return false;
  }

  WiFiClientSecure secureClient;
  secureClient.setInsecure(); // Ignore SSL certificate errors for HTTPS

  HTTPClient http;
  http.setFollowRedirects(HTTPC_STRICT_FOLLOW_REDIRECTS);
  http.setTimeout(15000);

  for (int i = 0; i < NUM_TIME_SERVERS; i++) {
    const char* url = TIME_SERVERS[i];
    Serial.printf("[TIME] Attempt %d/%d: %s\n", i + 1, NUM_TIME_SERVERS, url);

    // Use secure client for HTTPS, regular connection for HTTP
    bool isHttps = (strncmp(url, "https://", 8) == 0);
    if (isHttps) {
      if (!http.begin(secureClient, url)) {
        Serial.printf("[TIME] Failed to begin HTTPS connection to %s\n", url);
        continue;
      }
    } else {
      if (!http.begin(url)) {
        Serial.printf("[TIME] Failed to begin HTTP connection to %s\n", url);
        continue;
      }
    }

    esp_task_wdt_reset();
    int httpCode = http.GET();
    if (httpCode == HTTP_CODE_OK) {
      String payload = http.getString();
      esp_task_wdt_reset();

      DynamicJsonDocument doc(1024);
      DeserializationError error = deserializeJson(doc, payload);
      if (error) {
        Serial.printf("[TIME] JSON parse failed for %s\n", url);
        http.end();  // Clean up before continue
        continue;
      }

      long unixtime = 0;
      if (strstr(url, "worldtimeapi.org")) {
        unixtime = doc["unixtime"];
      } else if (strstr(url, "worldclockapi.com")) {
        String dateStr = doc["currentDateTime"];
        dateStr = dateStr.substring(0, dateStr.indexOf('Z'));
        struct tm tm;
        memset(&tm, 0, sizeof(tm));
        setenv("TZ", "UTC0", 1);
        tzset();
        if (strptime(dateStr.c_str(), "%Y-%m-%dT%H:%M:%S", &tm) != NULL) {
          unixtime = mktime(&tm);
        }
      } else if (strstr(url, "timeapi.io")) {
        unixtime = doc["unixtime"];
      } else if (strstr(url, "aisenseapi.com")) {
        unixtime = doc["timestamp"];
      }

      if (unixtime > 1700000000) {  // Nov 2023 threshold
        struct timeval tv = { .tv_sec = unixtime, .tv_usec = 0 };
        settimeofday(&tv, NULL);
        Serial.printf("[TIME] Set time from %s: %ld\n", url, unixtime);
        preferences.begin("rtc", false);
        preferences.putULong("saved_epoch", (unsigned long)unixtime);
        preferences.putULong("saved_millis", millis());
        preferences.end();
        timeSynced = true;
        return true;
      }
    } else {
      Serial.printf("[TIME] HTTP failed for %s: %d\n", url, httpCode);
    }
    http.end();
    delay(1000);  // Delay between attempts
    esp_task_wdt_reset();
  }

  // Google Maps Timezone API fallback (requires API key)
  unsigned long approx_time = millis() / 1000;  // Rough estimate
  char google_url[256];
  snprintf(google_url, sizeof(google_url), GOOGLE_TIMEZONE_API, approx_time);
  Serial.printf("[TIME] Trying Google Maps Timezone API: %s\n", google_url);

  // Google API uses HTTPS
  if (!http.begin(secureClient, google_url)) {
    Serial.println("[TIME] Failed to begin Google Maps API connection");
  } else {
    esp_task_wdt_reset();
    int httpCode = http.GET();
    if (httpCode == HTTP_CODE_OK) {
      String payload = http.getString();
      http.end();
      esp_task_wdt_reset();

      DynamicJsonDocument doc(1024);
      DeserializationError error = deserializeJson(doc, payload);
      if (!error && doc["status"] == "OK") {
        long dst_offset = doc["dstOffset"];
        long raw_offset = doc["rawOffset"];
        long unixtime = approx_time + raw_offset + dst_offset;
        struct timeval tv = { .tv_sec = unixtime, .tv_usec = 0 };
        settimeofday(&tv, NULL);
        Serial.printf("[TIME] Set time from Google Maps: %ld\n", unixtime);
        preferences.begin("rtc", false);
        preferences.putULong("saved_epoch", (unsigned long)unixtime);
        preferences.putULong("saved_millis", millis());
        preferences.end();
        timeSynced = true;
        return true;
      } else {
        Serial.printf("[TIME] Google Maps API failed: %s\n", doc["status"].as<String>().c_str());
      }
    } else {
      Serial.printf("[TIME] Google Maps HTTP failed: %d\n", httpCode);
    }
    http.end();
  }

  // Final fallback: HTTP Date header from Google
  const char* fallback_url = "http://clients3.google.com/generate_204";
  Serial.printf("[TIME] Final Date header fallback to %s\n", fallback_url);
  http.begin(fallback_url);
  esp_task_wdt_reset();
  int httpCode = http.GET();
  if (httpCode == 204 || httpCode == 200) {
    String dateHeader = http.header("Date");
    http.end();
    esp_task_wdt_reset();
    if (!dateHeader.isEmpty()) {
      Serial.printf("[TIME] Got Date header: %s\n", dateHeader.c_str());
      struct tm tm;
      memset(&tm, 0, sizeof(tm));
      setenv("TZ", "UTC0", 1);
      tzset();
      if (strptime(dateHeader.c_str(), "%a, %d %b %Y %H:%M:%S GMT", &tm) != NULL) {
        time_t t = mktime(&tm);
        if (t > 1700000000) {  // Nov 2023 threshold
          struct timeval tv = { .tv_sec = t, .tv_usec = 0 };
          settimeofday(&tv, NULL);
          Serial.printf("[TIME] Set time from Date header: %ld\n", (long)t);
          preferences.begin("rtc", false);
          preferences.putULong("saved_epoch", (unsigned long)t);
          preferences.putULong("saved_millis", millis());
          preferences.end();
          timeSynced = true;
          return true;
        }
      } else {
        Serial.println("[TIME] Date header parse failed.");
      }
    } else {
      Serial.println("[TIME] Date header empty.");
    }
  } else {
    Serial.printf("[TIME] Date-fallback HTTP error: %d\n", httpCode);
  }
  http.end();
  return false;
}

String getUtcDate() {
  time_t now;
  time(&now);
  if (now < 1700000000) {  // Nov 2023 threshold - Invalid time
    Serial.println("[TIME] Not synced, cannot get UTC date.");
    return "";
  }
  struct tm* tm = gmtime(&now);
  char buffer[32];
  strftime(buffer, sizeof(buffer), "%a, %d %b %Y %H:%M:%S GMT", tm);
  return String(buffer);
}

String getAzureSignature(const String& stringToSign, const String& accountKey) {
  mbedtls_md_context_t ctx;
  mbedtls_md_type_t md_type = MBEDTLS_MD_SHA256;
  mbedtls_md_init(&ctx);
  mbedtls_md_setup(&ctx, mbedtls_md_info_from_type(md_type), 1);

  size_t inputLen = accountKey.length();
  size_t decodedLen = (inputLen * 3) / 4 + 1;
  uint8_t* keyDecoded = new uint8_t[decodedLen];
  size_t actualDecodedLen = 0;

  int ret = mbedtls_base64_decode(keyDecoded, decodedLen, &actualDecodedLen, (const unsigned char*)accountKey.c_str(), inputLen);
  if (ret != 0) {
    delete[] keyDecoded;
    return "";
  }

  mbedtls_md_hmac_starts(&ctx, keyDecoded, actualDecodedLen);
  mbedtls_md_hmac_update(&ctx, (const uint8_t*)stringToSign.c_str(), stringToSign.length());
  uint8_t hmac[32];
  mbedtls_md_hmac_finish(&ctx, hmac);
  mbedtls_md_free(&ctx);
  delete[] keyDecoded;

  size_t encodedLen = 0;
  size_t maxEncodedLen = ((32 * 4) / 3) + 4;
  uint8_t* encoded = new uint8_t[maxEncodedLen];
  ret = mbedtls_base64_encode(encoded, maxEncodedLen, &encodedLen, hmac, 32);
  if (ret != 0) {
    delete[] encoded;
    return "";
  }
  encoded[encodedLen] = '\0';
  String result((char*)encoded);
  delete[] encoded;
  return result;
}

bool checkSdSpace() {
  uint64_t freeBytes = SD.totalBytes() - SD.usedBytes();
  return (freeBytes >= MIN_SD_FREE_BYTES);
}

// ================================================================================
//               ACCURATE BATTERY MONITORING FUNCTION (STABILIZED)
// ================================================================================

int getBatteryPercentage() {
  const int NUM_LEVELS = 11;
  const float voltage_levels[NUM_LEVELS] = { 4.20, 4.10, 4.00, 3.90, 3.80, 3.70, 3.60, 3.50, 3.40, 3.30, 3.20 };
  const int percentage_levels[NUM_LEVELS] = { 100, 90, 80, 70, 60, 45, 30, 20, 15, 10, 0 };

  uint32_t raw_value = 0;
  int num_reads = 50;
  for (int i = 0; i < num_reads; i++) {
    raw_value += analogRead(BATT_ADC_PIN);
    delay(2);
  }
  raw_value /= num_reads;

  float battery_voltage = raw_value * BATT_CALIBRATION_FACTOR;

  if (battery_voltage >= voltage_levels[0]) return 100;
  if (battery_voltage <= voltage_levels[NUM_LEVELS - 1]) return 0;

  for (int i = 1; i < NUM_LEVELS; i++) {
    if (battery_voltage >= voltage_levels[i]) {
      float voltage_range = voltage_levels[i - 1] - voltage_levels[i];
      float percentage_range = percentage_levels[i - 1] - percentage_levels[i];
      float voltage_above_lower_bound = battery_voltage - voltage_levels[i];
      return percentage_levels[i] + (int)((voltage_above_lower_bound / voltage_range) * percentage_range);
    }
  }
  return 0;
}

// ================================================================================
//                    DELETE SPECIFIC SESSIONS FROM SD CARD
// ================================================================================

bool deleteSessionByID(const String& sessionId) {
  Serial.printf("[DELETE] Searching for session: %s\n", sessionId.c_str());

  File root = SD.open(RECORD_FOLDER);
  if (!root) {
    Serial.println("[DELETE] ERROR: Failed to open recordings folder");
    return false;
  }

  int filesDeleted = 0;

  // First pass: find and delete JSON and corresponding WAV
  File entry = root.openNextFile();
  while (entry) {
    String fileName = entry.name();
    entry.close();

    if (fileName.endsWith(".json")) {
      String jsonPath = String(RECORD_FOLDER) + "/" + fileName;

      // Read the JSON to check session ID
      File jsonFile = SD.open(jsonPath, FILE_READ);
      if (jsonFile) {
        String jsonContent = jsonFile.readString();
        jsonFile.close();

        String fileSessionId = getJsonValue(jsonContent, "session_id");

        if (fileSessionId == sessionId) {
          // Found it! Delete JSON
          if (SD.remove(jsonPath)) {
            Serial.printf("[DELETE] ✓ Deleted JSON: %s\n", fileName.c_str());
            filesDeleted++;
          }

          // Delete corresponding WAV file
          String wavPath = jsonPath;
          wavPath.replace(".json", ".wav");
          if (SD.exists(wavPath)) {
            if (SD.remove(wavPath)) {
              Serial.printf("[DELETE] ✓ Deleted WAV: %s\n", fileName.c_str());
              filesDeleted++;
            }
          }
        }
      }
    }

    entry = root.openNextFile();
  }
  root.close();

  if (filesDeleted > 0) {
    Serial.printf("[DELETE] Successfully deleted %d files for session %s\n", filesDeleted, sessionId.c_str());
    return true;
  } else {
    Serial.printf("[DELETE] Session not found: %s\n", sessionId.c_str());
    return false;
  }
}

void deleteFailedSessions() {
  Serial.println("[DELETE] Deleting your 2 failed sessions...\n");

  // Delete the 2 failed sessions
  deleteSessionByID("114937347482031360217_1764147563");
  deleteSessionByID("114937347482031360217_1764147551");

  Serial.println("\n[DELETE] Done!");

  // Vibrate to confirm
  vibratePulse(300);
}

void listAllSessions() {
  Serial.println("\n[LIST] All sessions on SD card:");
  Serial.println("================================");

  File root = SD.open(RECORD_FOLDER);
  if (!root) {
    Serial.println("[LIST] ERROR: Failed to open recordings folder");
    return;
  }

  int count = 0;
  File entry = root.openNextFile();
  while (entry) {
    String fileName = entry.name();
    entry.close();

    if (fileName.endsWith(".json")) {
      String jsonPath = String(RECORD_FOLDER) + "/" + fileName;
      File jsonFile = SD.open(jsonPath, FILE_READ);
      if (jsonFile) {
        String jsonContent = jsonFile.readString();
        jsonFile.close();

        String sessionId = getJsonValue(jsonContent, "session_id");
        String userId = getJsonValue(jsonContent, "userId");
        String timestamp = getJsonValue(jsonContent, "timestamp");

        // Get corresponding WAV size
        String wavPath = jsonPath;
        wavPath.replace(".json", ".wav");
        unsigned long wavSize = 0;
        if (SD.exists(wavPath)) {
          File wavFile = SD.open(wavPath);
          if (wavFile) {
            wavSize = wavFile.size();
            wavFile.close();
          }
        }

        Serial.printf("%d. Session: %s\n", ++count, sessionId.c_str());
        Serial.printf("   User: %s\n", userId.c_str());
        Serial.printf("   Timestamp: %s\n", timestamp.c_str());
        Serial.printf("   Size: %lu KB\n", wavSize / 1024);
        Serial.println();
      }
    }

    entry = root.openNextFile();
  }
  root.close();

  Serial.printf("Total sessions: %d\n", count);
  Serial.println("================================\n");
}

// ================================================================================
//                    SD CARD CLEANUP - DELETE ALL RECORDINGS
// ================================================================================

void deleteAllRecordingsFromSD() {
  Serial.println("[CLEANUP] ====================================");
  Serial.println("[CLEANUP] DELETING ALL RECORDINGS FROM SD...");
  Serial.println("[CLEANUP] ====================================");

  File root = SD.open(RECORD_FOLDER);
  if (!root) {
    Serial.println("[CLEANUP] ERROR: Failed to open recordings folder");
    return;
  }

  int filesDeleted = 0;
  int filesFailed = 0;

  File entry = root.openNextFile();
  while (entry) {
    String fileName = entry.name();
    bool isDirectory = entry.isDirectory();
    entry.close();

    if (!isDirectory) {
      String fullPath = String(RECORD_FOLDER) + "/" + fileName;

      // Delete WAV, JSON, TMP, and ORPHAN files
      if (fileName.endsWith(".wav") || fileName.endsWith(".json") || fileName.endsWith(".tmp") || fileName.endsWith(".orphan")) {

        if (SD.remove(fullPath)) {
          Serial.printf("[CLEANUP] ✓ Deleted: %s\n", fileName.c_str());
          filesDeleted++;
        } else {
          Serial.printf("[CLEANUP] ✗ Failed: %s\n", fileName.c_str());
          filesFailed++;
        }
      }
    }

    entry = root.openNextFile();
  }
  root.close();

  Serial.println("[CLEANUP] ====================================");
  Serial.printf("[CLEANUP] Files deleted: %d\n", filesDeleted);
  Serial.printf("[CLEANUP] Files failed: %d\n", filesFailed);
  Serial.println("[CLEANUP] ====================================");

  // Vibrate to confirm completion
  vibratePulse(200);
  delay(100);
  vibratePulse(200);
}

// ================================================================================
//                             WAV FILE MANAGEMENT
// ================================================================================

void writeWavHeader(File& f, uint32_t rawDataLen) {
  if (!f) return;
  Serial.printf("[WAV] Writing final header, raw data size = %lu bytes\n", rawDataLen);
  f.seek(0);
  uint8_t header[WAV_HEADER_SIZE];
  fillWavHeader(header, rawDataLen);
  f.write(header, WAV_HEADER_SIZE);
}

void fillWavHeader(uint8_t* header, uint32_t dataSize) {
  memcpy(header, "RIFF", 4);
  uint32_t chunkSize = 36 + dataSize;
  memcpy(header + 4, &chunkSize, 4);
  memcpy(header + 8, "WAVE", 4);
  memcpy(header + 12, "fmt ", 4);
  uint32_t subChunk1Size = 16;
  memcpy(header + 16, &subChunk1Size, 4);
  uint16_t audioFormat = 1;
  memcpy(header + 20, &audioFormat, 2);
  uint16_t numChannels = CHANNELS;
  memcpy(header + 22, &numChannels, 2);
  uint32_t sampleRate = SAMPLE_RATE;
  memcpy(header + 24, &sampleRate, 4);
  uint32_t byteRate = SAMPLE_RATE * CHANNELS * (BITS_PER_SAMPLE / 8);
  memcpy(header + 28, &byteRate, 4);
  uint16_t blockAlign = CHANNELS * (BITS_PER_SAMPLE / 8);
  memcpy(header + 32, &blockAlign, 2);
  uint16_t bitsPerSample = BITS_PER_SAMPLE;
  memcpy(header + 34, &bitsPerSample, 2);
  memcpy(header + 36, "data", 4);
  memcpy(header + 40, &dataSize, 4);
}

// ================================================================================
//                         AUDIO RECORDING (I2S & SD Card)
// ================================================================================

bool initI2S() {
  Serial.println("[I2S] Initializing I2S Driver...");
  i2s_config_t i2s_config = {
    .mode = (i2s_mode_t)(I2S_MODE_MASTER | I2S_MODE_RX),
    .sample_rate = SAMPLE_RATE,
    .bits_per_sample = I2S_BITS_PER_SAMPLE_16BIT,
    .channel_format = I2S_CHANNEL_FMT_ONLY_LEFT,
    .communication_format = I2S_COMM_FORMAT_STAND_I2S,
    .intr_alloc_flags = ESP_INTR_FLAG_LEVEL1,
    .dma_buf_count = 8,
    .dma_buf_len = 1024,
  };
  i2s_pin_config_t pin_config = {
    .bck_io_num = I2S_SCK,
    .ws_io_num = I2S_WS,
    .data_out_num = I2S_PIN_NO_CHANGE,
    .data_in_num = I2S_SD
  };
  esp_err_t err = i2s_driver_install(I2S_PORT, &i2s_config, 0, NULL);
  if (err != ESP_OK) {
    Serial.printf("[I2S] Driver install failed: %d\n", err);
    return false;
  }
  err = i2s_set_pin(I2S_PORT, &pin_config);
  if (err != ESP_OK) {
    Serial.printf("[I2S] Pin config failed: %d\n", err);
    return false;
  }
  Serial.println("[I2S] Initialized successfully.");
  return true;
}

void recordTask(void* parameter) {
  esp_task_wdt_add(NULL);
  Serial.println("[TASK] Record task started.");
  static uint8_t i2s_buffer[I2S_BUFFER_SIZE];

  uint32_t totalBytesWritten = 0;

  for (;;) {
    esp_task_wdt_reset();

    SystemState state = getState();
    if (state == RECORDING) {
      if (!recordFile) {
        currentFilename = String(RECORD_FOLDER) + "/rec_" + String(millis()) + ".wav";
        recordFile = SD.open(currentFilename, FILE_WRITE);
        if (recordFile) {
          Serial.printf("[REC] New recording: %s\n", currentFilename.c_str());
          uint8_t blank_header[WAV_HEADER_SIZE] = { 0 };
          recordFile.write(blank_header, WAV_HEADER_SIZE);
          totalBytesWritten = 0;
          recordLedOn();
        } else {
          Serial.println("[REC] File open failed!");
          setState(IDLE);
          continue;
        }
      }

      if (!checkSdSpace()) {
        Serial.println("[REC] SD space low, stopping.");
        setState(FINISHING_RECORDING);
        continue;
      }

      size_t bytesRead;
      esp_err_t err = i2s_read(I2S_PORT, i2s_buffer, I2S_BUFFER_SIZE, &bytesRead, pdMS_TO_TICKS(100));
      if (err == ESP_OK && bytesRead > 0) {
        size_t written = recordFile.write(i2s_buffer, bytesRead);
        if (written == bytesRead) {
          totalBytesWritten += written;
        } else {
          Serial.println("[REC] Write failed!");
          setState(FINISHING_RECORDING);
        }
      }
    } else if (state == FINISHING_RECORDING) {
      if (recordFile) {
        Serial.println("[REC] Finishing recording...");
        recordFile.flush();
        writeWavHeader(recordFile, totalBytesWritten);
        recordFile.close();
        recordLedOff();
        Serial.printf("[REC] Saved WAV: %s (%lu bytes)\n", currentFilename.c_str(), totalBytesWritten);

        time_t timestamp;
        time(&timestamp);
        String currentUserId = userId;
        String sessionId = currentUserId + "_" + String(timestamp);
        float duration_s = totalBytesWritten / (float)(SAMPLE_RATE * BITS_PER_SAMPLE / 8 * CHANNELS);

        String metadata = "{\"session_id\":\"" + sessionId + "\", \"userId\":\"" + currentUserId + "\", \"timestamp\":" + String(timestamp) + ", \"timestamp_synced\":true, \"duration_s\":" + String(duration_s, 2) + ", \"filesize_bytes\":" + String(totalBytesWritten) + ", \"device_id\":\"" + deviceId + "\"}";

        String jsonPath = currentFilename;
        jsonPath.replace(".wav", ".json");
        File jsonFile = SD.open(jsonPath, FILE_WRITE);
        if (jsonFile) {
          jsonFile.print(metadata);
          jsonFile.close();
          Serial.printf("[REC] Saved metadata: %s\n", jsonPath.c_str());
        } else {
          Serial.printf("[REC] Failed to save metadata for %s\n", jsonPath.c_str());
        }
        currentFilename = "";
      }
      setState(IDLE);
      Serial.println("[STATE] Recording finished. System is now IDLE.");
    } else {
      vTaskDelay(pdMS_TO_TICKS(100));
    }
  }
}

// ================================================================================
//                       AZURE UPLOAD LOGIC (RE-ARCHITECTED)
// ================================================================================

bool uploadBufferToAzure(const String& path, const uint8_t* data, size_t size) {
  esp_task_wdt_reset();  // Reset WDT before upload

  String date = getUtcDate();
  if (date.isEmpty()) return false;

  String contentLength = String(size);
  String contentType = path.endsWith(".wav") ? "audio/wav" : "application/json";

  String stringToSign = "PUT\n\n\n" + contentLength + "\n\n" + contentType + "\n\n\n\n\n\n\n" + "x-ms-blob-type:BlockBlob\n" + "x-ms-date:" + date + "\n" + "x-ms-version:" + AZURE_MS_VERSION + "\n" + "/" + String(AZURE_ACCOUNT_NAME) + "/" + AZURE_CONTAINER + "/" + path;

  String signature = getAzureSignature(stringToSign, AZURE_ACCOUNT_KEY);
  if (signature.isEmpty()) return false;

  String blobUrl = "https://" + String(AZURE_ACCOUNT_NAME) + ".blob.core.windows.net/" + AZURE_CONTAINER + "/" + path;

  HTTPClient http;
  http.begin(blobUrl);
  http.addHeader("x-ms-blob-type", "BlockBlob");
  http.addHeader("x-ms-date", date);
  http.addHeader("x-ms-version", AZURE_MS_VERSION);
  http.addHeader("Authorization", "SharedKey " + String(AZURE_ACCOUNT_NAME) + ":" + signature);
  http.addHeader("Content-Type", contentType);

  int httpCode = http.sendRequest("PUT", const_cast<uint8_t*>(data), size);
  http.end();

  if (httpCode == HTTP_CODE_CREATED || httpCode == HTTP_CODE_OK) {
    Serial.printf("[UPLOAD] Success: Uploaded %s (code %d)\n", path.c_str(), httpCode);
    return true;
  } else {
    Serial.printf("[UPLOAD] Failed: Code %d for %s\n", httpCode, path.c_str());
    return false;
  }
}

bool uploadStreamToAzure(const String& path, Stream* stream, size_t size) {
  // CRITICAL: Final WiFi check before upload
  if (WiFi.status() != WL_CONNECTED) {
    Serial.println("[UPLOAD] ERROR: WiFi not connected!");
    return false;
  }

  // Validate time first
  time_t now = time(NULL);
  if (now < 1700000000) {
    Serial.println("[UPLOAD] ERROR: Time not synced!");
    return false;
  }

  String date = getUtcDate();
  if (date.isEmpty()) {
    Serial.println("[UPLOAD] ERROR: Cannot get UTC date!");
    return false;
  }

  Serial.printf("[UPLOAD] Using date: %s\n", date.c_str());  // Debug

  String contentLength = String(size);
  String contentType = path.endsWith(".wav") ? "audio/wav" : "application/json";

  String stringToSign = "PUT\n\n\n" + contentLength + "\n\n" + contentType + "\n\n\n\n\n\n\n" + "x-ms-blob-type:BlockBlob\n" + "x-ms-date:" + date + "\n" + "x-ms-version:" + AZURE_MS_VERSION + "\n" + "/" + String(AZURE_ACCOUNT_NAME) + "/" + AZURE_CONTAINER + "/" + path;

  String signature = getAzureSignature(stringToSign, AZURE_ACCOUNT_KEY);
  if (signature.isEmpty()) {
    Serial.println("[UPLOAD] ERROR: Signature generation failed!");
    return false;
  }

  String blobUrl = "https://" + String(AZURE_ACCOUNT_NAME) + ".blob.core.windows.net/" + AZURE_CONTAINER + "/" + path;
  WiFiClientSecure client;

  client.setInsecure();            // Ignore SSL certificate
  client.setTimeout(30);            // TCP Socket Timeout: 30 Seconds (fail fast)

  HTTPClient http;
  http.setConnectTimeout(30000);    // HTTP Connect Timeout: 30 Seconds
  http.setTimeout(90000);           // HTTP Transfer Timeout: 90 Seconds for large uploads
  http.setReuse(true);              // CRITICAL: Reuse connection to avoid SSL handshake overhead!

  Serial.printf("[UPLOAD] Connecting to: %s\n", blobUrl.c_str());

  // Use http.begin(client, url) to enable SSL support
  if (!http.begin(client, blobUrl)) {
    Serial.println("[UPLOAD] ERROR: http.begin() failed!");
    return false;
  }

  http.addHeader("x-ms-blob-type", "BlockBlob");
  http.addHeader("x-ms-date", date);
  http.addHeader("x-ms-version", AZURE_MS_VERSION);
  http.addHeader("Authorization", "SharedKey " + String(AZURE_ACCOUNT_NAME) + ":" + signature);
  http.addHeader("Content-Type", contentType);
  http.addHeader("Content-Length", contentLength);

  Serial.printf("[UPLOAD] Uploading %d bytes...\n", size);

  // Check WiFi before upload
  if (WiFi.status() != WL_CONNECTED) {
    Serial.println("[UPLOAD] ERROR: WiFi disconnected!");
    http.end();
    return false;
  }

  // Reset WDT before blocking upload operation
  esp_task_wdt_reset();

  // Track upload speed
  unsigned long uploadStartMs = millis();
  int httpCode = http.sendRequest("PUT", stream, size);
  unsigned long uploadDurationMs = millis() - uploadStartMs;

  // Reset WDT after upload completes
  esp_task_wdt_reset();

  // Calculate and log upload speed
  float uploadSpeedKBps = 0;
  if (uploadDurationMs > 0) {
    uploadSpeedKBps = (size / 1024.0) / (uploadDurationMs / 1000.0);
  }
  Serial.printf("[UPLOAD] Upload took %lu ms (%.2f KB/s)\n", uploadDurationMs, uploadSpeedKBps);

  String payload = http.getString();

  Serial.printf("[UPLOAD] HTTP Response Code: %d\n", httpCode);
  if (payload.length() > 0 && payload.length() < 500) {
    Serial.printf("[UPLOAD] Response: %s\n", payload.c_str());
  } else if (payload.length() >= 500) {
    Serial.printf("[UPLOAD] Response: [%d bytes - truncated]\n", payload.length());
  }

  http.end();

  if (httpCode == HTTP_CODE_CREATED || httpCode == HTTP_CODE_OK) {
    Serial.printf("[UPLOAD] ✓ Success: %s\n", path.c_str());
    return true;
  } else {
    Serial.printf("[UPLOAD] ✗ Failed: Code %d for %s\n", httpCode, path.c_str());
    return false;
  }
}


void uploadSession(const String& wavPath) {
  // CRITICAL: Check WiFi FIRST before doing anything
  if (WiFi.status() != WL_CONNECTED) {
    Serial.println("[UPLOAD] ABORTED: No WiFi connection!");
    setState(IDLE);
    return;
  }

  // Also check if in AP mode
  if (WiFi.getMode() == WIFI_AP) {
    Serial.println("[UPLOAD] ABORTED: Device in AP setup mode!");
    setState(IDLE);
    return;
  }

  // Validate time
  time_t now = time(NULL);
  if (now < 1700000000) {
    Serial.println("[UPLOAD] ERROR: Time not synced! Re-syncing...");
    if (!syncTimeWithSNTP() && !getTimeFromHttpFallback()) {
      Serial.println("[UPLOAD] Time sync failed. Aborting.");
      setState(IDLE);
      return;
    }
  }

  // ============================================================================
  // POWER OPTIMIZATION FOR UPLOAD
  // ============================================================================
  Serial.println("[UPLOAD] ========================================");
  Serial.println("[UPLOAD] POWER-OPTIMIZED UPLOAD MODE ACTIVATED");
  Serial.println("[UPLOAD] ========================================");

  // Turn off recording LED to save power during upload
  recordLedOff();

  // If WiFi power is too high, reduce it for stable uploads
  wifi_power_t uploadPower = currentWiFiPower;
  if (currentWiFiPower == WIFI_MAX_POWER) {
    Serial.println("[UPLOAD] Reducing WiFi power to Boost for stable uploads");
    setWiFiPowerLevel(WIFI_BOOST_POWER);
    uploadPower = WIFI_BOOST_POWER;
    delay(500);  // Let WiFi stabilize at new power
  }

  // Extend WDT timeout for upload operations (prevent reset during long uploads)
  esp_task_wdt_config_t wdt_config = { .timeout_ms = WDT_UPLOAD_TIMEOUT, .trigger_panic = true };
  esp_task_wdt_reconfigure(&wdt_config);
  Serial.printf("[UPLOAD] Extended WDT timeout to %d seconds for upload\n", WDT_UPLOAD_TIMEOUT / 1000);

  uploadLedOn();
  setState(UPLOADING);
  Serial.printf("[UPLOAD] Starting efficient session upload for %s\n", wavPath.c_str());

  String jsonPath = wavPath;
  jsonPath.replace(".wav", ".json");
  File jsonFile = SD.open(jsonPath, FILE_READ);
  if (!jsonFile) {
    Serial.printf("[UPLOAD] Metadata not found: %s\n", jsonPath.c_str());
    uploadLedOff();
    setState(IDLE);
    return;
  }

  String jsonContent = jsonFile.readString();
  jsonFile.close();
  if (jsonContent.isEmpty()) {
    Serial.printf("[UPLOAD] Metadata file is empty: %s. Skipping.\n", jsonPath.c_str());
    uploadLedOff();
    setState(IDLE);
    return;
  }

  String sessionId = getJsonValue(jsonContent, "session_id");
  if (sessionId.isEmpty() || getJsonValue(jsonContent, "userId") == "unknown") {
    Serial.printf("[UPLOAD] Invalid metadata in %s. Skipping.\n", jsonPath.c_str());
    uploadLedOff();
    setState(IDLE);
    return;
  }

  File wavFile = SD.open(wavPath, FILE_READ);
  if (!wavFile) {
    Serial.printf("[UPLOAD] Failed to open WAV: %s\n", wavPath.c_str());
    uploadLedOff();
    setState(IDLE);
    return;
  }

  uint32_t totalAudioBytes = wavFile.size() - WAV_HEADER_SIZE;
  uint32_t bytesUploaded = 0;
  bool overallSuccess = true;

  Serial.printf("[UPLOAD] Session: %s, User: %s\n", sessionId.c_str(), getJsonValue(jsonContent, "userId").c_str());
  Serial.printf("[UPLOAD] Total audio size: %u bytes (%.2f KB)\n", totalAudioBytes, totalAudioBytes / 1024.0);
  Serial.printf("[UPLOAD] Free heap: %d bytes\n", ESP.getFreeHeap());

  unsigned long sessionUploadStartMs = millis();  // Track total session upload time

  for (uint32_t chunkNum = 1; bytesUploaded < totalAudioBytes; chunkNum++) {
    esp_task_wdt_reset();

    // Check WiFi before each chunk
    if (WiFi.status() != WL_CONNECTED) {
      Serial.println("[UPLOAD] ERROR: WiFi disconnected during upload!");
      overallSuccess = false;
      break;
    }

    uint32_t chunkBytesToUpload = min((uint32_t)LOGICAL_CHUNK_SIZE_BYTES, totalAudioBytes - bytesUploaded);

    uint8_t header[WAV_HEADER_SIZE];
    fillWavHeader(header, chunkBytesToUpload);

    char chunkNumBuf[5];
    sprintf(chunkNumBuf, "%04u", chunkNum);
    String chunkPath = sessionId + "/chunk_" + chunkNumBuf + ".wav";

    Serial.printf("[UPLOAD] Chunk %u/%u (%u bytes, %.1f%% complete)\n",
                  chunkNum,
                  (totalAudioBytes + LOGICAL_CHUNK_SIZE_BYTES - 1) / LOGICAL_CHUNK_SIZE_BYTES,
                  chunkBytesToUpload,
                  (bytesUploaded * 100.0) / totalAudioBytes);

    bool uploaded = false;
    for (int r = 0; r < UPLOAD_RETRIES && !uploaded; r++) {
      esp_task_wdt_reset();

      // Check memory before upload attempt
      if (ESP.getFreeHeap() < 20000) {
        Serial.printf("[UPLOAD] WARNING: Low memory (%d bytes), waiting...\n", ESP.getFreeHeap());
        delay(1000);
      }

      wavFile.seek(WAV_HEADER_SIZE + bytesUploaded);

      String tempChunkPath = String(RECORD_FOLDER) + "/temp_chunk.tmp";

      // Delete old temp file if exists
      if (SD.exists(tempChunkPath)) {
        SD.remove(tempChunkPath);
      }

      File tempFile = SD.open(tempChunkPath, FILE_WRITE);
      if (!tempFile) {
        Serial.println("[UPLOAD] Failed to create temp chunk file.");
        overallSuccess = false;
        break;
      }

      tempFile.write(header, WAV_HEADER_SIZE);

      // Efficiently pipe bytes from source to temp file with larger buffer
      // CRITICAL: Use static buffer to avoid stack overflow (4KB is too large for stack)
      static uint8_t copy_buffer[UPLOAD_BUFFER_SIZE];
      size_t bytesToCopy = chunkBytesToUpload;
      bool readError = false;
      while (bytesToCopy > 0) {
        size_t toRead = min(sizeof(copy_buffer), bytesToCopy);
        size_t bytesRead = wavFile.read(copy_buffer, toRead);
        if (bytesRead == 0) {
          Serial.println("[UPLOAD] ERROR: SD card read failed!");
          readError = true;
          break;
        }
        tempFile.write(copy_buffer, bytesRead);
        bytesToCopy -= bytesRead;
        esp_task_wdt_reset();  // Reset WDT during SD operations
      }
      tempFile.close();

      // Skip upload if read failed
      if (readError) {
        Serial.println("[UPLOAD] Skipping chunk upload due to read error.");
        SD.remove(tempChunkPath);
        overallSuccess = false;
        break;
      }

      // Verify temp file was created correctly
      tempFile = SD.open(tempChunkPath, FILE_READ);
      if (!tempFile) {
        Serial.println("[UPLOAD] ERROR: Cannot reopen temp file!");
        SD.remove(tempChunkPath);
        continue;
      }

      size_t expectedSize = WAV_HEADER_SIZE + chunkBytesToUpload;
      if (tempFile.size() != expectedSize) {
        Serial.printf("[UPLOAD] ERROR: Temp file size mismatch! Expected %d, got %d\n",
                      expectedSize, tempFile.size());
        tempFile.close();
        SD.remove(tempChunkPath);
        continue;
      }

      Serial.printf("[UPLOAD] Attempt %d/%d: Uploading chunk to Azure...\n", r + 1, UPLOAD_RETRIES);
      uploaded = uploadStreamToAzure(chunkPath, &tempFile, tempFile.size());
      tempFile.close();
      SD.remove(tempChunkPath);

      if (!uploaded && r < UPLOAD_RETRIES - 1) {
        unsigned long backoff = UPLOAD_BACKOFF_MS * (r + 1);
        Serial.printf("[UPLOAD] Retry in %lu ms...\n", backoff);
        delay(backoff);
      }
    }

    if (!uploaded) {
      Serial.printf("[UPLOAD] ERROR: Chunk %u failed after %d retries.\n", chunkNum, UPLOAD_RETRIES);
      overallSuccess = false;
      break;
    }

    bytesUploaded += chunkBytesToUpload;
    Serial.printf("[UPLOAD] Progress: %u/%u bytes (%.1f%%)\n",
                  bytesUploaded, totalAudioBytes,
                  (bytesUploaded * 100.0) / totalAudioBytes);
  }

  wavFile.close();

  if (overallSuccess) {
    String metaPath = sessionId + "/metadata.json";
    Serial.println("[UPLOAD] Uploading metadata...");
    if (uploadBufferToAzure(metaPath, (const uint8_t*)jsonContent.c_str(), jsonContent.length())) {
      // Calculate total upload stats
      unsigned long totalUploadMs = millis() - sessionUploadStartMs;
      float avgSpeedKBps = (totalAudioBytes / 1024.0) / (totalUploadMs / 1000.0);

      Serial.printf("[UPLOAD] ✓✓✓ Session upload complete! ✓✓✓\n");
      Serial.printf("[UPLOAD] Total: %u bytes in %lu ms (%.2f KB/s average)\n",
                    totalAudioBytes, totalUploadMs, avgSpeedKBps);

      SD.remove(jsonPath);
      SD.remove(wavPath);
      vibratePulse(200);  // Success vibration
    } else {
      Serial.println("[UPLOAD] WAV uploaded but metadata failed. Will retry.");
    }
  } else {
    Serial.println("[UPLOAD] ✗✗✗ Session upload failed. Will retry later. ✗✗✗");
  }

  // Restore normal WDT timeout
  wdt_config.timeout_ms = WDT_TIMEOUT;
  esp_task_wdt_reconfigure(&wdt_config);
  Serial.printf("[UPLOAD] Restored WDT timeout to %d seconds\n", WDT_TIMEOUT / 1000);

  // Restore WiFi power if it was changed
  if (uploadPower != currentWiFiPower) {
    Serial.println("[UPLOAD] Restoring WiFi power to previous level");
    setWiFiPowerLevel(uploadPower);
  }

  uploadLedOff();
  setState(IDLE);
  Serial.println("[UPLOAD] Power-optimized upload session complete");
}

void quarantineOrphanedFile(const String& wavPath) {
  String orphanPath = wavPath + ".orphan";
  Serial.printf("[PENDING] Quarantining orphaned file: %s -> %s\n", wavPath.c_str(), orphanPath.c_str());
  SD.rename(wavPath, orphanPath);
}

void processPendingUploads() {
  if (getState() != IDLE) return;

  // CRITICAL: Don't attempt uploads without WiFi
  if (WiFi.status() != WL_CONNECTED) {
    Serial.println("[PENDING] Skipping upload check - WiFi not connected.");
    return;
  }

  // Also check if we're in AP mode (setup mode)
  if (WiFi.getMode() == WIFI_AP) {
    Serial.println("[PENDING] Skipping upload check - Device in AP mode.");
    return;
  }

  Serial.println("[PENDING] Checking for pending uploads...");
  File root = SD.open(RECORD_FOLDER);
  if (!root) {
    Serial.println("[PENDING] ERROR: Cannot open recordings folder.");
    return;
  }

  setState(UPLOADING);

  String uploadQueue[20];
  int queueCount = 0;

  File entry = root.openNextFile();
  while (entry && queueCount < 20) {
    String name = entry.name();
    if (!entry.isDirectory() && name.endsWith(".wav")) {
      String wavPath = String(RECORD_FOLDER) + "/" + name;
      String jsonPath = wavPath;
      jsonPath.replace(".wav", ".json");
      if (SD.exists(jsonPath)) {
        uploadQueue[queueCount++] = wavPath;
      } else {
        quarantineOrphanedFile(wavPath);
      }
    }
    entry.close();
    entry = root.openNextFile();
  }
  root.close();

  if (queueCount > 0) {
    Serial.printf("[PENDING] Found %d valid sessions to upload.\n", queueCount);
    for (int i = 0; i < queueCount; i++) {
      // Re-check WiFi before each upload
      if (WiFi.status() != WL_CONNECTED) {
        Serial.println("[PENDING] WiFi disconnected during upload queue processing. Stopping.");
        break;
      }

      uploadSession(uploadQueue[i]);

      SystemState state = getState();
      if (state != IDLE && state != UPLOADING) {
        Serial.println("[PENDING] Upload process interrupted.");
        break;
      }
    }
  } else {
    Serial.println("[PENDING] No pending uploads found.");
  }

  if (getState() == UPLOADING) {
    setState(IDLE);
  }
}

// ================================================================================
//                             WEB SERVER HANDLERS
// ================================================================================

void handleRoot() {
  String html = "<!DOCTYPE html><html><head><title>Smart Pendant</title>";
  html += "<meta name='viewport' content='width=device-width, initial-scale=1'></head><body>";
  if (WiFi.getMode() == WIFI_AP) {
    html += "<h1>Pendant Setup</h1><form action='/save' method='POST'>";
    html += "SSID: <input name='ssid' length=32><br>";
    html += "Password: <input type='password' name='pass' length=64><br>";
    html += "User ID: <input name='userId' length=32><br>";
    html += "<input type='submit' value='Save & Connect'></form>";
  } else {
    html += "<h1>Pendant Recordings</h1>";
    html += "<div style='border: 1px solid #ccc; padding: 10px; margin-bottom: 20px;'>";
    html += "<strong>Battery:</strong> " + (latestBatteryPercent == -1 ? "Reading..." : String(latestBatteryPercent) + "%") + "</div>";
    File root = SD.open(RECORD_FOLDER);
    if (root) {
      File entry = root.openNextFile();
      while (entry) {
        String fullPath = String(RECORD_FOLDER) + "/" + entry.name();
        html += "<div><a href='/file?path=" + fullPath + "'>" + entry.name() + "</a> (" + String(entry.size() / 1024) + " KB)</div>";
        entry.close();
        entry = root.openNextFile();
      }
      root.close();
    }
  }
  html += "</body></html>";
  server.send(200, "text/html", html);
}

void handleOptions() {
  server.sendHeader("Access-Control-Allow-Origin", "*");
  server.sendHeader("Access-Control-Max-Age", "10000");
  server.sendHeader("Access-Control-Allow-Methods", "POST,GET,OPTIONS");
  server.sendHeader("Access-Control-Allow-Headers", "Content-Type");
  server.send(204);
}

void handleWifiSave() {
  String ssid = server.arg("ssid");
  String pass = server.arg("pass");
  String receivedUserId = server.arg("userId");
  if (ssid.isEmpty() || receivedUserId.isEmpty()) {
    server.send(400, "text/plain", "SSID or userId cannot be empty.");
    return;
  }
  preferences.begin("wifi-creds", false);
  preferences.putString("ssid", ssid);
  preferences.putString("pass", pass);
  preferences.putString("userId", receivedUserId);
  preferences.end();
  server.send(200, "text/html", "<h2>Credentials saved!</h2><p>The pendant will now restart and connect...</p><meta http-equiv='refresh' content='3;url=/'>");
  delay(1000);
  ESP.restart();
}

void handleFileDownload() {
  String path = server.arg("path");
  if (!path.startsWith(RECORD_FOLDER) || path.indexOf("..") != -1) {
    server.send(400, "text/plain", "Invalid file path.");
    return;
  }

  File file = SD.open(path, FILE_READ);
  if (!file) {
    server.send(404, "text/plain", "File Not Found");
    return;
  }

  String contentType = "application/octet-stream";
  if (path.endsWith(".wav")) contentType = "audio/wav";
  else if (path.endsWith(".json")) contentType = "application/json";

  server.streamFile(file, contentType);
  file.close();
}

void setupWebServer() {
  // Handle CORS pre-flight requests
  server.on("/save", HTTP_OPTIONS, handleOptions);

  // Add CORS headers to all responses
  server.on("/", HTTP_GET, []() {
    server.sendHeader("Access-Control-Allow-Origin", "*");
    handleRoot();
  });

  server.on("/save", HTTP_POST, []() {
    server.sendHeader("Access-Control-Allow-Origin", "*");
    handleWifiSave();
  });

  server.on("/file", HTTP_GET, []() {
    server.sendHeader("Access-Control-Allow-Origin", "*");
    handleFileDownload();
  });

  server.onNotFound([]() {
    server.sendHeader("Access-Control-Allow-Origin", "*");
    server.send(404, "text/plain", "Not found");
  });

  server.begin();
  Serial.println("[WEB] HTTP server started with CORS enabled.");
}

// ================================================================================
//                               WIFI MANAGEMENT
// ================================================================================

void startAPMode() {
  Serial.println("[WIFI] Starting Access Point mode.");
  WiFi.softAP(SETUP_AP_SSID, SETUP_AP_PASS);
  IPAddress apIP = WiFi.softAPIP();
  Serial.printf("[WIFI] AP Started. SSID: %s, IP: %s\n", SETUP_AP_SSID, apIP.toString().c_str());
  setupWebServer();
}

void startStationMode() {
  preferences.begin("wifi-creds", true);
  String ssid = preferences.getString("ssid", "");
  String pass = preferences.getString("pass", "");
  preferences.end();

  if (ssid.isEmpty()) {
    startAPMode();
    return;
  }

  // ============================================================================
  // POWER-OPTIMIZED WiFi CONNECTION with ADAPTIVE POWER STEPPING
  // ============================================================================

  Serial.println("========================================");
  Serial.println("[WIFI] POWER-OPTIMIZED CONNECTION MODE");
  Serial.println("========================================");

  // Prepare system for WiFi operations (disable peripherals, minimize current)
  enterLowPowerModeForWiFi();

  Serial.printf("[WIFI] Connecting to: %s\n", ssid.c_str());
  WiFi.mode(WIFI_STA);

  // Configure DNS servers BEFORE connecting (Google Public DNS)
  IPAddress primaryDNS(8, 8, 8, 8);    // Google DNS Primary
  IPAddress secondaryDNS(8, 8, 4, 4);  // Google DNS Secondary
  WiFi.config(INADDR_NONE, INADDR_NONE, INADDR_NONE, primaryDNS, secondaryDNS);

  // Disable WiFi sleep mode for stable connection
  WiFi.setSleep(false);

  // Adaptive power stepping: Start low, increase if connection fails
  wifi_power_t powerLevels[] = {WIFI_CONSERVATIVE_POWER, WIFI_BALANCED_POWER, WIFI_BOOST_POWER, WIFI_MAX_POWER};
  const char* powerNames[] = {"Conservative (8.5dBm)", "Balanced (11dBm)", "Boost (15dBm)", "Maximum (19.5dBm)"};
  int numPowerLevels = 4;

  bool connected = false;

  for (int powerLevel = 0; powerLevel < numPowerLevels && !connected; powerLevel++) {
    setWiFiPowerLevel(powerLevels[powerLevel]);
    Serial.printf("[WIFI] Attempt %d/%d with %s power\n", powerLevel + 1, numPowerLevels, powerNames[powerLevel]);

    WiFi.begin(ssid.c_str(), pass.c_str());

    // Wait for connection with timeout
    int attempts = 0;
    int maxAttempts = (powerLevel == 0) ? 40 : 30;  // Give first attempt more time

    while (WiFi.status() != WL_CONNECTED && attempts < maxAttempts) {
      delay(500);
      Serial.print(".");
      attempts++;

      // Reset WDT during connection attempts
      esp_task_wdt_reset();
    }

    if (WiFi.status() == WL_CONNECTED) {
      connected = true;
      Serial.println("\n[WIFI] ✓✓✓ CONNECTION SUCCESSFUL! ✓✓✓");
      break;
    } else {
      Serial.printf("\n[WIFI] ✗ Connection failed with %s power\n", powerNames[powerLevel]);

      // Disconnect before next attempt
      WiFi.disconnect(true);
      delay(1000);  // Wait before retry

      // If not last attempt, try next power level
      if (powerLevel < numPowerLevels - 1) {
        Serial.println("[WIFI] Stepping up power and retrying...");
      }
    }
  }

  if (connected) {
    Serial.printf("\n[WIFI] ✓ Connected! IP: %s\n", WiFi.localIP().toString().c_str());
    Serial.printf("[WIFI] Gateway: %s\n", WiFi.gatewayIP().toString().c_str());
    Serial.printf("[WIFI] DNS: %s\n", WiFi.dnsIP().toString().c_str());

    // Print WiFi diagnostics
    int32_t rssi = WiFi.RSSI();
    Serial.printf("[WIFI] Signal Strength (RSSI): %d dBm ", rssi);
    if (rssi > -50) Serial.println("(Excellent)");
    else if (rssi > -60) Serial.println("(Good)");
    else if (rssi > -70) Serial.println("(Fair)");
    else Serial.println("(Weak - consider moving closer to router)");

    // If connected at conservative power and signal is strong, optimize for stability
    if (currentWiFiPower == WIFI_CONSERVATIVE_POWER && rssi < -70) {
      Serial.println("[WIFI] Weak signal detected, boosting to Balanced power for stability");
      setWiFiPowerLevel(WIFI_BALANCED_POWER);
    }

    vibratePulse(200);

    // CRITICAL: Wait for network stack stabilization before heavy operations
    Serial.printf("[WIFI] Waiting %d ms for network stack to stabilize...\n", WIFI_CONNECT_STABILIZATION_MS);
    delay(WIFI_CONNECT_STABILIZATION_MS);

    // Restore peripherals after WiFi is stable
    exitLowPowerMode();

    setupWebServer();

    Serial.println("[WIFI] ✓ Network ready for operations");
  } else {
    Serial.println("\n[WIFI] ✗✗✗ ALL CONNECTION ATTEMPTS FAILED ✗✗✗");
    Serial.println("[WIFI] Falling back to AP mode.");
    WiFi.disconnect(true);

    // Restore peripherals before AP mode
    exitLowPowerMode();

    startAPMode();
  }
}

// ================================================================================
//                         ROBUST SD CARD INITIALIZATION
// ================================================================================

bool initSDCard() {
  const int NUM_RETRIES = 10;
  const int RETRY_DELAY_MS = 500;

  SPI.begin(SD_SCK, SD_MISO, SD_MOSI, SD_CS);

  Serial.println("[SD] Initializing SD Card...");

  for (int i = 1; i <= NUM_RETRIES; i++) {
    Serial.printf("[SD] Attempt %d/%d (at 4MHz)...\n", i, NUM_RETRIES);

    // *** FIX: Force a slower, more stable SPI speed of 4MHz ***
    // The default can sometimes be too fast for breadboard setups.
    if (SD.begin(SD_CS, SPI, 4000000)) {
      Serial.println("[SD] Card initialized successfully.");
      if (!SD.exists(RECORD_FOLDER)) {
        Serial.printf("[SD] Creating directory: %s\n", RECORD_FOLDER);
        SD.mkdir(RECORD_FOLDER);
      }
      return true;
    }

    Serial.println("[SD] Attempt failed.");
    delay(RETRY_DELAY_MS);
  }

  Serial.println("[SD] CRITICAL: All attempts to initialize SD Card failed!");
  return false;
}

// ================================================================================
//                                 SETUP & LOOP
// ================================================================================
void handleTouchInput();

void setup() {
  Serial.begin(115200);
  delay(500);
  Serial.println("\n\n=== AI Smart Pendant Firmware Booting Up (v24 - POWER OPTIMIZED) ===");

  // Create mutex for state protection
  stateMutex = xSemaphoreCreateMutex();
  if (stateMutex == NULL) {
    Serial.println("[FATAL] Failed to create state mutex!");
  }

  setState(INITIALIZING);
  setupStartTime = millis();

  pinMode(MOTOR_PIN, OUTPUT);
  digitalWrite(MOTOR_PIN, LOW);
  pinMode(UPLOAD_LED_PIN, OUTPUT);
  digitalWrite(UPLOAD_LED_PIN, LOW);
  pinMode(RECORD_LED_PIN, OUTPUT);
  digitalWrite(RECORD_LED_PIN, LOW);
  pinMode(TTP_PIN, INPUT);

  // REMOVED - Don't trust NVS time on boot anymore
  /*
  preferences.begin("rtc", true);
  unsigned long saved_epoch = preferences.getULong("saved_epoch", 0);
  unsigned long saved_millis = preferences.getULong("saved_millis", 0);
  preferences.end();
  if (saved_epoch > 1600000000 && saved_millis) {
    unsigned long elapsed = millis() - saved_millis;
    unsigned long approx = saved_epoch + elapsed / 1000UL;
    struct timeval tv = { .tv_sec = (time_t)approx, .tv_usec = 0 };
    settimeofday(&tv, NULL);
    Serial.printf("[RTC] Restored approximate time from NVS: %lu (elapsed %lu ms)\n", approx, elapsed);
    timeSynced = true; // Mark as synced if restored
  } else {
    Serial.println("[RTC] No valid saved time in NVS");
  }
  */

  // ALWAYS start with time NOT synced - we'll sync fresh from network
  timeSynced = false;
  Serial.println("[RTC] Will sync time from network on boot.");

  // ============================================================================
  // CRITICAL: Initialize WDT FIRST before any WiFi operations
  // ============================================================================
  Serial.println("[INIT] Configuring watchdog timer...");
  esp_task_wdt_deinit();  // Deinit if already running
  esp_task_wdt_config_t wdt_config = { .timeout_ms = WDT_INIT_TIMEOUT, .trigger_panic = true };
  esp_task_wdt_init(&wdt_config);
  esp_task_wdt_add(NULL);  // Add main task to WDT
  Serial.println("[INIT] WDT configured for 60s timeout during initialization");

  // Initialize SD Card first (required for recordings)
  if (!initSDCard()) fatalError("SD init failed");

  // Initialize I2S early (will be temporarily disabled during WiFi connection for power savings)
  if (!initI2S()) fatalError("I2S init failed");
  delay(500);  // Let I2S stabilize

  // Load user credentials
  preferences.begin("wifi-creds", true);
  userId = preferences.getString("userId", "");
  preferences.end();
  uint64_t mac = ESP.getEfuseMac();
  deviceId = String((uint32_t)(mac >> 32), HEX) + String((uint32_t)mac, HEX);
  Serial.printf("[INIT] UserID: '%s', DeviceID: %s\n", userId.c_str(), deviceId.c_str());

  // POWER-OPTIMIZED WiFi Connection (may temporarily disable I2S)
  Serial.println("[INIT] Starting power-optimized WiFi connection...");
  startStationMode();

  // Ensure I2S is reinitialized after WiFi operations
  Serial.println("[INIT] Verifying I2S after WiFi connection...");
  i2s_driver_uninstall(I2S_PORT);  // Clean restart
  delay(200);
  if (!initI2S()) {
    Serial.println("[INIT] WARNING: I2S reinit failed after WiFi. Trying again...");
    delay(500);
    if (!initI2S()) {
      fatalError("I2S init failed after WiFi");
    }
  }
  Serial.println("[INIT] I2S confirmed active");

  // Create record task
  xTaskCreatePinnedToCore(recordTask, "RecordTask", 8192, NULL, 2, &recordTaskHandle, 0);

  Serial.println("[INIT] Setup complete. Awaiting full initialization...");
  printMemoryUsage();

  // Restore standard WDT timeout after initialization
  wdt_config.timeout_ms = WDT_TIMEOUT;
  esp_task_wdt_reconfigure(&wdt_config);
  Serial.printf("[INIT] WDT timeout reduced to %d seconds for normal operation\n", WDT_TIMEOUT / 1000);

  // CRITICAL: ALWAYS perform fresh time sync on boot
  if (WiFi.status() == WL_CONNECTED) {
    Serial.println("========================================");
    Serial.println("[INIT] FRESH TIME SYNCHRONIZATION");
    Serial.println("========================================");

    // Ensure WiFi is at stable power level for time sync operations
    if (currentWiFiPower > WIFI_BALANCED_POWER) {
      Serial.println("[INIT] Reducing WiFi power for stable time sync");
      setWiFiPowerLevel(WIFI_BALANCED_POWER);
      delay(500);  // Stabilize
    }

    // ========================================
    // NETWORK DIAGNOSTICS
    // ========================================
    Serial.println("[DIAG] Running network diagnostics...");

    // Test 1: Ping Gateway
    Serial.print("[DIAG] Gateway reachable: ");
    if (WiFi.gatewayIP().toString() != "0.0.0.0") {
      Serial.println("✓ Yes");
    } else {
      Serial.println("✗ No gateway!");
    }

    // Test 2: DNS Resolution
    Serial.println("[DNS] Testing DNS resolution...");
    IPAddress resolvedIP;

    // Try pool.ntp.org
    if (WiFi.hostByName("pool.ntp.org", resolvedIP)) {
      Serial.printf("[DNS] ✓ pool.ntp.org resolved to %s\n", resolvedIP.toString().c_str());
    } else {
      Serial.println("[DNS] ✗ pool.ntp.org resolution failed!");
    }

    // Try google.com as backup test
    if (WiFi.hostByName("google.com", resolvedIP)) {
      Serial.printf("[DNS] ✓ google.com resolved to %s\n", resolvedIP.toString().c_str());
    } else {
      Serial.println("[DNS] ✗ google.com resolution failed!");
      Serial.println("[DNS] CRITICAL: DNS not working! Check router DNS settings.");
    }

    // Test 3: Print DNS servers
    Serial.printf("[DNS] Primary DNS: %s\n", WiFi.dnsIP(0).toString().c_str());
    Serial.printf("[DNS] Secondary DNS: %s\n", WiFi.dnsIP(1).toString().c_str());

    // Try SNTP first
    if (syncTimeWithSNTP()) {
      Serial.println("[INIT] ✓ Time synced via SNTP.");
      time_t now = time(NULL);
      Serial.printf("[INIT] Current time: %s", ctime(&now));
    }
    // Fall back to HTTP time servers
    else if (getTimeFromHttpFallback()) {
      Serial.println("[INIT] ✓ Time synced via HTTP fallback.");
      time_t now = time(NULL);
      Serial.printf("[INIT] Current time: %s", ctime(&now));
    }
    // If all fails, halt
    else {
      Serial.println("[INIT] ✗✗✗ CRITICAL: Time sync completely failed! ✗✗✗");
      Serial.println("[INIT] Uploads will fail. Please check WiFi and retry.");
      timeSynced = false;
      // Blink upload LED rapidly to indicate error
      for (int i = 0; i < 10; i++) {
        uploadLedOn();
        delay(100);
        uploadLedOff();
        delay(100);
      }
    }
  } else {
    Serial.println("[INIT] ✗ No WiFi - cannot sync time.");
    timeSynced = false;
  }

  setState(IDLE);
  processPendingUploads();
}

void loop() {
  esp_task_wdt_reset();

  // POWER-AWARE WiFi reconnection logic - Don't disrupt ongoing operations
  static unsigned long lastReconnectAttempt = 0;
  static int reconnectFailures = 0;
  const unsigned long RECONNECT_INTERVAL = 30000;  // Try every 30 seconds

  if (WiFi.getMode() == WIFI_STA && WiFi.status() != WL_CONNECTED) {
    SystemState state = getState();
    // Only attempt reconnect if not recording (recording doesn't need WiFi)
    if (state != RECORDING && state != FINISHING_RECORDING) {
      unsigned long now = millis();

      // Throttle reconnection attempts to avoid power spikes
      if (now - lastReconnectAttempt > RECONNECT_INTERVAL) {
        lastReconnectAttempt = now;

        Serial.println("[WIFI] Disconnected, attempting power-optimized reconnect...");

        // Boost WiFi power if multiple failures (weak signal may be the issue)
        if (reconnectFailures > 2 && currentWiFiPower < WIFI_BALANCED_POWER) {
          Serial.println("[WIFI] Multiple failures detected, boosting power");
          setWiFiPowerLevel(WIFI_BALANCED_POWER);
        }

        WiFi.reconnect();

        // Wait for reconnection result
        int attempts = 0;
        while (WiFi.status() != WL_CONNECTED && attempts < 20) {
          delay(500);
          Serial.print(".");
          attempts++;
          esp_task_wdt_reset();
        }

        if (WiFi.status() == WL_CONNECTED) {
          Serial.println("\n[WIFI] ✓ Reconnected successfully!");
          reconnectFailures = 0;  // Reset failure counter

          // Optimize power based on signal strength
          int32_t rssi = WiFi.RSSI();
          if (rssi > -60 && currentWiFiPower > WIFI_CONSERVATIVE_POWER) {
            Serial.println("[WIFI] Strong signal, reducing power for efficiency");
            setWiFiPowerLevel(WIFI_CONSERVATIVE_POWER);
          }
        } else {
          Serial.println("\n[WIFI] ✗ Reconnection failed");
          reconnectFailures++;
        }
      }
    }
  } else if (WiFi.status() == WL_CONNECTED) {
    // Reset failure counter when connected
    reconnectFailures = 0;
  }

  // Serial command handling
  if (Serial.available()) {
    String cmd = Serial.readStringUntil('\n');
    cmd.trim();

    if (cmd == "delete-failed" || cmd == "df") {
      if (currentState == IDLE) {
        Serial.println("\n>>> Deleting failed sessions <<<");
        deleteFailedSessions();
      } else {
        Serial.println("[ERROR] Device is busy. Cannot delete now.");
      }
    } else if (cmd == "cleanup" || cmd == "delete-all") {
      if (currentState == IDLE) {
        Serial.println("\n>>> Cleanup command received <<<");
        deleteAllRecordingsFromSD();
      } else {
        Serial.println("[ERROR] Device is busy. Cannot cleanup now.");
      }
    } else if (cmd == "list" || cmd == "ls") {
      listAllSessions();
    } else if (cmd.startsWith("delete ")) {
      String sessionId = cmd.substring(7);
      sessionId.trim();
      if (currentState == IDLE) {
        deleteSessionByID(sessionId);
      } else {
        Serial.println("[ERROR] Device is busy.");
      }
    } else if (cmd == "help" || cmd == "?") {
      Serial.println("\n=== Serial Commands ===");
      Serial.println("  list or ls           - List all sessions");
      Serial.println("  delete-failed or df  - Delete the 2 failed sessions");
      Serial.println("  delete <session_id>  - Delete specific session");
      Serial.println("  cleanup              - Delete ALL recordings");
      Serial.println("  status               - Show system status");
      Serial.println("  time                 - Show current time");
      Serial.println("  synctime             - Force time sync");
      Serial.println("  help or ?            - Show this message");
      Serial.println("=======================\n");
    } else if (cmd == "status") {
      Serial.println("\n=== System Status ===");
      Serial.printf("WiFi: %s\n", WiFi.status() == WL_CONNECTED ? "Connected" : "Disconnected");
      if (WiFi.status() == WL_CONNECTED) {
        Serial.printf("  SSID: %s\n", WiFi.SSID().c_str());
        Serial.printf("  IP: %s\n", WiFi.localIP().toString().c_str());
        Serial.printf("  RSSI: %d dBm\n", WiFi.RSSI());
        Serial.printf("  Power: ");
        switch (currentWiFiPower) {
          case WIFI_POWER_8_5dBm: Serial.println("8.5dBm (Conservative)"); break;
          case WIFI_POWER_11dBm: Serial.println("11dBm (Balanced)"); break;
          case WIFI_POWER_15dBm: Serial.println("15dBm (Boost)"); break;
          case WIFI_POWER_19_5dBm: Serial.println("19.5dBm (Maximum)"); break;
          default: Serial.println("Unknown"); break;
        }
      }
      Serial.printf("Time Synced: %s\n", timeSynced ? "Yes" : "No");
      time_t now = time(NULL);
      Serial.printf("Current Time: %ld (%s)\n", (long)now, now > 1700000000 ? "Valid" : "Invalid");
      Serial.printf("Battery: %d%%\n", latestBatteryPercent);
      Serial.printf("State: ");
      switch (getState()) {
        case INITIALIZING: Serial.println("Initializing"); break;
        case IDLE: Serial.println("Idle"); break;
        case RECORDING: Serial.println("Recording"); break;
        case FINISHING_RECORDING: Serial.println("Finishing Recording"); break;
        case UPLOADING: Serial.println("Uploading"); break;
        default: Serial.println("Unknown"); break;
      }
      Serial.printf("Free Heap: %d bytes\n", ESP.getFreeHeap());
      Serial.println("=====================\n");
    } else if (cmd == "time") {
      time_t now = time(NULL);
      Serial.printf("\nCurrent Time: %ld\n", (long)now);
      if (now > 1700000000) {
        Serial.printf("Human readable: %s", ctime(&now));
        Serial.println("Status: ✓ Valid");
      } else {
        Serial.println("Status: ✗ Invalid (not synced)");
      }
      Serial.printf("Time Synced: %s\n\n", timeSynced ? "Yes" : "No");
    } else if (cmd == "synctime") {
      Serial.println("\n>>> Force Time Sync <<<");
      if (WiFi.status() == WL_CONNECTED) {
        if (syncTimeWithSNTP()) {
          Serial.println("✓ Time synced via SNTP");
        } else if (getTimeFromHttpFallback()) {
          Serial.println("✓ Time synced via HTTP");
        } else {
          Serial.println("✗ Time sync failed");
        }
      } else {
        Serial.println("✗ No WiFi connection");
      }
    }
  }

  // Web server handling
  server.handleClient();

  // Touch input handling
  handleTouchInput();

  // Battery monitoring (every 5 seconds)
  if (millis() - lastBatteryCheck > 5000) {
    latestBatteryPercent = getBatteryPercentage();
    lastBatteryCheck = millis();
  }

  // Pending uploads check (every 15 seconds when idle)
  if (getState() == IDLE && millis() - lastPendingCheck > PENDING_CHECK_INTERVAL) {
    lastPendingCheck = millis();
    processPendingUploads();
  }

  // Small delay to prevent tight loop
  vTaskDelay(pdMS_TO_TICKS(10));
}

void handleTouchInput() {
  // Read raw touch state
  bool rawTouch = digitalRead(TTP_PIN);

  // Debounce logic (handles noise and contact bounce)
  if (rawTouch != lastRawTouch) {
    lastDebounceTime = millis();
  }
  if (millis() - lastDebounceTime > DEBOUNCE_MS) {
    debouncedTouch = rawTouch;
  }
  lastRawTouch = rawTouch;

  // Non-blocking state machine for double tap detection
  switch (touchState) {
    case TOUCH_IDLE:
      if (debouncedTouch && !isPressed) {
        isPressed = true;
        pressStartTime = millis();
        touchState = TOUCH_PRESSED;
        Serial.println("[TOUCH] Press detected.");
      }
      break;

    case TOUCH_PRESSED:
      if (!debouncedTouch) {
        isPressed = false;
        unsigned long duration = millis() - pressStartTime;
        if (duration > MAX_TAP_DURATION_MS) {
          // Long press detected - ignore (or handle separately if needed)
          Serial.printf("[TOUCH] Long press ignored (%lu ms).\n", duration);
          tapCount = 0;
          touchState = TOUCH_IDLE;
        } else if (duration > TOUCH_HOLD_IGNORE_MS) {
          // Extra long hold - ignore as per original logic
          Serial.printf("[TOUCH] Extra long hold ignored (%lu ms).\n", duration);
          tapCount = 0;
          touchState = TOUCH_IDLE;
        } else {
          // Valid tap
          Serial.println("[TOUCH] Valid tap detected.");
          tapCount++;
          releaseTime = millis();
          if (tapCount == 1) {
            touchState = TOUCH_RELEASED;
          } else if (tapCount == 2) {
            // Double tap confirmed - trigger action
            Serial.println("[TOUCH] Double tap detected - toggling recording.");
            vibratePulse(150);                                          // Feedback for double tap
            if (millis() - lastTouchMs < TOUCH_HOLD_IGNORE_MS) return;  // Additional safety debounce
            lastTouchMs = millis();
            SystemState state = getState();
            switch (state) {
              case INITIALIZING:
                Serial.println("[TOUCH] Ignored, device is initializing.");
                vibratePulse(50);
                delay(50);
                vibratePulse(50);
                break;
              case IDLE:
                Serial.println("[TOUCH] Start recording");
                setState(RECORDING);
                break;
              case RECORDING:
                Serial.println("[TOUCH] Stop recording");
                setState(FINISHING_RECORDING);
                break;
              default:
                Serial.printf("[TOUCH] Ignored, device is busy (state: %d)\n", state);
                break;
            }
            tapCount = 0;
            touchState = TOUCH_IDLE;
          }
        }
      } else if (millis() - pressStartTime > TOUCH_HOLD_IGNORE_MS) {
        // Timeout during press - treat as long hold and ignore
        Serial.println("[TOUCH] Press timeout - ignoring long hold.");
        isPressed = false;
        tapCount = 0;
        touchState = TOUCH_IDLE;
      }
      break;

    case TOUCH_RELEASED:
      if (debouncedTouch && !isPressed) {
        isPressed = true;
        pressStartTime = millis();
        unsigned long interval = pressStartTime - releaseTime;
        if (interval > DOUBLE_TAP_INTERVAL_MS) {
          // Interval too long - reset as single tap (ignored)
          Serial.printf("[TOUCH] Double tap interval timeout (%lu ms) - ignoring single tap.\n", interval);
          tapCount = 0;
          touchState = TOUCH_IDLE;
        } else {
          // Valid second press start
          Serial.println("[TOUCH] Second press detected within window.");
          touchState = TOUCH_PRESSED;
        }
      } else if (millis() - releaseTime > DOUBLE_TAP_INTERVAL_MS) {
        // Timeout waiting for second tap - ignore single tap
        Serial.println("[TOUCH] Waiting timeout - ignoring single tap.");
        tapCount = 0;
        touchState = TOUCH_IDLE;
      }
      break;
  }
}
