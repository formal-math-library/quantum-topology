/-
Checked runs of the band-moved cores that avoid the rims of the two rectangles.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.NullPolygon
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedCoresRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleObstacle
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.SafeRuns

/-!
# Runs round the two rims

With the bore of the band moved, the two cores are carried, off the rim of the band's rectangle,
to two triangles on either side of a plane across it, each crossing the rectangle once.  The first
core alone is carried off the rim of the handle's rectangle, and the second off that of the band's,
to triangles crossing once; the second core contracts off the rim of the handle's rectangle by
deletions of vertices.  Coordinates are in the unit `1/200000`.

## Main results

* `FarFloer.HaydenSundberg.bandPair_run`, `FarFloer.HaydenSundberg.bandFirst_run`,
  `FarFloer.HaydenSundberg.bandSecond_run`, `FarFloer.HaydenSundberg.bandSecond_contracts`.
-/

open Knot Knot.PolygonChain

namespace FarFloer.HaydenSundberg

/-- The sides of the rectangle of the handle. -/
def handleRim : List (Point × Point) :=
  rectSides (-9600000) 110200000 708500000 (-300000) 300000

/-- The sides of the rectangle of the band. -/
def bandRim : List (Point × Point) :=
  rectSides 66900000 94200000 648500000 (-300000) 300000

/-- The moves of the two cores. -/
def bandPairSteps : List Step :=
  [
    .delete 1 0, .delete 1 1, .delete 1 1, .delete 1 1, .delete 1 4, .delete 1 5, .delete 1 5,
    .delete 1 5, .delete 1 5, .delete 1 6, .delete 1 8, .delete 1 8, .delete 1 9, .delete 1 10,
    .delete 1 10, .delete 1 10, .delete 1 11, .delete 1 11, .delete 1 11, .delete 1 11,
    .delete 1 12, .delete 1 12, .delete 1 13, .delete 1 14, .delete 1 14, .delete 1 14,
    .delete 1 14, .delete 1 14, .delete 1 15, .delete 1 15, .delete 1 15, .delete 1 16,
    .delete 1 18, .delete 1 21, .delete 1 21, .delete 1 22, .delete 1 23, .delete 1 28,
    .delete 1 28, .delete 1 28, .delete 1 32, .delete 1 32, .delete 1 33, .delete 1 34,
    .delete 1 34, .delete 1 36, .delete 1 39, .delete 1 39, .delete 1 39, .delete 1 40,
    .delete 1 41, .delete 1 42, .delete 1 42, .delete 1 42, .delete 1 43, .delete 1 44,
    .delete 1 45, .delete 1 46, .delete 1 47, .delete 1 48, .delete 1 48, .delete 1 48,
    .delete 1 48, .delete 1 48, .delete 1 49, .delete 1 49, .delete 1 49, .delete 1 50,
    .delete 1 50, .delete 1 51, .delete 1 51, .delete 1 52, .delete 1 52, .delete 1 52,
    .delete 1 52, .delete 1 53, .delete 0 0, .delete 0 1, .delete 0 1, .delete 0 2, .delete 0 3,
    .delete 0 3, .delete 0 4, .delete 0 4, .delete 0 4, .delete 0 5, .delete 0 6, .delete 0 7,
    .delete 0 8, .delete 0 8, .delete 0 8, .delete 0 9, .delete 0 9, .delete 0 10, .delete 0 11,
    .delete 0 11, .delete 0 12, .delete 0 12, .delete 0 13, .delete 0 13, .delete 0 13,
    .delete 0 13, .delete 0 13, .delete 0 14, .delete 0 15, .delete 0 15, .delete 0 16,
    .delete 0 17, .delete 0 18, .delete 0 19, .delete 0 19, .delete 0 20, .delete 0 22,
    .delete 0 23, .delete 0 23, .delete 0 24, .delete 0 27, .delete 0 28, .delete 0 29,
    .delete 0 30, .delete 0 31, .delete 0 32, .delete 0 32, .delete 0 33, .delete 0 34,
    .delete 0 35, .delete 0 35, .delete 0 35, .delete 0 35, .delete 0 35, .delete 0 36,
    .delete 0 36, .delete 0 36, .delete 0 37, .delete 0 38, .delete 0 39, .delete 0 40,
    .delete 0 41, .delete 0 41, .delete 0 43, .delete 0 43, .delete 0 43, .delete 0 43,
    .delete 0 44, .delete 0 45, .delete 0 46, .delete 0 46, .delete 0 47, .delete 0 51,
    .delete 0 51, .delete 0 51, .delete 0 52, .delete 0 52, .delete 0 53, .delete 0 54,
    .delete 0 55, .delete 1 0, .delete 1 1, .delete 1 1, .delete 1 3, .delete 1 5, .delete 1 6,
    .delete 1 8, .delete 1 10, .delete 1 12, .delete 1 13, .delete 1 13, .delete 1 13, .delete 1 14,
    .delete 1 17, .delete 1 18, .delete 1 20, .delete 1 23, .delete 1 25, .delete 1 25,
    .delete 1 26, .delete 1 28, .delete 0 0, .delete 0 1, .delete 0 2, .delete 0 2, .delete 0 3,
    .delete 0 5, .delete 0 6, .delete 0 6, .delete 0 7, .delete 0 7, .delete 0 8, .delete 0 11,
    .delete 0 11, .delete 0 12, .delete 0 14, .delete 0 15, .delete 0 16, .delete 0 16,
    .delete 0 17, .delete 0 18, .delete 0 19, .delete 0 19, .delete 0 20, .delete 0 28, .delete 0 1,
    .delete 0 1, .delete 0 2, .delete 0 2, .delete 0 3, .delete 0 3, .delete 0 4, .delete 0 11,
    .delete 0 13, .delete 0 17, .delete 0 17, .delete 0 19, .delete 1 0, .delete 1 1, .delete 1 2,
    .delete 1 3, .delete 1 3, .delete 1 17, .delete 1 0, .delete 1 1, .delete 1 2, .delete 1 3,
    .delete 1 19, .delete 0 0, .delete 0 0, .delete 0 6, .delete 0 16, .delete 0 0, .delete 0 2,
    .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 0, .delete 1 4, .delete 1 4, .delete 1 14,
    .delete 1 0, .delete 1 1, .delete 0 0, .delete 0 7, .insert 0 6 (77716297, 649800004, -419989),
    .delete 0 12, .insert 1 1 (226000010, 598300032, -9980), .delete 1 12,
    .insert 1 7 (80466953, 650000001, 12), .delete 1 12, .insert 0 9 (24000012, 219800033, 60015),
    .delete 0 12, .insert 0 1 (22800009, 399260029, 42018), .delete 0 12,
    .insert 0 3 (110433280, 586379993, -1749987), .delete 0 12,
    .insert 1 2 (77714623, 649800002, -419992), .delete 1 12,
    .insert 1 11 (80469175, 650000003, -9), .delete 1 12, .delete 1 5, .delete 1 0, .delete 1 0,
    .delete 1 0, .insert 1 4 (80468953, 650000001, -4), .delete 1 8,
    .insert 0 2 (142792202, 606779990, 678008), .delete 0 12,
    .insert 1 6 (84000014, 434600030, 140016), .delete 1 8, .insert 0 8 (236000013, 647000031, 16),
    .delete 0 12, .delete 1 4, .delete 0 2, .insert 0 6 (80469384, 650000000, 12), .delete 0 11,
    .insert 1 2 (128330383, 616340007, 433996), .delete 1 7, .insert 1 6 (80469720, 650000003, 0),
    .delete 1 7, .insert 1 5 (89600016, 451540029, 126016), .delete 1 7,
    .insert 1 1 (107282868, 526770023, -436987), .delete 1 7,
    .insert 1 0 (112293987, 591466512, -1400455), .delete 1 7,
    .insert 1 1 (131537665, 621314703, 800887), .delete 1 7,
    .insert 0 7 (89129992, 401314021, -384987), .delete 0 11, .delete 0 0, .delete 0 9, .delete 1 0,
    .delete 0 8, .insert 1 1 (113597119, 553641015, -175693), .delete 1 6,
    .insert 0 0 (92640014, 612399871, 40177), .delete 0 8, .insert 1 3 (80470969, 650000008, 10),
    .delete 1 6, .insert 0 1 (89088016, 623679859, 28191), .delete 0 8,
    .insert 0 0 (80636831, 649999920, 110), .delete 0 8, .insert 1 0 (137359723, 598964127, -17554),
    .delete 1 6, .insert 1 5 (113145653, 626378006, 177801), .delete 1 6,
    .insert 0 3 (114838742, 609459940, -67521), .delete 0 8, .insert 0 6 (80472366, 650000008, 5),
    .delete 0 8, .insert 1 5 (80056642, 649970002, -63000), .delete 1 6, .delete 1 0,
    .insert 0 7 (80056177, 649970008, -62994), .delete 0 8,
    .insert 1 3 (113461676, 575462114, -69642), .delete 1 5,
    .insert 0 1 (79354216, 649919005, -170092), .delete 0 8,
    .insert 1 0 (111389905, 625003314, 135542), .delete 1 5,
    .insert 0 2 (80413776, 649995951, -8494), .delete 0 8,
    .insert 1 3 (120293098, 614274892, -12286), .delete 1 5,
    .insert 1 3 (77990259, 649820003, -377990), .delete 1 5, .delete 0 1, .delete 0 6,
    .insert 1 3 (113254497, 580416232, -49121), .delete 1 5,
    .insert 0 4 (134406161, 607583974, 454349), .delete 0 6,
    .insert 0 0 (116795482, 609272345, -15336), .delete 0 6,
    .insert 1 0 (108049941, 627484982, 84185), .delete 1 5, .delete 0 5, .delete 1 2, .delete 1 3,
    .delete 0 1, .delete 0 2, .insert 0 1 (116793038, 609272345, -15364), .delete 0 3,
    .insert 1 0 (108060994, 627484982, 84185), .delete 1 3,
    .insert 0 0 (79318775, 649916432, -175501), .delete 0 3,
    .insert 1 0 (78168798, 649832957, -350784), .delete 1 3,
    .insert 1 2 (108066548, 627484982, 84215), .delete 1 3,
    .insert 1 2 (85777861, 645670151, 16201), .delete 1 3,
    .insert 1 2 (86430726, 649418048, -350784), .delete 1 3,
    .insert 1 0 (86014611, 645704715, 16571), .delete 1 3,
    .insert 0 0 (76066088, 649800004, -419989), .delete 0 3,
    .insert 1 0 (86122662, 646668952, -78818), .delete 1 1,
    .insert 0 2 (101496853, 624493676, -167334), .delete 0 1,
    .insert 0 1 (76063061, 649797697, -419989), .delete 0 3,
    .insert 1 1 (86465487, 649414740, -350784), .delete 1 3,
    .insert 1 1 (108067556, 627487600, 84011), .delete 1 1,
    .insert 0 0 (98477058, 624518788, -147025), .delete 0 3,
    .insert 1 1 (87207463, 646312464, 696557), .delete 1 3,
    .insert 1 0 (108099838, 627493451, 83934), .delete 1 3,
    .insert 0 0 (94039758, 629523253, -201062), .delete 0 1,
    .insert 1 1 (122107228, 631430047, -97355), .delete 1 3,
    .insert 1 0 (122227890, 631436321, -78661), .delete 1 1,
    .insert 1 1 (87298978, 646165508, 696557), .delete 1 3,
    .insert 0 1 (79115792, 649893865, -170436), .delete 0 1,
    .insert 0 2 (74493964, 649406126, -457001), .delete 0 3,
    .insert 0 1 (79049891, 649868747, -170436), .delete 0 1,
    .insert 0 0 (93226425, 630657991, -201062), .delete 0 1,
    .insert 0 2 (86623172, 637266764, -291279), .delete 0 1,
    .insert 0 1 (74451837, 649406262, -457001), .delete 0 3,
    .insert 1 0 (122228203, 631435226, -78643), .delete 1 3,
    .insert 1 1 (122300000, 630732229, -78643), .delete 1 3,
    .insert 0 1 (72023459, 649868747, -170436), .delete 0 1,
    .insert 1 1 (122563965, 630744348, -78239), .delete 1 3,
    .insert 0 0 (86613154, 637267723, -291279), .delete 0 1,
    .insert 0 2 (81767738, 642104066, -357307), .delete 0 1]

/-- The ends of the moves of the two cores. -/
def bandPairTriangles : List (List Point) :=
  [
    [
      (81767738, 642104066, -357307),
      (74451837, 649406262, -457001), (72023459, 649868747, -170436)],
    [
      (86465487, 649414740, -350784),
      (122563965, 630744348, -78239), (87298978, 646165508, 696557)]]

set_option maxRecDepth 100000 in
/-- **The run of the two cores.** -/
theorem bandPair_run : run bandPairSteps (bandMovedCores) = some bandPairTriangles :=
  eq_some_of_runsFastB (K := 2000000000) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The moves of the two cores miss the rim. -/
theorem bandPair_safe : runSafe (clearOf bandRim) bandPairSteps (bandMovedCores) = true :=
  runSafe_of_safeNow (fast := clearFastB 66900000 94200000 648500000 (-300000) 300000)
    (fun _ _ _ h => clearOf_of_clearFastB (by norm_num) (by norm_num) h) (by decide +kernel)

/-- The moves of the first core. -/
def bandFirstSteps : List Step :=
  [
    .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 0, .delete 0 1, .delete 0 1, .delete 0 2,
    .delete 0 2, .delete 0 3, .delete 0 3, .delete 0 4, .delete 0 5, .delete 0 5, .delete 0 6,
    .delete 0 7, .delete 0 7, .delete 0 8, .delete 0 9, .delete 0 9, .delete 0 10, .delete 0 11,
    .delete 0 12, .delete 0 12, .delete 0 12, .delete 0 13, .delete 0 14, .delete 0 14,
    .delete 0 14, .delete 0 14, .delete 0 15, .delete 0 15, .delete 0 16, .delete 0 18,
    .delete 0 18, .delete 0 19, .delete 0 19, .delete 0 20, .delete 0 21, .delete 0 22,
    .delete 0 23, .delete 0 24, .delete 0 25, .delete 0 26, .delete 0 26, .delete 0 26,
    .delete 0 27, .delete 0 27, .delete 0 28, .delete 0 28, .delete 0 29, .delete 0 30,
    .delete 0 30, .delete 0 31, .delete 0 31, .delete 0 31, .delete 0 31, .delete 0 31,
    .delete 0 31, .delete 0 32, .delete 0 33, .delete 0 33, .delete 0 34, .delete 0 34,
    .delete 0 34, .delete 0 35, .delete 0 36, .delete 0 36, .delete 0 36, .delete 0 36,
    .delete 0 36, .delete 0 37, .delete 0 37, .delete 0 37, .delete 0 38, .delete 0 38,
    .delete 0 39, .delete 0 39, .delete 0 40, .delete 0 41, .delete 0 42, .delete 0 43,
    .delete 0 43, .delete 0 45, .delete 0 47, .delete 0 48, .delete 0 48, .delete 0 49, .delete 0 0,
    .delete 0 0, .delete 0 1, .delete 0 1, .delete 0 2, .delete 0 3, .delete 0 3, .delete 0 4,
    .delete 0 4, .delete 0 5, .delete 0 5, .delete 0 6, .delete 0 6, .delete 0 7, .delete 0 8,
    .delete 0 9, .delete 0 9, .delete 0 9, .delete 0 10, .delete 0 11, .delete 0 11, .delete 0 12,
    .delete 0 12, .delete 0 13, .delete 0 13, .delete 0 13, .delete 0 13, .delete 0 14,
    .delete 0 15, .delete 0 16, .delete 0 16, .delete 0 2, .delete 0 3, .delete 0 3, .delete 0 4,
    .delete 0 5, .delete 0 6, .delete 0 7, .delete 0 7, .delete 0 8, .delete 0 0, .delete 0 2,
    .delete 0 3, .delete 0 4, .delete 0 4, .delete 0 0]

/-- The ends of the moves of the first core. -/
def bandFirstTriangles : List (List Point) :=
  [
    [
      (50400013, 709999830, 217), (124000013, 342000030, 43919), (140000013, 758000030, 17)]]

set_option maxRecDepth 100000 in
/-- **The run of the first core.** -/
theorem bandFirst_run : run bandFirstSteps ([bandMovedCores.getD 0 []]) = some bandFirstTriangles :=
  eq_some_of_runsFastB (K := 2000000000) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The moves of the first core miss the rim. -/
theorem bandFirst_safe :
    runSafe (clearOf handleRim) bandFirstSteps ([bandMovedCores.getD 0 []]) = true :=
  runSafe_of_safeNow (fast := clearFastB (-9600000) 110200000 708500000 (-300000) 300000)
    (fun _ _ _ h => clearOf_of_clearFastB (by norm_num) (by norm_num) h) (by decide +kernel)

/-- The moves of the second core. -/
def bandSecondSteps : List Step :=
  [
    .delete 0 0, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 4, .delete 0 5, .delete 0 5,
    .delete 0 5, .delete 0 5, .delete 0 5, .delete 0 5, .delete 0 5, .delete 0 5, .delete 0 6,
    .delete 0 6, .delete 0 7, .delete 0 8, .delete 0 9, .delete 0 9, .delete 0 11, .delete 0 12,
    .delete 0 13, .delete 0 14, .delete 0 15, .delete 0 15, .delete 0 16, .delete 0 16,
    .delete 0 17, .delete 0 19, .delete 0 19, .delete 0 19, .delete 0 19, .delete 0 22,
    .delete 0 23, .delete 0 23, .delete 0 24, .delete 0 24, .delete 0 24, .delete 0 24,
    .delete 0 25, .delete 0 25, .delete 0 26, .delete 0 27, .delete 0 27, .delete 0 27,
    .delete 0 28, .delete 0 29, .delete 0 29, .delete 0 30, .delete 0 30, .delete 0 30,
    .delete 0 31, .delete 0 34, .delete 0 34, .delete 0 34, .delete 0 35, .delete 0 37,
    .delete 0 39, .delete 0 39, .delete 0 40, .delete 0 41, .delete 0 42, .delete 0 43,
    .delete 0 43, .delete 0 45, .delete 0 45, .delete 0 45, .delete 0 46, .delete 0 47,
    .delete 0 48, .delete 0 49, .delete 0 51, .delete 0 52, .delete 0 53, .delete 0 54, .delete 0 3,
    .delete 0 3, .delete 0 5, .delete 0 6, .delete 0 6, .delete 0 7, .delete 0 9, .delete 0 11,
    .delete 0 11, .delete 0 11, .delete 0 11, .delete 0 12, .delete 0 13, .delete 0 16,
    .delete 0 17, .delete 0 17, .delete 0 17, .delete 0 17, .delete 0 17, .delete 0 18,
    .delete 0 21, .delete 0 21, .delete 0 22, .delete 0 23, .delete 0 26, .delete 0 28, .delete 0 0,
    .delete 0 1, .delete 0 3, .delete 0 3, .delete 0 4, .delete 0 6, .delete 0 6, .delete 0 6,
    .delete 0 9, .delete 0 9, .delete 0 15, .delete 0 0, .delete 0 0, .delete 0 2, .delete 0 6,
    .delete 0 7, .delete 0 9, .delete 0 0, .delete 0 3, .delete 0 4, .delete 0 7,
    .insert 0 3 (80452327, 649999995, -630010), .delete 0 7,
    .insert 0 0 (94445247, 648200029, -62988), .delete 0 7,
    .insert 0 2 (80441010, 649999998, -1071008), .delete 0 7,
    .insert 0 5 (110000015, 684000029, 18), .delete 0 7, .insert 0 6 (142354556, 606570012, 514988),
    .delete 0 7, .insert 0 0 (98996584, 636971010, -1315506), .delete 0 7,
    .insert 0 1 (133682964, 612650212, 148887), .delete 0 7, .delete 0 3, .delete 0 5, .delete 0 0,
    .delete 0 2]

/-- The ends of the moves of the second core. -/
def bandSecondTriangles : List (List Point) :=
  [
    [
      (80441010, 649999998, -1071008),
      (142354556, 606570012, 514988), (94445247, 648200029, -62988)]]

set_option maxRecDepth 100000 in
/-- **The run of the second core.** -/
theorem bandSecond_run :
    run bandSecondSteps ([bandMovedCores.getD 1 []]) = some bandSecondTriangles :=
  eq_some_of_runsFastB (K := 2000000000) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The moves of the second core miss the rim. -/
theorem bandSecond_safe :
    runSafe (clearOf bandRim) bandSecondSteps ([bandMovedCores.getD 1 []]) = true :=
  runSafe_of_safeNow (fast := clearFastB 66900000 94200000 648500000 (-300000) 300000)
    (fun _ _ _ h => clearOf_of_clearFastB (by norm_num) (by norm_num) h) (by decide +kernel)

/-- The deletions that contract the second core. -/
def bandSecondDeletions : List ℕ :=
  [
    14, 5, 33, 62, 121, 4, 73, 62, 46, 113, 40, 111, 22, 16, 63, 14, 14, 29, 11, 72, 10, 50, 3, 49,
    4, 35, 64, 86, 52, 10, 1, 19, 89, 17, 68, 41, 30, 24, 34, 7, 79, 48, 57, 74, 79, 34, 30, 20, 12,
    77, 38, 43, 56, 33, 37, 19, 34, 0, 52, 30, 41, 64, 62, 28, 24, 1, 1, 45, 35, 9, 45, 41, 10, 43,
    3, 18, 48, 28, 9, 44, 22, 23, 38, 44, 40, 37, 41, 7, 20, 15, 23, 27, 3, 19, 22, 26, 19, 21, 11,
    9, 10, 2, 23, 2, 9, 2, 8, 12, 13, 16, 15, 4, 4, 3, 9, 2, 8, 7, 3, 2, 1, 1, 1, 4, 1, 2, 0, 0]

set_option maxRecDepth 100000 in
/-- **The second core contracts** off the rim of the handle's rectangle. -/
theorem bandSecond_contracts :
    contractsTo (clearFastB (-9600000) 110200000 708500000 (-300000) 300000) bandSecondDeletions
      (bandMovedCores.getD 1 []) = true := by
  decide +kernel

end FarFloer.HaydenSundberg
