/-
Four Montesinos codes of the type (2, 3, 5) told apart from their mirror images.
-/
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Montesinos.Small.Certificate
import Canon.Knot.Montesinos

/-!
# Chirality of four Montesinos codes of type (2, 3, 5)

The codes of `(e; 1/2, a/3, b/5)` and `(-e - 3; 1/2, (3 - a)/3, (5 - b)/5)` draw mirror images.
For four of them, of determinant 7, 11, 49 and 77, the bracket does not tell the two apart.  A
dihedral shadow sum modulo 7, 11, 49 and 7 takes a value on the code that it takes on no
colouring of the mirror image, so the two codes are not Reidemeister equivalent.

## Main results

* `Montesinos.Dihedral.not_reidemeisterEquiv_mirror_seven` and the same for `eleven`, `fortyNine`
  and `seventySeven`
-/

namespace Montesinos.Dihedral

open Diagram (montesinosOfRat)

/-- The table of the code of `(-1) [1 / 2, 1 / 3, 2 / 5]`. -/
def seven : Table 7 where
  colour :=
    [0, 6, 5, 6, 1, 0, 6, 0, 1, 5, 2, 5, 4, 1, 5, 1, 0, 4, 1, 4, 1, 2, 3, 2, 2, 3, 4, 3, 6, 1,
     3, 1, 4, 6, 1, 6, 4, 6, 1, 6]
  region :=
    [0, 6, 6, 0, 0, 0, 6, 1, 6, 6, 3, 2, 6, 2, 3, 5, 6, 5, 3, 1, 3, 6, 4, 5, 4, 6, 5, 5, 3, 5,
     5, 3, 3, 3, 5, 1, 6, 0, 1, 5]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, true, false, true, false]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (13, 0), (15, 1), (16, 0), (18, 0), (19, 3), (32, 0), (17, 1), (12, 0),
     (14, 2), (11, 0), (9, 1), (10, 2), (21, 0), (23, 1), (24, 0), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (37, 0), (38, 0), (39, 1), (35, 0), (36, 2), (26, 0), (27, 3), (30, 0),
     (33, 1), (34, 2), (25, 1), (28, 0), (29, 3), (31, 0), (20, 0), (22, 0)]

/-- The table of the code of `(-2) [1 / 2, 2 / 3, 3 / 5]`. -/
def sevenMirror : Table 7 where
  colour :=
    [0, 6, 5, 6, 1, 0, 6, 0, 1, 5, 2, 5, 5, 2, 6, 2, 0, 1, 2, 1, 5, 6, 0, 6, 4, 5, 6, 5, 5, 0,
     2, 0, 1, 4, 0, 4, 2, 4, 6, 4, 4, 6, 1, 6]
  region :=
    [0, 6, 6, 0, 0, 0, 6, 1, 6, 6, 3, 2, 3, 6, 0, 2, 6, 2, 0, 1, 0, 6, 1, 5, 0, 5, 1, 4, 1, 6,
     3, 4, 0, 4, 3, 1, 6, 5, 1, 3, 6, 0, 1, 5]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, true, false, true, false, true, false,
     true, false]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (16, 0), (17, 0), (18, 2), (19, 1), (32, 0), (15, 0), (13, 1), (10, 0),
     (11, 3), (12, 0), (14, 2), (21, 0), (23, 1), (26, 0), (9, 1), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (41, 0), (42, 0), (43, 1), (38, 0), (40, 2), (37, 0), (39, 1), (35, 0),
     (36, 2), (30, 0), (33, 1), (34, 2), (24, 0), (25, 3), (27, 1), (28, 0), (29, 3), (31, 0),
     (20, 0), (22, 0)]

/-- The table of the code of `(-2) [1 / 2, 1 / 3, 4 / 5]`. -/
def eleven : Table 11 where
  colour :=
    [0, 9, 7, 9, 2, 0, 9, 0, 1, 7, 2, 7, 6, 1, 7, 1, 0, 6, 1, 6, 5, 2, 10, 2, 2, 10, 7, 10, 10,
     7, 4, 7, 7, 4, 1, 4, 6, 5, 4, 5, 1, 5, 9, 5, 5, 9, 2, 9]
  region :=
    [0, 9, 9, 0, 0, 0, 9, 2, 9, 9, 4, 3, 9, 3, 4, 8, 9, 8, 4, 2, 4, 9, 1, 1, 1, 9, 9, 1, 9, 9,
     6, 1, 6, 9, 3, 1, 4, 1, 3, 2, 9, 7, 2, 3, 9, 0, 2, 7]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, true, false,
     true, false, true, false, true, false]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (13, 0), (15, 1), (16, 0), (18, 0), (19, 3), (36, 0), (17, 1), (12, 0),
     (14, 2), (11, 0), (9, 1), (10, 2), (21, 0), (23, 1), (24, 0), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (45, 0), (46, 0), (47, 1), (42, 0), (44, 2), (41, 0), (43, 1), (39, 0),
     (40, 2), (34, 0), (37, 1), (38, 2), (20, 0), (22, 2), (25, 0), (26, 2), (27, 1), (28, 0),
     (29, 0), (30, 2), (31, 1), (32, 0), (33, 0), (35, 0)]

/-- The table of the code of `(-1) [1 / 2, 2 / 3, 1 / 5]`. -/
def elevenMirror : Table 11 where
  colour :=
    [0, 9, 7, 9, 2, 0, 9, 0, 1, 7, 2, 7, 7, 2, 8, 2, 0, 1, 2, 1, 0, 8, 5, 8, 3, 0, 8, 0, 6, 3,
     0, 3, 9, 6, 3, 6, 1, 9, 6, 9, 5, 9, 2, 9]
  region :=
    [0, 9, 9, 0, 0, 0, 9, 2, 9, 9, 4, 3, 4, 9, 10, 3, 9, 3, 10, 2, 10, 9, 7, 1, 10, 1, 7, 4, 10,
     4, 7, 7, 10, 7, 7, 10, 10, 10, 7, 2, 9, 0, 2, 7]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, true, false,
     true, false]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (16, 0), (17, 0), (18, 2), (19, 1), (36, 0), (15, 0), (13, 1), (10, 0),
     (11, 3), (12, 0), (14, 2), (21, 0), (23, 1), (26, 0), (9, 1), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (41, 0), (42, 0), (43, 1), (39, 0), (40, 2), (22, 0), (37, 1), (38, 2),
     (20, 2), (25, 0), (27, 1), (30, 0), (32, 0), (35, 0), (24, 2), (29, 0), (31, 1), (33, 1),
     (34, 0), (28, 0)]

/-- The table of the code of `0 [1 / 2, 1 / 3, 4 / 5]`. -/
def fortyNine : Table 49 where
  colour :=
    [0, 13, 26, 13, 36, 0, 13, 0, 1, 26, 2, 26, 25, 1, 26, 1, 0, 25, 1, 25, 36, 2, 17, 2, 2, 17,
     32, 17, 17, 32, 47, 32, 32, 47, 13, 47, 25, 36, 47, 36]
  region :=
    [0, 13, 13, 0, 0, 0, 13, 36, 13, 13, 38, 37, 13, 37, 38, 12, 13, 12, 38, 36, 38, 13, 4, 47,
     4, 13, 19, 47, 19, 13, 34, 47, 34, 13, 0, 47, 38, 47, 0, 36]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (13, 0), (15, 1), (16, 0), (18, 0), (19, 3), (36, 0), (17, 1), (12, 0),
     (14, 2), (11, 0), (9, 1), (10, 2), (21, 0), (23, 1), (24, 0), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (34, 0), (39, 0), (37, 1), (38, 2), (20, 0), (22, 2), (25, 0), (26, 2),
     (27, 1), (28, 0), (29, 0), (30, 2), (31, 1), (32, 0), (33, 0), (35, 0)]

/-- The table of the code of `(-3) [1 / 2, 2 / 3, 1 / 5]`. -/
def fortyNineMirror : Table 49 where
  colour :=
    [0, 13, 26, 13, 36, 0, 13, 0, 1, 26, 2, 26, 26, 2, 27, 2, 0, 1, 2, 1, 12, 27, 42, 27, 46,
     12, 27, 12, 31, 46, 12, 46, 16, 31, 46, 31, 1, 16, 31, 16, 42, 16, 39, 16, 16, 39, 13, 39,
     39, 13, 36, 13]
  region :=
    [0, 13, 13, 0, 0, 0, 13, 36, 13, 13, 38, 37, 38, 13, 14, 37, 13, 37, 14, 36, 14, 13, 29, 47,
     14, 47, 29, 32, 14, 32, 29, 17, 14, 17, 29, 2, 14, 2, 29, 36, 13, 3, 36, 29, 13, 26, 36, 3,
     13, 0, 36, 26]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, true, false,
     true, false, true, false, true, false, true, false, true, false]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (16, 0), (17, 0), (18, 2), (19, 1), (36, 0), (15, 0), (13, 1), (10, 0),
     (11, 3), (12, 0), (14, 2), (21, 0), (23, 1), (26, 0), (9, 1), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (49, 0), (50, 0), (51, 1), (46, 0), (48, 2), (45, 0), (47, 1), (42, 0),
     (44, 2), (41, 0), (43, 1), (39, 0), (40, 2), (22, 0), (37, 1), (38, 2), (20, 2), (25, 0),
     (27, 1), (30, 0), (32, 0), (35, 0), (24, 2), (29, 0), (31, 1), (33, 1), (34, 0), (28, 0)]

/-- The table of the code of `(-4) [1 / 2, 1 / 3, 3 / 5]`. -/
def seventySeven : Table 7 where
  colour :=
    [0, 6, 5, 6, 1, 0, 6, 0, 1, 5, 2, 5, 4, 1, 5, 1, 0, 4, 1, 4, 1, 2, 3, 2, 0, 1, 2, 1, 1, 3,
     5, 3, 4, 0, 3, 0, 5, 0, 2, 0, 0, 2, 4, 2, 2, 4, 6, 4, 4, 6, 1, 6]
  region :=
    [0, 6, 6, 0, 0, 0, 6, 1, 6, 6, 3, 2, 6, 2, 3, 5, 6, 5, 3, 1, 3, 6, 4, 5, 3, 5, 4, 4, 4, 6,
     6, 4, 3, 4, 6, 1, 6, 1, 1, 6, 6, 3, 1, 1, 6, 5, 1, 3, 6, 0, 1, 5]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, true, false, true, false, true, false,
     true, false, true, false, true, false, true, false, true, false]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (13, 0), (15, 1), (16, 0), (18, 0), (19, 3), (32, 0), (17, 1), (12, 0),
     (14, 2), (11, 0), (9, 1), (10, 2), (21, 0), (23, 1), (26, 0), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (49, 0), (50, 0), (51, 1), (46, 0), (48, 2), (45, 0), (47, 1), (42, 0),
     (44, 2), (41, 0), (43, 1), (38, 0), (40, 2), (37, 0), (39, 1), (35, 0), (36, 2), (30, 0),
     (33, 1), (34, 2), (24, 0), (25, 3), (27, 1), (28, 0), (29, 3), (31, 0), (20, 0), (22, 0)]

/-- The table of the code of `1 [1 / 2, 2 / 3, 2 / 5]`. -/
def seventySevenMirror : Table 7 where
  colour :=
    [0, 6, 5, 6, 1, 0, 6, 0, 1, 5, 2, 5, 5, 2, 6, 2, 0, 1, 2, 1, 5, 6, 0, 6, 6, 0, 1, 0, 3, 5,
     0, 5, 1, 3, 5, 3, 3, 1, 6, 1]
  region :=
    [0, 6, 6, 0, 0, 0, 6, 1, 6, 6, 3, 2, 3, 6, 0, 2, 6, 2, 0, 1, 0, 6, 1, 5, 1, 6, 2, 5, 0, 5,
     2, 3, 0, 3, 2, 1, 2, 6, 0, 1]
  odd :=
    [false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true, false, true,
     false, true, false, true, false, true, false, true, false, true, false, true]
  root := 0
  seed := 8
  steps :=
    [(5, 0), (7, 1), (16, 0), (17, 0), (18, 2), (19, 1), (32, 0), (15, 0), (13, 1), (10, 0),
     (11, 3), (12, 0), (14, 2), (21, 0), (23, 1), (24, 0), (9, 1), (2, 0), (3, 3), (6, 0),
     (1, 1), (4, 2), (38, 0), (39, 0), (37, 1), (26, 0), (27, 3), (30, 0), (36, 2), (25, 1),
     (35, 0), (22, 0), (33, 1), (34, 2), (20, 2), (28, 0), (29, 0), (31, 0)]


/-- `seven` is a certificate for the code of `(-1) [1 / 2, 1 / 3, 2 / 5]`. -/
theorem certificate_seven :
    Certificate (montesinosOfRat (-1) [1 / 2, 1 / 3, 2 / 5]).toUnoriented seven where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `sevenMirror` is a certificate for the code of `(-2) [1 / 2, 2 / 3, 3 / 5]`. -/
theorem certificate_sevenMirror :
    Certificate (montesinosOfRat (-2) [1 / 2, 2 / 3, 3 / 5]).toUnoriented sevenMirror where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `eleven` is a certificate for the code of `(-2) [1 / 2, 1 / 3, 4 / 5]`. -/
theorem certificate_eleven :
    Certificate (montesinosOfRat (-2) [1 / 2, 1 / 3, 4 / 5]).toUnoriented eleven where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `elevenMirror` is a certificate for the code of `(-1) [1 / 2, 2 / 3, 1 / 5]`. -/
theorem certificate_elevenMirror :
    Certificate (montesinosOfRat (-1) [1 / 2, 2 / 3, 1 / 5]).toUnoriented elevenMirror where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `fortyNine` is a certificate for the code of `0 [1 / 2, 1 / 3, 4 / 5]`. -/
theorem certificate_fortyNine :
    Certificate (montesinosOfRat 0 [1 / 2, 1 / 3, 4 / 5]).toUnoriented fortyNine where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `fortyNineMirror` is a certificate for the code of `(-3) [1 / 2, 2 / 3, 1 / 5]`. -/
theorem certificate_fortyNineMirror :
    Certificate (montesinosOfRat (-3) [1 / 2, 2 / 3, 1 / 5]).toUnoriented fortyNineMirror where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `seventySeven` is a certificate for the code of `(-4) [1 / 2, 1 / 3, 3 / 5]`. -/
theorem certificate_seventySeven :
    Certificate (montesinosOfRat (-4) [1 / 2, 1 / 3, 3 / 5]).toUnoriented seventySeven where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- `seventySevenMirror` is a certificate for the code of `1 [1 / 2, 2 / 3, 2 / 5]`. -/
theorem certificate_seventySevenMirror :
    Certificate (montesinosOfRat 1 [1 / 2, 2 / 3, 2 / 5]).toUnoriented seventySevenMirror where
  derives_eq := by decide +kernel
  seeds := by decide +kernel
  exists_seeds := by decide +kernel
  colour_edge := by decide +kernel
  colour_over := by decide +kernel
  colour_under := by decide +kernel
  region_turn := by decide +kernel
  region_edge := by decide +kernel

/-- The code of determinant 7 is not equivalent to that of its mirror image. -/
theorem not_reidemeisterEquiv_mirror_seven :
    ¬ (montesinosOfRat (-1) [1 / 2, 1 / 3, 2 / 5]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat (-2) [1 / 2, 2 / 3, 3 / 5]).toUnoriented :=
  not_reidemeisterEquiv (n := 7) (by decide) certificate_seven certificate_sevenMirror 1
    (by decide +kernel)

/-- The code of determinant 11 is not equivalent to that of its mirror image. -/
theorem not_reidemeisterEquiv_mirror_eleven :
    ¬ (montesinosOfRat (-2) [1 / 2, 1 / 3, 4 / 5]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat (-1) [1 / 2, 2 / 3, 1 / 5]).toUnoriented :=
  not_reidemeisterEquiv (n := 11) (by decide) certificate_eleven certificate_elevenMirror 1
    (by decide +kernel)

/-- The code of determinant 49 is not equivalent to that of its mirror image. -/
theorem not_reidemeisterEquiv_mirror_fortyNine :
    ¬ (montesinosOfRat 0 [1 / 2, 1 / 3, 4 / 5]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat (-3) [1 / 2, 2 / 3, 1 / 5]).toUnoriented :=
  not_reidemeisterEquiv (n := 49) (by decide) certificate_fortyNine certificate_fortyNineMirror 1
    (by decide +kernel)

/-- The code of determinant 77 is not equivalent to that of its mirror image. -/
theorem not_reidemeisterEquiv_mirror_seventySeven :
    ¬ (montesinosOfRat (-4) [1 / 2, 1 / 3, 3 / 5]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat 1 [1 / 2, 2 / 3, 2 / 5]).toUnoriented :=
  not_reidemeisterEquiv (n := 7) (by decide) certificate_seventySeven
    certificate_seventySevenMirror 1 (by decide +kernel)

end Montesinos.Dihedral
