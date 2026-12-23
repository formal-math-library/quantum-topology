/-
Piccirillo's knot that shares its 0-trace with the Conway knot.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlanarTable

/-!
# Piccirillo's knot

Piccirillo's knot `K'` has the same 0-trace as the Conway knot.  The source draws it; here it is
given by a diagram with 55 crossings that the construction of the source yields: an unknotting
crossing of the Conway knot becomes a dotted circle and a second handle, slides free the first
handle from the dotted circle, and the two are cancelled.  The table of the arcs lists, for the
four darts of the crossing `c` counterclockwise, the darts at the other ends of their arcs; at
every crossing the strand through the darts `1` and `3` is the upper one.

## Main definitions

* `Knot.piccirilloKnotDiagram`: the diagram.
* `Knot.IsPiccirilloKnot K`: the knot `K` of the 3-sphere is Piccirillo's knot `K'`.
-/

open scoped Manifold

namespace Knot

/-- The table of the arcs of `Knot.piccirilloKnotDiagram`. -/
def piccirilloKnotArcs : Fin 55 → Fin 4 → Fin 55 × ZMod 4 :=
  ![![(54, 2), (16, 0), (25, 1), (15, 2)], ![(28, 1), (17, 3), (35, 3), (35, 2)],
    ![(4, 3), (12, 3), (48, 3), (48, 2)], ![(48, 1), (47, 1), (13, 1), (13, 0)],
    ![(13, 3), (35, 1), (5, 0), (2, 0)], ![(4, 2), (34, 1), (18, 1), (18, 0)],
    ![(18, 3), (33, 1), (7, 0), (42, 2)], ![(6, 2), (32, 1), (8, 0), (42, 3)],
    ![(7, 2), (32, 0), (31, 3), (31, 2)], ![(41, 1), (40, 1), (10, 0), (52, 3)],
    ![(9, 2), (22, 3), (11, 0), (51, 3)], ![(10, 2), (22, 2), (49, 3), (50, 3)],
    ![(30, 1), (29, 1), (47, 3), (2, 1)], ![(3, 3), (3, 2), (14, 0), (4, 0)],
    ![(13, 2), (46, 1), (15, 0), (28, 2)], ![(14, 2), (45, 1), (0, 3), (25, 0)],
    ![(0, 1), (44, 1), (27, 3), (25, 2)], ![(27, 1), (43, 1), (34, 3), (1, 1)],
    ![(5, 3), (5, 2), (19, 0), (6, 0)], ![(18, 2), (34, 0), (20, 0), (33, 2)],
    ![(19, 2), (43, 0), (21, 0), (33, 3)], ![(20, 2), (53, 0), (39, 3), (32, 3)],
    ![(39, 1), (39, 0), (11, 1), (10, 1)], ![(38, 1), (37, 1), (24, 0), (30, 3)],
    ![(23, 2), (36, 1), (45, 3), (29, 3)], ![(15, 3), (0, 2), (16, 3), (28, 3)],
    ![(44, 3), (43, 2), (27, 0), (44, 0)], ![(26, 2), (17, 0), (28, 0), (16, 2)],
    ![(27, 2), (1, 0), (14, 3), (25, 3)], ![(46, 3), (12, 1), (30, 0), (24, 3)],
    ![(29, 2), (12, 0), (52, 1), (23, 3)], ![(40, 3), (41, 3), (8, 3), (8, 2)],
    ![(8, 1), (7, 1), (33, 0), (21, 3)], ![(32, 2), (6, 1), (19, 3), (20, 3)],
    ![(19, 1), (5, 1), (35, 0), (17, 2)], ![(34, 2), (4, 1), (1, 3), (1, 2)],
    ![(53, 3), (24, 1), (37, 0), (49, 0)], ![(36, 2), (23, 1), (38, 0), (49, 1)],
    ![(37, 2), (23, 0), (51, 1), (50, 1)], ![(22, 1), (22, 0), (40, 0), (21, 2)],
    ![(39, 2), (9, 1), (41, 0), (31, 0)], ![(40, 2), (9, 0), (42, 0), (31, 1)],
    ![(41, 2), (52, 2), (6, 3), (7, 3)], ![(20, 1), (17, 1), (26, 1), (53, 1)],
    ![(26, 3), (16, 1), (54, 1), (26, 0)], ![(54, 3), (15, 1), (46, 0), (24, 2)],
    ![(45, 2), (14, 1), (47, 0), (29, 0)], ![(46, 2), (3, 1), (48, 0), (12, 2)],
    ![(47, 2), (3, 0), (2, 3), (2, 2)], ![(36, 3), (37, 3), (50, 0), (11, 2)],
    ![(49, 2), (38, 3), (51, 0), (11, 3)], ![(50, 2), (38, 2), (52, 0), (10, 3)],
    ![(51, 2), (30, 2), (42, 1), (9, 3)], ![(21, 1), (43, 3), (54, 0), (36, 0)],
    ![(53, 2), (44, 2), (0, 0), (45, 0)]]

/-- A map of the crossings along arcs towards the crossing `36`, which shows that the table
is connected. -/
def piccirilloKnotStep : Fin 55 → Fin 55 :=
  ![54, 17, 12, 47, 2, 34, 33, 32, 32, 10, 11, 49, 29, 14, 46, 45, 0, 43, 19, 20, 21, 53, 11, 24,
  36, 15, 43, 17, 14, 24, 23, 8, 21, 20, 17, 1, 36, 36, 37, 21, 39, 9, 52, 53, 54, 24, 29, 12, 2,
  36, 49, 38, 30, 36, 53]

/-- The table of the arcs read on the numbers `4 c + i` of the darts, followed by a quarter
turn. -/
def piccirilloKnotFaceStep (j : ℕ) : ℕ :=
  Diagram.look (Diagram.tab (fun k =>
    [219, 65, 102, 63, 114, 68, 140, 143, 16, 48, 192, 195, 194, 190, 54, 53, 52, 142, 21, 9, 19,
    138, 74, 73, 72, 134, 29, 171, 27, 130, 33, 168, 31, 129, 124, 127, 166, 162, 41, 208, 39, 88,
    45, 204, 43, 91, 196, 200, 122, 118, 188, 10, 12, 15, 57, 17, 55, 186, 61, 115, 59, 182, 0,
    101, 2, 178, 108, 103, 110, 174, 136, 6, 20, 23, 77, 25, 75, 137, 81, 135, 79, 173, 85, 132,
    83, 213, 156, 128, 158, 157, 46, 42, 154, 150, 97, 120, 95, 146, 180, 116, 60, 3, 64, 112,
    176, 175, 109, 177, 107, 69, 113, 67, 111, 5, 56, 100, 184, 50, 121, 96, 119, 49, 210, 92,
    160, 164, 32, 35, 34, 30, 133, 84, 131, 26, 76, 80, 78, 22, 141, 71, 139, 18, 4, 7, 212, 98,
    149, 197, 147, 94, 153, 198, 151, 93, 206, 202, 90, 89, 161, 87, 159, 38, 165, 125, 163, 37,
    169, 126, 167, 211, 24, 28, 82, 70, 106, 214, 104, 66, 218, 105, 216, 62, 185, 99, 183, 58,
    189, 117, 187, 14, 193, 51, 191, 13, 8, 11, 144, 148, 201, 47, 199, 152, 205, 44, 203, 155,
    209, 40, 207, 123, 170, 36, 86, 172, 217, 145, 215, 179, 1, 181].getD k 0) 220 220) 220 j

/-- The diagram of Piccirillo's knot, with 55 crossings and writhe `9`: its planar diagram
notation is
X[1,33,2,32] X[4,72,5,71] X[7,97,8,96] X[9,28,10,29] X[11,6,12,7] X[12,37,13,38] X[14,86,15,85]
X[15,107,16,106] X[16,66,17,65] X[19,63,20,62] X[20,80,21,79] X[21,44,22,45] X[26,98,27,97]
X[29,10,30,11] X[30,58,31,57] X[31,50,32,51] X[33,53,34,52] X[35,73,36,72] X[38,13,39,14]
X[39,69,40,68] X[40,88,41,87] X[41,109,42,108] X[43,81,44,80] X[47,24,48,25] X[48,100,49,99]
X[51,2,52,3] X[54,89,55,90] X[55,35,56,34] X[56,4,57,3] X[59,98,60,99] X[60,26,61,25]
X[64,18,65,17] X[66,107,67,108] X[67,86,68,87] X[69,37,70,36] X[70,6,71,5] X[75,100,76,101]
X[76,24,77,23] X[77,47,78,46] X[81,43,82,42] X[82,63,83,64] X[83,19,84,18] X[84,105,85,106]
X[88,73,89,74] X[90,53,91,54] X[92,50,93,49] X[93,58,94,59] X[94,28,95,27] X[95,9,96,8]
X[101,23,102,22] X[102,46,103,45] X[103,78,104,79] X[104,61,105,62] X[109,74,110,75]
X[110,91,1,92]. -/
def piccirilloKnotDiagram : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 55 × ZMod 4 => piccirilloKnotArcs d.1 d.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel) piccirilloKnotFaceStep
      (by decide +kernel) (by decide +kernel) piccirilloKnotStep 36 5
      (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨55, fun d => piccirilloKnotArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

/-- The knot `K` of the 3-sphere is **Piccirillo's knot `K'`**: the diagram
`Knot.piccirilloKnotDiagram`, with one of its two directions, is a diagram of `K`.  This fixes `K`
up to isotopy and direction, so also its chirality, which is that of the knot for which the source
tabulates Khovanov homology and finds `s = 2`: the Jones polynomial of the diagram is the graded
Euler characteristic of that table and `2 ≤ s`, whereas the mirror image has another polynomial
and `s ≤ -2`.  The 0-trace of `K` is diffeomorphic to that of the Conway knot, whichever mirror
image of `11n34` is meant, in the source's sense of a diffeomorphism of manifolds.

See more: beke-hayden-tour-dimension-four p.24
See more: piccirillo-conway-knot-not p.3
See more: piccirillo-conway-knot-not p.5
Convention: `K'` is the figure's knot as the construction redraws it, in the handedness that the source computes for that knot (table and s = 2, pp.6–7); direction not recorded. X(K') ≅ X(C) as manifolds (the source's ≅) for both mirror images C of 11n34; oriented, C is mirror to `IsConwayKnot`'s free choice. -/
def IsPiccirilloKnot (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ o : piccirilloKnotDiagram.Orientation, piccirilloKnotDiagram.IsDiagramOfSphere o K

end Knot
