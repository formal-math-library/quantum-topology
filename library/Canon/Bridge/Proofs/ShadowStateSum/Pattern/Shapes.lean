/-
The shapes of the blocks of a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.BlockPattern

/-!
# The shapes of the blocks of a shadow

A link of a vertex of a shadow is cut into circles through three bundles of two, thetas on two
bundles of three, thetas with a bundle of two on an outer arc and letters `H` on bundles of three,
four and three.  A cross is a theta with two neighbouring arcs crossed, the shallower on top.
Each is the first arcs of a pattern of a block, planar but for the one crossing of a cross,
completed by arcs on the other strands; `BlockPattern.turn` gives the other directions.

The slots are numbered from the left, four to a finger.  A bundle of two takes the strands `1 2`,
one of three the strands `1 2 3` (`true` below) or `0 1 2` (`false`), one of four all.  An arc
`j` runs from the first slot listed to the second:

* circle: `(2,5) (6,9) (1,10)`;
* theta: the nested arcs from the finger `0` to the finger `1`, the shallowest first;
* cross: the theta with the ends at the finger `1` of the arcs `0 1` exchanged, or of `1 2` for
  `high`;
* thetaMid: `(3,5) (6,8) (2,9) (1,10)`;
* `H`: `(3,4) (2,5) (7,8) (6,9) (1,10)`, the last arc being the bar.

## Main definitions

* `Geometry.SimplicialComplex.ShadowPicture.circlePattern`, `thetaPattern`, `thetaMidPattern`,
  `barPattern`, `crossPattern`: the patterns.

## Main results

* `Geometry.SimplicialComplex.ShadowPicture.isPlanarOn_thetaPattern` and its companions.
-/

open Canon.CraneYetter

noncomputable section

namespace Geometry.SimplicialComplex.ShadowPicture

/-- The finger and strand of a slot of the row, from the left. -/
def slotAt (n : Fin 20) : Fin 5 × Fin 4 :=
  (⟨(n : ℕ) / 4, by omega⟩, ⟨(n : ℕ) % 4, by omega⟩)

/-- The slots where the arcs of a theta start, for the strands `1 2 3` at `a`. -/
def thetaStart (a : Bool) : Fin 10 → Fin 20 :=
  cond a ![3, 2, 1, 0, 8, 9, 10, 11, 14, 15] ![2, 1, 0, 3, 8, 9, 10, 11, 14, 15]

/-- The slots where they finish, for the strands `1 2 3` at `c`. -/
def thetaFinish (c : Bool) : Fin 10 → Fin 20 :=
  cond c ![5, 6, 7, 4, 19, 18, 13, 12, 17, 16] ![4, 5, 6, 7, 19, 18, 13, 12, 17, 16]

/-- The ranks of the depths in a theta or a cross. -/
def thetaRank (a c : Bool) : Fin 10 → ℕ :=
  cond (xor a c) (cond a ![0, 1, 2, 3, 3, 2, 1, 0, 1, 0] ![1, 2, 3, 0, 3, 2, 1, 0, 1, 0])
    ![0, 1, 3, 2, 3, 2, 1, 0, 1, 0]

/-- The theta, on the strands `1 2 3` of a finger where its flag holds. -/
def thetaPattern (a c : Bool) : BlockPattern where
  endAt j e := slotAt (cond e (thetaFinish c j) (thetaStart a j))
  rank := thetaRank a c
  layer := ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0]
  bijective_endAt := by revert a c; decide
  finger_ne := by revert a c; decide
  rank_le := by revert a c; decide
  abs_layer_le := by decide
  apart := by revert a c; decide

/-- The cross: a theta with the arcs `0 1`, or `1 2` for `high`, crossed below the finger `1`. -/
def crossPattern (high a c : Bool) : BlockPattern where
  endAt j e := slotAt (cond e
    (thetaFinish c (cond high ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9] ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9] j))
    (thetaStart a j))
  rank := thetaRank a c
  layer := cond high ![0, 1, -1, -2, 0, 0, 0, 0, 0, 0] ![1, -1, 0, -2, 0, 0, 0, 0, 0, 0]
  bijective_endAt := by revert high a c; decide
  finger_ne := by revert high a c; decide
  rank_le := by revert a c; decide
  abs_layer_le := by revert high; decide
  apart := by revert high a c; decide

/-- The circle through three bundles of two. -/
def circlePattern : BlockPattern where
  endAt j e := slotAt (cond e (![5, 9, 10, 11, 4, 8, 19, 18, 17, 16] j)
    (![2, 6, 1, 0, 3, 7, 12, 13, 14, 15] j))
  rank := ![1, 1, 2, 3, 0, 0, 3, 2, 1, 0]
  layer := fun _ => 0
  bijective_endAt := by decide
  finger_ne := by decide
  rank_le := by decide
  abs_layer_le := by decide
  apart := by decide

/-- The theta with a bundle of two on an outer arc, between the two bundles of three. -/
def thetaMidPattern : BlockPattern where
  endAt j e := slotAt (cond e (![5, 8, 9, 10, 4, 11, 19, 18, 17, 16] j)
    (![3, 6, 2, 1, 0, 7, 12, 13, 14, 15] j))
  rank := ![0, 0, 2, 3, 1, 1, 3, 2, 1, 0]
  layer := ![0, 0, 0, 0, -1, -1, 0, 0, 0, 0]
  bijective_endAt := by decide
  finger_ne := by decide
  rank_le := by decide
  abs_layer_le := by decide
  apart := by decide

/-- The letter `H`, the four strands on the finger between the two bundles of three. -/
def barPattern : BlockPattern where
  endAt j e := slotAt (cond e (![4, 5, 8, 9, 10, 11, 19, 18, 17, 16] j)
    (![3, 2, 7, 6, 1, 0, 12, 13, 14, 15] j))
  rank := ![0, 1, 0, 1, 2, 3, 3, 2, 1, 0]
  layer := fun _ => 0
  bijective_endAt := by decide
  finger_ne := by decide
  rank_le := by decide
  abs_layer_le := by decide
  apart := by decide

theorem isPlanarOn_circlePattern : circlePattern.IsPlanarOn {j | j < 3} := by
  simp only [BlockPattern.IsPlanarOn, Set.mem_ofPred_eq]; decide

theorem isPlanarOn_thetaPattern (a c : Bool) : (thetaPattern a c).IsPlanarOn {j | j < 3} := by
  simp only [BlockPattern.IsPlanarOn, Set.mem_ofPred_eq]; revert a c; decide

theorem isPlanarOn_thetaMidPattern : thetaMidPattern.IsPlanarOn {j | j < 4} := by
  simp only [BlockPattern.IsPlanarOn, Set.mem_ofPred_eq]; decide

theorem isPlanarOn_barPattern : barPattern.IsPlanarOn {j | j < 5} := by
  simp only [BlockPattern.IsPlanarOn, Set.mem_ofPred_eq]; decide

end Geometry.SimplicialComplex.ShadowPicture

end
