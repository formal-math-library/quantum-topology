/-
The squeeze of the coordinates of a slot to three unit-spaced positions.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotCoords
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.BoxModel

/-!
# The squeeze of a slot

In the coordinates of a slot the lines stand over `1`, `4`, `3`.  An increasing change of the
position carries `1`, `3`, `4` to `1`, `2`, `3`, and an increasing change of the other coordinate
keeps `[-2, 2]` and brings everything below `5/2`.  The loop of the straightened finger, bent and
squeezed in this way, is the motion of three strands in a slot.

## Main definitions

* `GraphLink.rankMap`, `GraphLink.squeezePoint`: the squeeze.
* `GraphLink.bentPoint`: the shears on a point of the plane.
* `GraphLink.lineOfRank`: the line over each of the positions in their order.
* `GraphLink.slotMotion`: the bent and squeezed loop, by the order of the positions.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Manifold3.GraphLink

open Canon.ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)
open Clasper.ModelBridge (step step_nonneg step_eq_zero step_eq_one contDiff_step monotone_step
  exists_hasDerivAt_step)

/-- The change of the position, carrying `1`, `3`, `4` to `1`, `2`, `3`. -/
def rankMap (X : ℝ) : ℝ := (X + 1) / 2 + step 3 4 X / 2

/-- The position `1` keeps its place. -/
theorem rankMap_one : rankMap 1 = 1 := by
  rw [rankMap, step_eq_zero (by norm_num) (by norm_num)]; norm_num

/-- The position `3` goes to `2`. -/
theorem rankMap_three : rankMap 3 = 2 := by
  rw [rankMap, step_eq_zero (by norm_num) le_rfl]; norm_num

/-- The position `4` goes to `3`. -/
theorem rankMap_four : rankMap 4 = 3 := by
  rw [rankMap, step_eq_one (by norm_num) le_rfl]; norm_num

/-- The change of the position is smooth. -/
theorem contDiff_rankMap : ContDiff ℝ ∞ rankMap :=
  ((contDiff_id.add contDiff_const).div_const _).add (contDiff_step.div_const _)

/-- The change of the position has a positive derivative everywhere. -/
theorem exists_hasDerivAt_rankMap (X : ℝ) : ∃ d, 0 < d ∧ HasDerivAt rankMap d X := by
  obtain ⟨d, hd, h, -⟩ := exists_hasDerivAt_step (lo := 3) (hi := 4) (x := X) (by norm_num)
  exact ⟨1 / 2 + d / 2, by linarith,
    (((hasDerivAt_id X).add_const 1).div_const 2).add (h.div_const 2)⟩

/-- The change of the position increases strictly. -/
theorem strictMono_rankMap : StrictMono rankMap := fun X Y h => by
  have := monotone_step (show (3 : ℝ) < 4 by norm_num) h.le
  simp only [rankMap]
  linarith

/-- The squeeze of a point of the plane of a slot. -/
def squeezePoint (v : ℝ × ℝ) : ℝ × ℝ := (rankMap v.1, clamp 2 (5 / 2) v.2)

/-- The squeeze brings the second coordinate below `5/2`. -/
theorem squeezePoint_snd_lt (v : ℝ × ℝ) : (squeezePoint v).2 < 5 / 2 :=
  (abs_lt.1 (clamp_props zero_le_two (by norm_num) v.2).2).2

/-- The squeeze is smooth. -/
theorem contDiff_squeezePoint : ContDiff ℝ ∞ squeezePoint :=
  (contDiff_rankMap.comp contDiff_fst).prodMk (contDiff_clamp.comp contDiff_snd)

/-- The shears of a slot, scaled by `u`, on a point of the plane. -/
def bentPoint (u : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (slotBend u (Canon.YGraphModel.boxPoint v 0) 0, slotBend u (Canon.YGraphModel.boxPoint v 0) 1)

/-- The shears on the plane of a slot do not depend on the time. -/
theorem bentPoint_eq (u : ℝ) (v : ℝ × ℝ) (s : ℝ) :
    bentPoint u v =
      (slotBend u (Canon.YGraphModel.boxPoint v s) 0,
        slotBend u (Canon.YGraphModel.boxPoint v s) 1) := by
  simp [bentPoint, slotBend, Canon.YGraphModel.boxPoint]

/-- The line over the position of each rank; also the rank of the position of each line, as the
last two lines change places. -/
def lineOfRank : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The line of a rank and the rank of a line are given by the same exchange. -/
theorem lineOfRank_involutive : Involutive lineOfRank := by
  intro j; fin_cases j <;> rfl

/-- The position over which a line stands has its rank. -/
theorem rankMap_slotPos (j : Fin 3) : rankMap (slotPos j) = (lineOfRank j : ℕ) + 1 := by
  fin_cases j <;>
    norm_num [slotPos, lineOfRank, rankMap_one, rankMap_three, rankMap_four, Matrix.cons_val_two]

/-- The motion of three strands in a slot: the bent and squeezed loop of the straightened finger,
by the order of the positions. -/
def slotMotion (q : Fin 3) (τ : ℝ) : ℝ × ℝ :=
  squeezePoint (bentPoint 1
    (Canon.YGraphModel.middlePoint Canon.YGraphModel.fingerLoop (lineOfRank q) τ))

end Manifold3.GraphLink
