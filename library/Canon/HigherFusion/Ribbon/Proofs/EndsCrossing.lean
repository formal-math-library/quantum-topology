import Canon.Lemmas.HigherFusion.Ribbon.LineEnds
import Canon.Lemmas.Tangle.Ribbon.CablePassFramed
import Canon.Lemmas.Tangle.Ribbon.FTTwist
import Canon.Lemmas.Tangle.GraphBraid.Spin

/-!
# A block of points coming forward

A block that moves to the side passes in front, at smaller second coordinate, of what rests
there if it comes forward strictly between the quarters of the height.

## Main definitions

* `HigherFusion.Ribbon.FrontPath.rigidPath`: the path of such a block.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon.FrontPath

/-- How far the rigid block has come forward. -/
def depth (h : ℝ) : ℝ :=
  expNegInvGlue ((h - 1 / 4) * (3 / 4 - h)) / 2

/-- It comes forward exactly between the quarters, and by less than one. -/
theorem depth_spec (h : ℝ) : (h ∉ Ioo (1 / 4 : ℝ) (3 / 4) → depth h = 0) ∧
    (h ∈ Ioo (1 / 4 : ℝ) (3 / 4) → 0 < depth h) ∧ 0 ≤ depth h ∧ depth h < 1 := by
  have hle : expNegInvGlue ((h - 1 / 4) * (3 / 4 - h)) ≤ 1 := by
    unfold expNegInvGlue
    split_ifs with h'
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h').le))
  refine ⟨fun hh => ?_, fun hh => ?_, ?_, ?_⟩
  · rw [depth, expNegInvGlue.zero_of_nonpos, zero_div]
    rcases not_and_or.1 hh with hh | hh
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [not_lt.1 hh])
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [not_lt.1 hh]) (by linarith)
  · exact div_pos (expNegInvGlue.pos_of_pos (mul_pos (by linarith [hh.1]) (by linarith [hh.2])))
      two_pos
  · exact div_nonneg (expNegInvGlue.nonneg _) zero_le_two
  · rw [depth]; linarith

/-- The path of the rigid block. -/
def rigidPath (h : ℝ) : ℝ × ℝ :=
  (2 / 3 * Real.smoothTransition (2 * h - 1 / 2), -depth h)

/-- The path is smooth. -/
theorem contDiff_rigidPath : ContDiff ℝ ∞ rigidPath := by
  have h2 : ContDiff ℝ ∞ depth := (expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))).div_const _
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).prodMk h2.neg

/-- It starts at `0` and ends at `2/3`. -/
theorem rigidPath_fst (h : ℝ) : (h ≤ 1 / 4 → (rigidPath h).1 = 0) ∧
    (3 / 4 ≤ h → (rigidPath h).1 = 2 / 3) ∧ (rigidPath h).1 ∈ Icc (0 : ℝ) (2 / 3) := by
  have h0 := Real.smoothTransition.nonneg (2 * h - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * h - 1 / 2)
  refine ⟨fun hh => ?_, fun hh => ?_, ?_⟩ <;> simp only [rigidPath]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · exact ⟨by linarith, by linarith⟩

end HigherFusion.Ribbon.FrontPath
