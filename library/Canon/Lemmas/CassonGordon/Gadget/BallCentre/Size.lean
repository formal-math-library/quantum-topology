/-
The distance from the origin along an arm of the ball centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Arm

/-!
# The size of an arm position

Since the cutoff is flat, the square of the size is strictly increasing in the square of the second
coordinate; beyond the root of the cutoff level it is that square.

## Main results

* `CassonGordon.ballArmSize_eq`, `CassonGordon.lt_ballArmSize_iff`.
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace CassonGordon

/-- The level from which an arm is conical. -/
def ballLevel : ℝ := √cutoffLevel

theorem one_le_ballLevel : 1 ≤ ballLevel := Real.one_le_sqrt.2 isBallCutoff_ballCutoff.one_le

theorem ballLevel_pos : 0 < ballLevel := zero_lt_one.trans_le one_le_ballLevel

/-- Beyond the level the size is the length of the second coordinate. -/
theorem ballArmSize_eq {q : ℝ × ℂ} (h : ballLevel ≤ ‖q.2‖) : ballArmSize q = ‖q.2‖ := by
  have h2 : cutoffLevel ≤ ‖q.2‖ ^ 2 := (Real.sqrt_le_iff.1 h).2
  rw [ballArmSize, isBallCutoff_ballCutoff.eq_zero _ h2, mul_zero, add_zero,
    Real.sqrt_sq (norm_nonneg _)]

/-- Beyond the level the size exceeds a bound exactly when the second coordinate does. -/
theorem lt_ballArmSize_iff {q : ℝ × ℂ} (hl : 0 < q.1) {R : ℝ} (hR : ballLevel ≤ R) :
    R < ballArmSize q ↔ R < ‖q.2‖ := by
  rcases le_or_gt ballLevel ‖q.2‖ with h | h
  · rw [ballArmSize_eq h]
  · have h2 : ‖q.2‖ ^ 2 < cutoffLevel := (Real.lt_sqrt (norm_nonneg _)).1 h
    have hlt := strictMono_add_mul_ballCutoff (div_one_add_mem hl.le) h2
    simp only [isBallCutoff_ballCutoff.eq_zero _ le_rfl, mul_zero, add_zero] at hlt
    have hS : ballArmSize q ≤ ballLevel := Real.sqrt_le_sqrt hlt.le
    exact iff_of_false (not_lt.2 (hS.trans hR)) (not_lt.2 (h.le.trans hR))

end CassonGordon

end
