/-
A smooth increasing function that is constant below `k` and the identity above `l`.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cutoff of the identity
-/

open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The function `c + (r - c) σ((r - c)/d)` with `c = (k + l)/2` and `d = (l - k)/2`, for the smooth
step `σ` from `0` to `1`. -/
def cutoffIdentity (k l r : ℝ) : ℝ :=
  (k + l) / 2 + (r - (k + l) / 2) * Real.smoothTransition ((r - (k + l) / 2) / ((l - k) / 2))

theorem contDiff_cutoffIdentity (k l : ℝ) : ContDiff ℝ ∞ (cutoffIdentity k l) := by
  unfold cutoffIdentity
  fun_prop

theorem cutoffIdentity_of_ge {k l r : ℝ} (h : k < l) (hr : l ≤ r) : cutoffIdentity k l r = r := by
  have hd : 0 < (l - k) / 2 := by linarith
  rw [cutoffIdentity, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ hd]; linarith

theorem cutoffIdentity_of_le_middle {k l r : ℝ} (h : k < l) (hr : r ≤ (k + l) / 2) :
    cutoffIdentity k l r = (k + l) / 2 := by
  have hd : 0 < (l - k) / 2 := by linarith
  rw [cutoffIdentity, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero, add_zero]

theorem monotone_cutoffIdentity {k l : ℝ} (h : k < l) : Monotone (cutoffIdentity k l) := by
  have hd : 0 < (l - k) / 2 := by linarith
  intro r s hrs
  rcases le_total r ((k + l) / 2) with hr | hr
  · rw [cutoffIdentity_of_le_middle h hr, cutoffIdentity, le_add_iff_nonneg_right]
    rcases le_total s ((k + l) / 2) with hs | hs
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · have hm : Real.smoothTransition ((r - (k + l) / 2) / ((l - k) / 2)) ≤
        Real.smoothTransition ((s - (k + l) / 2) / ((l - k) / 2)) :=
      Real.smoothTransition.monotone (by gcongr)
    have := mul_le_mul (by linarith : r - (k + l) / 2 ≤ s - (k + l) / 2) hm
      (Real.smoothTransition.nonneg _) (by linarith)
    rw [cutoffIdentity, cutoffIdentity]
    linarith

end ComplementaryLemmas
