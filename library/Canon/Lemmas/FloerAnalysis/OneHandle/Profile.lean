/-
The height of the lenses in the torus summand of a one-handle.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The height of the lenses

A smooth function of period `2π` that has the zeros and the signs of the sine, takes the values
`± 1` at the extrema of the sine and is linear of slope `± 1` near each zero, so that its graph
meets the axis in straight segments: `profile ∘ sin`, where `profile` is an odd function that is
the inverse sine near zero and the identity near `± 1`.

## Main definitions

* `FloerAnalysis.OneHandle.profile`, `FloerAnalysis.OneHandle.lensHeight`: the two functions.

## Main results

* `FloerAnalysis.OneHandle.lensHeight_eq_zero_iff`: the zeros.
* `FloerAnalysis.OneHandle.lensHeight_int_mul_pi_add`: the straight segments.
-/

open Set
open scoped Real ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

/-- The cut-off that is one on `[-1/4, 1/4]` and zero off `(-1/2, 1/2)`. -/
def profileBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- An odd function that is the inverse sine near zero and the identity near `± 1`. -/
def profile (s : ℝ) : ℝ := profileBump s * Real.arcsin s + (1 - profileBump s) * s

/-- The height of the lenses over an angle. -/
def lensHeight (x : ℝ) : ℝ := profile (Real.sin x)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  refine ContDiff.add ?_ ((contDiff_const.sub profileBump.contDiff).mul contDiff_id)
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : |s| < 1
  · obtain ⟨h1, h2⟩ := abs_lt.1 hs
    exact profileBump.contDiffAt.mul (Real.contDiffAt_arcsin h1.ne' h2.ne)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hopen : IsOpen {t : ℝ | 1 / 2 < |t|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) / 2 < |s| by linarith [not_lt.1 hs])] with t ht
    rw [profileBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt ht), zero_mul]

/-- The profile is odd. -/
theorem profile_neg (s : ℝ) : profile (-s) = -profile s := by
  simp only [profile, profileBump.neg, Real.arcsin_neg]
  ring

/-- The profile at one. -/
theorem profile_one : profile 1 = 1 := by
  rw [profile, profileBump.zero_of_le_dist (by rw [Real.dist_eq]; norm_num [profileBump])]
  ring

/-- The profile at zero. -/
@[simp]
theorem profile_zero : profile 0 = 0 := by simp [profile]

/-- The profile near zero. -/
theorem profile_eq_arcsin {s : ℝ} (hs : |s| ≤ 1 / 4) : profile s = Real.arcsin s := by
  rw [profile, profileBump.one_of_mem_closedBall
    (by simpa [mem_closedBall_iff_norm, profileBump] using hs)]
  ring

/-- The profile is positive at positive numbers. -/
theorem profile_pos {s : ℝ} (hs : 0 < s) : 0 < profile s := by
  rcases (profileBump.le_one (x := s)).eq_or_lt with h | h
  · rw [profile, h]
    linarith [Real.arcsin_pos.2 hs]
  · have h0 := mul_nonneg (profileBump.nonneg' s) (Real.arcsin_nonneg.2 hs.le)
    have h1 : 0 < (1 - profileBump s) * s := mul_pos (by linarith) hs
    rw [profile]
    linarith

/-- The profile stays below one on `[0, 1]`. -/
theorem profile_le_one {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : profile s ≤ 1 := by
  by_cases h : 1 / 2 ≤ s
  · rw [profile, profileBump.zero_of_le_dist
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]; exact h)]
    linarith
  · have h1 : Real.arcsin s ≤ 1 := by
      refine (Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.two_le_pi],
        by linarith [Real.pi_gt_three]⟩).2 ?_
      have := Real.sin_gt_sub_cube (x := 1) one_pos
      linarith [not_le.1 h]
    have h2 := mul_le_mul_of_nonneg_left h1 (profileBump.nonneg' s)
    have h3 := mul_le_mul_of_nonneg_left hs' (sub_nonneg.2 (profileBump.le_one (x := s)))
    rw [profile]
    linarith

/-- The height is odd. -/
theorem lensHeight_neg (x : ℝ) : lensHeight (-x) = -lensHeight x := by
  rw [lensHeight, Real.sin_neg, profile_neg]
  rfl

/-- The height is smooth. -/
theorem contDiff_lensHeight : ContDiff ℝ ∞ lensHeight :=
  contDiff_profile.comp Real.contDiff_sin

/-- The height at a maximum of the sine. -/
theorem lensHeight_of_sin_eq_one {x : ℝ} (h : Real.sin x = 1) : lensHeight x = 1 := by
  rw [lensHeight, h, profile_one]

/-- The height is at most one in absolute value. -/
theorem abs_lensHeight_le_one (x : ℝ) : |lensHeight x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (Real.abs_sin_le_one x)
  rcases lt_trichotomy 0 (Real.sin x) with h | h | h
  · rw [lensHeight, abs_of_pos (profile_pos h)]
    exact profile_le_one h.le h2
  · simp [lensHeight, profile, ← h]
  · have := profile_pos (neg_pos.2 h)
    rw [lensHeight, ← neg_neg (Real.sin x), profile_neg, abs_neg, abs_of_pos this]
    exact profile_le_one (by linarith) (by linarith)

/-- The height vanishes with the sine. -/
theorem lensHeight_eq_zero_iff {x : ℝ} : lensHeight x = 0 ↔ Real.sin x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [lensHeight, profile, h]⟩
  rcases lt_trichotomy 0 (Real.sin x) with h0 | h0 | h0
  · exact absurd h (profile_pos h0).ne'
  · exact h0.symm
  · have := profile_pos (neg_pos.2 h0)
    rw [profile_neg] at this
    simp [lensHeight] at h
    linarith

/-- **Near a zero the height is linear**, of slope one at the even multiples of `π` and minus one
at the odd ones. -/
theorem lensHeight_int_mul_pi_add (j : ℤ) {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    lensHeight (j * π + δ) = (-1) ^ j * δ := by
  have hs : |Real.sin δ| ≤ 1 / 4 := Real.abs_sin_le_abs.trans hδ
  have hd := abs_le.1 hδ
  have harc : profile (Real.sin δ) = δ := by
    rw [profile_eq_arcsin hs, Real.arcsin_sin (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi])]
  rw [lensHeight, add_comm, Real.sin_add_int_mul_pi]
  rcases Int.even_or_odd j with he | ho
  · rw [he.neg_one_zpow, one_mul, one_mul, harc]
  · rw [ho.neg_one_zpow, neg_one_mul, neg_one_mul, profile_neg, harc]

end FloerAnalysis.OneHandle
