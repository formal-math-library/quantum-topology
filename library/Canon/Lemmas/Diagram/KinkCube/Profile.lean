/-
A smooth positive substitute for the absolute value, and the sign function that goes with it.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rounded absolute value and rounded sign

The cube of resolutions of the kink needs a positive smooth function that is the absolute value
away from a neighbourhood of `0`, to round off the corners of the two smoothings and to give the
heights of the two branches of the crossing.

## Main definitions

* `Diagram.KinkCube.blend a`: `a + 1/9` for `a ≤ 1/9` and `a` for `2/9 ≤ a`.
* `Diagram.KinkCube.roundAbs s`: the square root of `blend (s ^ 2)`, which is `|s|` for
  `2/9 ≤ s ^ 2` and `1/3` at `0`.
* `Diagram.KinkCube.roundSign z`: the quotient of `z` by `roundAbs z`, which is the sign of `z` for
  `2/9 ≤ z ^ 2`.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace KinkCube

/-- The smooth function that is `a + 1/9` up to `1/9` and `a` from `2/9` on. -/
def blend (a : ℝ) : ℝ := a + (1 - Real.smoothTransition (9 * a - 1)) / 9

/-- From `2/9` on `blend` is the identity. -/
theorem blend_of_le {a : ℝ} (h : 2 / 9 ≤ a) : blend a = a := by
  rw [blend, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

/-- Up to `1/9` the function `blend` adds `1/9`. -/
theorem blend_of_ge {a : ℝ} (h : a ≤ 1 / 9) : blend a = a + 1 / 9 := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The function `blend` lies above the identity. -/
theorem le_blend (a : ℝ) : a ≤ blend a := by
  have := Real.smoothTransition.le_one (9 * a - 1)
  rw [blend]
  linarith

/-- On the nonnegative numbers `blend` is positive. -/
theorem blend_pos {a : ℝ} (h : 0 ≤ a) : 0 < blend a := by
  rcases h.eq_or_lt with rfl | h'
  · rw [blend_of_ge (by norm_num)]
    norm_num
  · exact h'.trans_le (le_blend a)

/-- The values of `blend` below `1/3` stay below `1/3`. -/
theorem blend_lt_third {a : ℝ} (h : a < 1 / 3) : blend a < 1 / 3 := by
  rcases le_or_gt (2 / 9) a with h' | h'
  · rwa [blend_of_le h']
  · have := Real.smoothTransition.nonneg (9 * a - 1)
    rw [blend]
    linarith

/-- The function `blend` is smooth. -/
theorem contDiff_blend : ContDiff ℝ ∞ blend := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.add ((contDiff_const.sub (h.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const 9)

/-- The rounded absolute value. -/
def roundAbs (s : ℝ) : ℝ := √(blend (s ^ 2))

/-- The square of the rounded absolute value. -/
theorem roundAbs_sq (s : ℝ) : roundAbs s ^ 2 = blend (s ^ 2) :=
  Real.sq_sqrt (blend_pos (sq_nonneg s)).le

/-- The rounded absolute value is positive. -/
theorem roundAbs_pos (s : ℝ) : 0 < roundAbs s := Real.sqrt_pos.2 (blend_pos (sq_nonneg s))

/-- The rounded absolute value is even. -/
@[simp] theorem roundAbs_neg (s : ℝ) : roundAbs (-s) = roundAbs s := by rw [roundAbs, roundAbs, neg_sq]

/-- The rounded absolute value at `0` is `1/3`. -/
theorem roundAbs_zero : roundAbs 0 = 1 / 3 := by
  rw [roundAbs, blend_of_ge (by norm_num), show ((0 : ℝ) ^ 2 + 1 / 9) = (1 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- For `2/9 ≤ s ^ 2` the rounded absolute value is the absolute value. -/
theorem roundAbs_of_le {s : ℝ} (h : 2 / 9 ≤ s ^ 2) : roundAbs s = |s| := by
  rw [roundAbs, blend_of_le h, Real.sqrt_sq_eq_abs]

/-- The rounded absolute value lies above the absolute value. -/
theorem abs_le_roundAbs (s : ℝ) : |s| ≤ roundAbs s := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_blend _)

/-- The rounded absolute value is at least `1/3` where the absolute value is at most `1/3`. -/
theorem third_le_roundAbs {s : ℝ} (h : |s| ≤ 1 / 3) : 1 / 3 ≤ roundAbs s := by
  have h2 : s ^ 2 ≤ 1 / 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  have h3 := roundAbs_sq s
  rw [blend_of_ge h2] at h3
  nlinarith [roundAbs_pos s, sq_nonneg s]

/-- The rounded absolute value is smooth. -/
theorem contDiff_roundAbs : ContDiff ℝ ∞ roundAbs :=
  (contDiff_blend.comp (contDiff_id.pow 2)).sqrt fun s => (blend_pos (sq_nonneg s)).ne'

/-- The rounded sign. -/
def roundSign (z : ℝ) : ℝ := z / roundAbs z

/-- The rounded sign is odd. -/
@[simp] theorem roundSign_neg (z : ℝ) : roundSign (-z) = -roundSign z := by
  rw [roundSign, roundSign, roundAbs_neg, neg_div]

/-- The rounded sign vanishes at `0`. -/
@[simp] theorem roundSign_zero : roundSign 0 = 0 := zero_div _

/-- For `2/9 ≤ z ^ 2` and `0 < z` the rounded sign is `1`. -/
theorem roundSign_of_pos {z : ℝ} (h : 2 / 9 ≤ z ^ 2) (hz : 0 < z) : roundSign z = 1 := by
  rw [roundSign, roundAbs_of_le h, abs_of_pos hz, div_self hz.ne']

/-- For `2/9 ≤ z ^ 2` and `z < 0` the rounded sign is `-1`. -/
theorem roundSign_of_neg {z : ℝ} (h : 2 / 9 ≤ z ^ 2) (hz : z < 0) : roundSign z = -1 := by
  rw [roundSign, roundAbs_of_le h, abs_of_neg hz, div_neg, div_self hz.ne]

/-- For `2/9 ≤ z ^ 2` the square of the rounded sign is `1`. -/
theorem roundSign_sq {z : ℝ} (h : 2 / 9 ≤ z ^ 2) : roundSign z ^ 2 = 1 := by
  rw [roundSign, div_pow, roundAbs_of_le h, sq_abs, div_self (by nlinarith)]

/-- The square of the rounded sign. -/
theorem roundSign_sq_eq (z : ℝ) : roundSign z ^ 2 = z ^ 2 / blend (z ^ 2) := by
  rw [roundSign, div_pow, roundAbs_sq]

/-- The product of a number and its rounded sign is positive unless the number is `0`. -/
theorem mul_roundSign_pos {z : ℝ} (h : z ≠ 0) : 0 < z * roundSign z := by
  rw [roundSign, ← mul_div_assoc]
  exact div_pos (mul_self_pos.2 h) (roundAbs_pos z)

/-- The rounded sign vanishes only at `0`. -/
theorem roundSign_eq_zero {z : ℝ} (h : roundSign z = 0) : z = 0 := by
  by_contra hz
  have := mul_roundSign_pos hz
  rw [h, mul_zero] at this
  exact lt_irrefl 0 this

/-- Two numbers with the same square and the same rounded sign are equal. -/
theorem eq_of_roundSign_eq {z w : ℝ} (h2 : z ^ 2 = w ^ 2) (h : roundSign z = roundSign w) :
    z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with hz | hz
  · exact hz
  · subst hz
    rw [roundSign_neg] at h
    have : w = 0 := roundSign_eq_zero (by linarith)
    simp [this]

/-- The rounded sign is smooth. -/
theorem contDiff_roundSign : ContDiff ℝ ∞ roundSign :=
  contDiff_id.div contDiff_roundAbs fun z => (roundAbs_pos z).ne'

/-- The rounded sign has the derivative `3` at `0`. -/
theorem hasDerivAt_roundSign_zero : HasDerivAt roundSign 3 0 := by
  have hg : HasDerivAt roundAbs (deriv roundAbs 0) 0 :=
    (contDiff_roundAbs.differentiable (by simp) 0).hasDerivAt
  refine ((hasDerivAt_id (0 : ℝ)).div hg (roundAbs_pos 0).ne').congr_deriv ?_
  simp [roundAbs_zero]
  norm_num

end KinkCube

end Diagram
