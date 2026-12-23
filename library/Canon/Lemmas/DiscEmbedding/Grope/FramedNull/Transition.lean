import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The smooth transition at one half, and a smoothed absolute value

## Main definitions

* `DiscEmbedding.smoothAbs`: the absolute value, smoothed within distance `1 / 2` of the origin.

## Main results

* `DiscEmbedding.smoothTransition_eq_half`, `DiscEmbedding.hasDerivAt_smoothTransition_half`.
* `DiscEmbedding.deriv_smoothAbs_ne_zero`: the smoothed absolute value turns at the origin only.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- For positive `x` the glue is `exp (-1/x)`. -/
theorem expNegInvGlue_eq_of_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) :=
  if_neg hx.not_ge

/-- The transition passes one half at one half only. -/
theorem smoothTransition_eq_half {x : ℝ} (h : Real.smoothTransition x = 1 / 2) : x = 1 / 2 := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos h0] at h; norm_num at h
  rcases le_or_gt 1 x with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le h1] at h; norm_num at h
  have hd := Real.smoothTransition.pos_denom x
  rw [Real.smoothTransition, div_eq_div_iff hd.ne' two_ne_zero] at h
  have he : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
  rw [expNegInvGlue_eq_of_pos h0, expNegInvGlue_eq_of_pos (sub_pos.2 h1), Real.exp_eq_exp,
    neg_inj, inv_inj] at he
  linarith

/-- The transition passes one half with speed two. -/
theorem hasDerivAt_smoothTransition_half : HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have hg : HasDerivAt expNegInvGlue (Real.exp (-2) * 4) (1 / 2) := by
    have h := ((hasDerivAt_inv (show (1 / 2 : ℝ) ≠ 0 by norm_num)).neg).exp
    refine (h.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact expNegInvGlue_eq_of_pos hx
  have hg' : HasDerivAt (fun x => expNegInvGlue (1 - x)) (-(Real.exp (-2) * 4)) (1 / 2) := by
    have h := HasDerivAt.comp (h₂ := expNegInvGlue) (1 / 2 : ℝ)
      (by norm_num; exact hg) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
    simpa [Function.comp_def] using h
  refine (hg.div (hg.add hg') (Real.smoothTransition.pos_denom _).ne').congr_deriv ?_
  simp only [Pi.add_apply]
  rw [show expNegInvGlue (1 - 1 / 2 : ℝ) = expNegInvGlue (1 / 2) by norm_num,
    expNegInvGlue_eq_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (-(1 / 2 : ℝ)⁻¹) = -2 by norm_num]
  have := Real.exp_pos (-2 : ℝ)
  field_simp
  ring_nf

/-- The transition takes the value one half at one half. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have hd := Real.smoothTransition.pos_denom (1 / 2)
  rw [Real.smoothTransition, div_eq_div_iff hd.ne' two_ne_zero]
  norm_num
  ring

/-- The absolute value, smoothed within distance `1 / 2` of the origin. -/
def smoothAbs (x : ℝ) : ℝ := x * (2 * Real.smoothTransition (x + 1 / 2) - 1)

/-- It is smooth. -/
theorem contDiff_smoothAbs : ContDiff ℝ ∞ smoothAbs :=
  contDiff_id.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub contDiff_const)

/-- Beyond one half it is the identity. -/
theorem smoothAbs_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : smoothAbs x = x := by
  rw [smoothAbs, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Below minus one half it is minus the identity. -/
theorem smoothAbs_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : smoothAbs x = -x := by
  rw [smoothAbs, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The factor has the sign of the argument. -/
private theorem two_mul_smoothTransition_sub_one (x : ℝ) :
    (0 ≤ x → 0 ≤ 2 * Real.smoothTransition (x + 1 / 2) - 1) ∧
      (x ≤ 0 → 2 * Real.smoothTransition (x + 1 / 2) - 1 ≤ 0) := by
  constructor <;> intro h
  · have := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ x + 1 / 2 by linarith)
    rw [smoothTransition_half] at this
    linarith
  · have := Real.smoothTransition.monotone (show x + 1 / 2 ≤ (1 / 2 : ℝ) by linarith)
    rw [smoothTransition_half] at this
    linarith

/-- It is nonnegative. -/
theorem smoothAbs_nonneg (x : ℝ) : 0 ≤ smoothAbs x := by
  obtain ⟨h1, h2⟩ := two_mul_smoothTransition_sub_one x
  rcases le_total 0 x with h | h
  · exact mul_nonneg h (h1 h)
  · exact mul_nonneg_of_nonpos_of_nonpos h (h2 h)

/-- It is at most the absolute value. -/
theorem smoothAbs_le_abs (x : ℝ) : smoothAbs x ≤ |x| := by
  refine (le_abs_self _).trans ?_
  rw [smoothAbs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
  constructor <;>
    linarith [Real.smoothTransition.le_one (x + 1 / 2), Real.smoothTransition.nonneg (x + 1 / 2)]

/-- It turns at the origin only. -/
theorem deriv_smoothAbs_ne_zero {x : ℝ} (hx : x ≠ 0) : deriv smoothAbs x ≠ 0 := by
  set d := deriv Real.smoothTransition (x + 1 / 2)
  have hd : HasDerivAt Real.smoothTransition d (x + 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hd0 : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
  have h : HasDerivAt smoothAbs (2 * Real.smoothTransition (x + 1 / 2) - 1 + x * (2 * d)) x := by
    have h1 := (hasDerivAt_id x).mul
      (((hd.comp x ((hasDerivAt_id x).add_const (1 / 2))).const_mul 2).sub_const 1)
    simpa [Function.comp_def, Pi.mul_def, smoothAbs, funext_iff] using h1.congr_of_eventuallyEq
      (f₁ := smoothAbs) (Eventually.of_forall fun y => by simp [smoothAbs])
  rw [h.deriv]
  obtain ⟨h1, h2⟩ := two_mul_smoothTransition_sub_one x
  have hne : 2 * Real.smoothTransition (x + 1 / 2) - 1 ≠ 0 := fun h0 =>
    hx (by linarith [smoothTransition_eq_half (x := x + 1 / 2) (by linarith)])
  rcases lt_or_gt_of_ne hx with h0 | h0
  · have := lt_of_le_of_ne (h2 h0.le) hne
    exact (add_neg_of_neg_of_nonpos this
      (mul_nonpos_of_nonpos_of_nonneg h0.le (by positivity))).ne
  · have := lt_of_le_of_ne (h1 h0.le) (Ne.symm hne)
    exact (add_pos_of_pos_of_nonneg this (by positivity)).ne'

end DiscEmbedding
