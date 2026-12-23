/-
The second half of the smooth transition bends down.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The second derivative of the smooth transition

Between `0` and `1` the smooth transition is the logistic function of `(1 - x)⁻¹ - x⁻¹`.  Its slope
is positive there, and from the middle on it does not increase.

## Main results

* `Real.smoothTransition.deriv_pos_of_mem_Ioo`: the slope is positive inside.
* `Real.smoothTransition.deriv_deriv_nonpos`: the second derivative is at most `0` on
  `(1 / 2, 1)`.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Real.smoothTransition

variable {x : ℝ}

theorem eq_logistic (h₀ : 0 < x) (h₁ : x < 1) :
    smoothTransition x = (1 + exp (x⁻¹ - (1 - x)⁻¹))⁻¹ := by
  have h : ¬ (1 - x ≤ 0) := by linarith
  simp only [smoothTransition, expNegInvGlue, not_le.2 h₀, h, if_false]
  rw [show x⁻¹ - (1 - x)⁻¹ = -(1 - x)⁻¹ - -x⁻¹ by ring, exp_sub]
  field_simp

theorem hasDerivAt_exponent (h₀ : x ≠ 0) (h₁ : 1 - x ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹ - (1 - x)⁻¹) (-((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2)) x := by
  refine ((hasDerivAt_inv h₀).sub (((hasDerivAt_id x).const_sub 1).fun_inv h₁)).congr_deriv ?_
  simp only [id_eq, inv_pow]
  ring

/-- The slope between `0` and `1`. -/
theorem deriv_eq (h₀ : 0 < x) (h₁ : x < 1) :
    deriv smoothTransition x = exp (x⁻¹ - (1 - x)⁻¹) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2) /
      (1 + exp (x⁻¹ - (1 - x)⁻¹)) ^ 2 := by
  have he : smoothTransition =ᶠ[𝓝 x] fun y => (1 + exp (y⁻¹ - (1 - y)⁻¹))⁻¹ :=
    eventually_of_mem (Ioo_mem_nhds h₀ h₁) fun y hy => eq_logistic hy.1 hy.2
  rw [he.deriv_eq, (((hasDerivAt_exponent h₀.ne' (by linarith)).exp.const_add 1).fun_inv
    (by positivity)).deriv]
  ring

/-- The slope is positive inside. -/
theorem deriv_pos_of_mem_Ioo (h₀ : 0 < x) (h₁ : x < 1) : 0 < deriv smoothTransition x := by
  rw [deriv_eq h₀ h₁]
  have : 0 < (1 - x)⁻¹ := inv_pos.2 (by linarith)
  positivity

/-- **From the middle on the slope does not increase.** -/
theorem deriv_deriv_nonpos (h₀ : 1 / 2 < x) (h₁ : x < 1) :
    deriv (deriv smoothTransition) x ≤ 0 := by
  set a := (1 - x)⁻¹ with ha
  set b := x⁻¹ with hb
  set E := exp (b - a) with hE
  set P := b ^ 2 + a ^ 2 with hP
  set Q := 2 * a ^ 3 - 2 * b ^ 3 with hQ
  have hx : 0 < x := by linarith
  have hy : 0 < 1 - x := by linarith
  have hd : HasDerivAt (fun y => exp (y⁻¹ - (1 - y)⁻¹) * ((y⁻¹) ^ 2 + ((1 - y)⁻¹) ^ 2) /
      (1 + exp (y⁻¹ - (1 - y)⁻¹)) ^ 2)
      (E / (1 + E) ^ 3 * (Q * (1 + E) - P ^ 2 * (1 - E))) x := by
    have hq : HasDerivAt (fun y : ℝ => (y⁻¹) ^ 2 + ((1 - y)⁻¹) ^ 2) Q x := by
      refine (((hasDerivAt_inv hx.ne').fun_pow 2).add
        ((((hasDerivAt_id x).const_sub 1).fun_inv hy.ne').fun_pow 2)).congr_deriv ?_
      simp only [hQ, ha, hb, id_eq]
      push_cast
      field_simp
      ring
    have he := (hasDerivAt_exponent hx.ne' hy.ne').exp
    refine ((he.fun_mul hq).fun_div ((he.const_add 1).fun_pow 2) (by positivity)).congr_deriv ?_
    rw [show exp (x⁻¹ - (1 - x)⁻¹) = E from rfl, show (x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2 = P from rfl]
    have hne : (1 : ℝ) + E ≠ 0 := by positivity
    field_simp
    ring
  have he : deriv smoothTransition =ᶠ[𝓝 x] fun y =>
      exp (y⁻¹ - (1 - y)⁻¹) * ((y⁻¹) ^ 2 + ((1 - y)⁻¹) ^ 2) /
        (1 + exp (y⁻¹ - (1 - y)⁻¹)) ^ 2 :=
    eventually_of_mem (Ioo_mem_nhds hx h₁) fun y hy => deriv_eq hy.1 hy.2
  rw [he.deriv_eq, hd.deriv]
  have hE0 : 0 < E := exp_pos _
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  -- with `v = a - b` and `a + b = a * b = p ≥ 4`
  have hab : a + b = a * b := by simp only [ha, hb]; field_simp; ring
  obtain ⟨v, hv⟩ : ∃ v, v = a - b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a + b := ⟨_, rfl⟩
  have hv0 : 0 < v := by
    rw [hv, ha, hb, sub_pos]
    exact inv_strictAnti₀ hy (by linarith)
  have hb0 : 0 < b := inv_pos.2 hx
  have ha0 : 0 < a := inv_pos.2 hy
  have hv2 : v ^ 2 = p ^ 2 - 4 * p := by
    rw [hv, hp]
    linear_combination 4 * hab
  have hp4 : 4 ≤ p := by
    rw [hp]
    nlinarith [sq_nonneg (a - b)]
  have hP' : P = p ^ 2 - 2 * p := by
    rw [hP, hp]
    linear_combination 2 * hab
  have hQ' : Q = 2 * v * (p ^ 2 - p) := by
    rw [hQ, hv, hp]
    linear_combination 2 * (a - b) * hab
  -- the logistic function against a rational one
  have ht : E * (1 + v) ≤ 1 := by
    have hle : 1 + v ≤ exp v := by linarith [add_one_le_exp v]
    calc E * (1 + v) ≤ E * exp v := mul_le_mul_of_nonneg_left hle hE0.le
      _ = 1 := by rw [hE, hv, ← exp_add, sub_add_sub_cancel, sub_self, exp_zero]
  set R := p * (p - 2) ^ 2 - 4 * (p - 1) with hR
  have hR0 : 0 ≤ R := by nlinarith
  have hroot : 2 * (p - 1) * v ≤ R := by
    refine (pow_le_pow_iff_left₀ (by nlinarith) hR0 two_ne_zero).1 ?_
    rw [mul_pow, hv2, hR]
    obtain ⟨q, hq, rfl⟩ : ∃ q, 0 ≤ q ∧ p = 4 + q := ⟨p - 4, by linarith, by ring⟩
    nlinarith [pow_nonneg hq 6, pow_nonneg hq 5, pow_nonneg hq 4, pow_nonneg hq 3,
      sq_nonneg (q - 1 / 10)]
  have hkey : Q * (2 + v) ≤ P ^ 2 * v := by
    rw [hP', hQ']
    have := mul_le_mul_of_nonneg_left hroot (show 0 ≤ p * v by positivity)
    rw [hR] at this
    linarith
  have h2 : P ^ 2 * v * (1 + E) ≤ P ^ 2 * (1 - E) * (2 + v) := by
    have := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * P ^ 2 by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_right hkey (show 0 ≤ 1 + E by positivity)
  nlinarith

end Real.smoothTransition

end
