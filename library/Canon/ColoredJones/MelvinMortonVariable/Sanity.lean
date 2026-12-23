/-
Tests of the Melvin–Morton variable `z`.
-/
import Canon.ColoredJones.MelvinMortonVariable
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests of the Melvin–Morton variable `z`

The variable `ColoredJones.melvinMortonVariable N k` is `2i sin (πa)` with `a = N/k`, a purely
imaginary number of absolute value at most `2`; it is `q^{N/2} - q^{-N/2}` for the square root
`exp (πi/k)` of `q = exp (2πi/k)`, and its square is `q^N + q^{-N} - 2`.  It is `2i` for `N = 1`,
`k = 2` and `i` for `N = 1`, `k = 6`; it vanishes exactly when `k` divides `N`, and it is odd in
`N` and in `k`.  The formula `N h = 2 log (√(1 + z²/4) + z/2) · h / log (1 + h)` of the source,
with `h = q - 1`, holds with the principal branches for `0 < a ≤ 1/2`, and the leading term of
`N h` is `z`: the quotient `z / (N h)` tends to `1` as `k` tends to infinity.  The variable is
not the product `N h` itself.
-/

namespace ColoredJones

namespace MelvinMortonVariableSanity

open scoped Real Topology

open Complex

/-- Property. The source's second form `z = 2i sin (πa)`, `a = N/k`. -/
theorem melvinMortonVariable_eq_two_I_mul_sin (N k : ℤ) :
    melvinMortonVariable N k = 2 * I * Complex.sin (π * N / k) := by
  have h : (π : ℂ) * I * N / k = (π * N / k) * I := by ring
  have h' : -((π : ℂ) * N / k * I) = -(π * N / k) * I := by ring
  rw [melvinMortonVariable, h, Complex.sin, h']
  have hI : I * I = -1 := I_mul_I
  linear_combination (Complex.exp (↑π * ↑N / ↑k * I) - Complex.exp (-(↑π * ↑N / ↑k) * I)) * hI

/-- Property. `z` is purely imaginary: it is `i` times the real number `2 sin (πN/k)`. -/
theorem melvinMortonVariable_eq_ofReal_mul_I (N k : ℤ) :
    melvinMortonVariable N k = ((2 * Real.sin (π * N / k) : ℝ) : ℂ) * I := by
  rw [melvinMortonVariable_eq_two_I_mul_sin]
  push_cast
  ring

/-- Property. The absolute value of `z` is at most `2`. -/
theorem norm_melvinMortonVariable_le (N k : ℤ) : ‖melvinMortonVariable N k‖ ≤ 2 := by
  rw [melvinMortonVariable_eq_ofReal_mul_I, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_two]
  have := Real.abs_sin_le_one (π * N / k)
  linarith

/-- Property. `z = q^{N/2} - q^{-N/2}` for the square root `q^{1/2} = exp (πi/k)` of
`q = exp (2πi/k)`. -/
theorem melvinMortonVariable_eq_zpow_sub_zpow (N k : ℤ) :
    melvinMortonVariable N k = exp (π * I / k) ^ N - exp (π * I / k) ^ (-N) ∧
      exp (π * I / k) ^ 2 = exp (2 * π * I / k) := by
  refine ⟨?_, ?_⟩
  · rw [melvinMortonVariable, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    congr 2 <;> push_cast <;> ring
  · rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Property. The square of `z` is `q^N + q^{-N} - 2` with `q = exp (2πi/k)`, in which no square
root of `q` enters. -/
theorem melvinMortonVariable_sq (N k : ℤ) :
    melvinMortonVariable N k ^ 2 =
      exp (2 * π * I / k) ^ N + exp (2 * π * I / k) ^ (-N) - 2 := by
  rw [melvinMortonVariable, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have h1 : ((N : ℤ) : ℂ) * (2 * π * I / k) = π * I * N / k + π * I * N / k := by ring
  have h2 : ((-N : ℤ) : ℂ) * (2 * π * I / k) = -(π * I * N / k) + -(π * I * N / k) := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have h3 : exp (π * I * N / k) * exp (-(π * I * N / k)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-2 : ℂ) * h3

/-- Value. For `N = 1` and `k = 2`, where `q = -1` and `a = 1/2`, the variable is `z = 2i`. -/
theorem melvinMortonVariable_one_two : melvinMortonVariable 1 2 = 2 * I := by
  rw [melvinMortonVariable_eq_ofReal_mul_I]
  have h : (π : ℝ) * ((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = π / 2 := by
    push_cast
    ring
  rw [h, Real.sin_pi_div_two]
  push_cast
  ring

/-- Value. For `N = 1` and `k = 6`, where `a = 1/6`, the variable is `z = i`. -/
theorem melvinMortonVariable_one_six : melvinMortonVariable 1 6 = I := by
  rw [melvinMortonVariable_eq_ofReal_mul_I]
  have h : (π : ℝ) * ((1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) = π / 6 := by
    push_cast
    ring
  rw [h, Real.sin_pi_div_six]
  push_cast
  ring

/-- Property. For a level `k ≠ 0` the variable `z` vanishes exactly when `a = N/k` is an
integer, that is when `k` divides `N`. -/
theorem melvinMortonVariable_eq_zero_iff (N k : ℤ) (hk : k ≠ 0) :
    melvinMortonVariable N k = 0 ↔ k ∣ N := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [melvinMortonVariable_eq_ofReal_mul_I, mul_eq_zero, or_iff_left I_ne_zero,
    Complex.ofReal_eq_zero, mul_eq_zero, or_iff_right two_ne_zero, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn
    have h2 : ((k * n : ℤ) : ℝ) = (N : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2.symm
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

/-- Value. For the level `k = 0`, outside the domain of the source, the value is `0`. -/
theorem melvinMortonVariable_zero_right (N : ℤ) : melvinMortonVariable N 0 = 0 := by
  simp [melvinMortonVariable]

/-- Property. The variable is odd in the colour and in the level. -/
theorem melvinMortonVariable_neg (N k : ℤ) :
    melvinMortonVariable (-N) k = -melvinMortonVariable N k ∧
      melvinMortonVariable N (-k) = -melvinMortonVariable N k := by
  have h1 : (π : ℂ) * I * ((-N : ℤ) : ℂ) / k = -(π * I * N / k) := by
    push_cast
    ring
  have h2 : (π : ℂ) * I * N / ((-k : ℤ) : ℂ) = -(π * I * N / k) := by
    push_cast
    rw [div_neg]
  constructor
  · rw [melvinMortonVariable, melvinMortonVariable, h1, neg_neg]
    ring
  · rw [melvinMortonVariable, melvinMortonVariable, h2, neg_neg]
    ring

/-- Property. The source's formula `N h = 2 log (√(1 + z²/4) + z/2) · h / log (1 + h)` with
`h = q - 1`, for `1 ≤ N` and `2N ≤ k`, that is for `0 < a ≤ 1/2`: it holds for the principal
branches of the square root and of the logarithm, which have the values `1` and `0` at `z = 0`
and `h = 0`. -/
theorem intCast_mul_eq_two_mul_log (N k : ℤ) (hN : 1 ≤ N) (hk : 2 * N ≤ k) :
    (N : ℂ) * (exp (2 * π * I / k) - 1) =
      2 * log (sqrt (1 + melvinMortonVariable N k ^ 2 / 4) + melvinMortonVariable N k / 2) *
        (exp (2 * π * I / k) - 1) / log (1 + (exp (2 * π * I / k) - 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : (0 : ℤ) < k)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : (0 : ℤ) < N)
  have hk2 : (2 : ℝ) * N ≤ k := by exact_mod_cast hk
  have hθ0 : 0 < π * (N : ℝ) / k := by positivity
  have hθ1 : π * (N : ℝ) / k ≤ π / 2 := by
    rw [div_le_div_iff₀ hk0 two_pos]
    nlinarith [Real.pi_pos]
  have hz := melvinMortonVariable_eq_ofReal_mul_I N k
  have hcos : 0 ≤ Real.cos (π * (N : ℝ) / k) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ1
  have hsq : 1 + melvinMortonVariable N k ^ 2 / 4 =
      ((Real.cos (π * (N : ℝ) / k) ^ 2 : ℝ) : ℂ) := by
    have hr : 1 - Real.sin (π * (N : ℝ) / k) ^ 2 = Real.cos (π * (N : ℝ) / k) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (π * (N : ℝ) / k)]
    rw [hz, mul_pow, I_sq, ← hr]
    push_cast
    ring
  have hsqrt : sqrt (1 + melvinMortonVariable N k ^ 2 / 4) =
      (Real.cos (π * (N : ℝ) / k) : ℂ) := by
    have h2 : (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      norm_num
    rw [hsq, Complex.sqrt, h2, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hcos]
  have hexp : (Real.cos (π * (N : ℝ) / k) : ℂ) + melvinMortonVariable N k / 2 =
      exp (((π * (N : ℝ) / k : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, hz, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hlog1 : log (sqrt (1 + melvinMortonVariable N k ^ 2 / 4) + melvinMortonVariable N k / 2) =
      ((π * (N : ℝ) / k : ℝ) : ℂ) * I := by
    rw [hsqrt, hexp, Complex.log_exp]
    · rw [Complex.mul_I_im, Complex.ofReal_re]
      linarith [Real.pi_pos]
    · rw [Complex.mul_I_im, Complex.ofReal_re]
      linarith [Real.pi_pos]
  have hq : (2 : ℂ) * π * I / k = ((2 * π / k : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hlog2 : log (1 + (exp (2 * π * I / k) - 1)) = 2 * π * I / k := by
    rw [add_sub_cancel, hq, Complex.log_exp]
    · rw [Complex.mul_I_im, Complex.ofReal_re]
      have : 0 < 2 * π / (k : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [Complex.mul_I_im, Complex.ofReal_re, div_le_iff₀ hk0]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have : (2 : ℝ) ≤ k := by linarith
      nlinarith [Real.pi_pos]
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hlog1, hlog2]
  push_cast
  field_simp

/-- Property. The leading term of `N h` is `z`: for a colour `N ≠ 0` the quotient `z / (N h)`,
`h = q - 1`, tends to `1` as the level `k` tends to infinity. -/
theorem tendsto_melvinMortonVariable_div (N : ℤ) (hN : N ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ => melvinMortonVariable N k / ((N : ℂ) * (exp (2 * π * I / k) - 1)))
      Filter.atTop (𝓝 1) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : HasDerivAt (fun x : ℂ => exp (π * I * N * x) - exp (-(π * I * N) * x))
      (π * I * N + π * I * N) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul ((π : ℂ) * I * N)).cexp
    have h2 := ((hasDerivAt_id (0 : ℂ)).const_mul (-((π : ℂ) * I * N))).cexp
    have h3 := h1.sub h2
    simp only [id, mul_zero, Complex.exp_zero, mul_one, one_mul, sub_neg_eq_add] at h3
    exact h3
  have hg : HasDerivAt (fun x : ℂ => exp (2 * π * I * x) - 1) (2 * π * I) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul ((2 : ℂ) * π * I)).cexp
    have h3 := h1.sub_const 1
    simp only [id, mul_zero, Complex.exp_zero, mul_one, one_mul] at h3
    exact h3
  have hx : Filter.Tendsto (fun k : ℕ => ((k : ℂ))⁻¹) Filter.atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simpa using this
  have hF : Filter.Tendsto
      (fun k : ℕ => (k : ℂ) * (exp (π * I * N / k) - exp (-(π * I * N / k))))
      Filter.atTop (𝓝 (π * I * N + π * I * N)) := by
    refine (hf.tendsto_slope_zero.comp hx).congr fun k => ?_
    have e1 : (π : ℂ) * I * N * (k : ℂ)⁻¹ = π * I * N / k := by ring
    have e2 : -((π : ℂ) * I * N) * (k : ℂ)⁻¹ = -(π * I * N / k) := by ring
    simp only [Function.comp_apply, zero_add, mul_zero, Complex.exp_zero, sub_self, sub_zero,
      smul_eq_mul, inv_inv]
    rw [e1, e2]
  have hG : Filter.Tendsto (fun k : ℕ => (k : ℂ) * (exp (2 * π * I / k) - 1))
      Filter.atTop (𝓝 (2 * π * I)) := by
    refine (hg.tendsto_slope_zero.comp hx).congr fun k => ?_
    have e3 : (2 : ℂ) * π * I * (k : ℂ)⁻¹ = 2 * π * I / k := by ring
    simp only [Function.comp_apply, zero_add, mul_zero, Complex.exp_zero, sub_self, sub_zero,
      smul_eq_mul, inv_inv]
    rw [e3]
  have hlim := hF.div (hG.const_mul (N : ℂ)) (by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨hNc, ⟨⟨two_ne_zero, hπ⟩, I_ne_zero⟩⟩)
  have h1 : (π * I * N + π * I * N : ℂ) / ((N : ℂ) * (2 * π * I)) = 1 := by
    field_simp
    ring
  rw [h1] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Pi.div_apply, melvinMortonVariable, Int.cast_natCast]
  rw [mul_left_comm, mul_div_mul_left _ _ hk0]

/-- Non-example. The variable `z` stands in for the product `N h`, `h = q - 1`, and is not equal
to it: for `N = 1` and `k = 2` it is `2i`, while `N h = -2`. -/
theorem melvinMortonVariable_one_two_ne :
    melvinMortonVariable 1 2 ≠ ((1 : ℤ) : ℂ) * (exp (2 * π * I / ((2 : ℤ) : ℂ)) - 1) := by
  have h : (2 : ℂ) * π * I / ((2 : ℤ) : ℂ) = π * I := by
    push_cast
    ring
  rw [melvinMortonVariable_one_two, h, Complex.exp_pi_mul_I]
  intro h2
  have h3 := congrArg Complex.im h2
  norm_num at h3

end MelvinMortonVariableSanity

end ColoredJones
