import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The unit complex numbers `e^{2πik/p}` as directions

The `p` numbers `e^{2πik/p}`, `k < p`, are distinct and of norm one; a positive real multiple of
a number of norm one determines both the multiple and the number.

## Main statements

* `Complex.norm_exp_two_pi_mul_I_mul_natCast_div`: `e^{2πik/p}` has norm one.
* `Complex.exp_two_pi_mul_I_mul_natCast_div_inj`: the numbers `e^{2πik/p}` with `k < p` are
  distinct.
* `Complex.exp_two_pi_mul_I_mul_natCast_div_pow`: the `p`-th power of `e^{2πik/p}` is one.
* `Complex.ofReal_mul_eq_ofReal_mul_iff`: for positive reals `r`, `s` and numbers `u`, `v` of
  norm one, `r u = s v` exactly when `r = s` and `u = v`.
-/

namespace Complex

/-- The number `e^{2πik/p}` is the `k`-th power of `e^{2πi/p}`. -/
theorem exp_two_pi_mul_I_mul_natCast_div (k p : ℕ) :
    exp (2 * Real.pi * I * (k : ℂ) / (p : ℂ)) = exp (2 * Real.pi * I / (p : ℂ)) ^ k := by
  rw [← exp_nat_mul]
  congr 1
  ring

/-- The number `e^{2πik/p}` has norm one. -/
theorem norm_exp_two_pi_mul_I_mul_natCast_div (k p : ℕ) :
    ‖exp (2 * Real.pi * I * (k : ℂ) / (p : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * I * (k : ℂ) / (p : ℂ) = ((2 * Real.pi * k / p : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, norm_exp_ofReal_mul_I]

/-- The `p`-th power of `e^{2πik/p}` is one, for `p ≠ 0`. -/
theorem exp_two_pi_mul_I_mul_natCast_div_pow (k : ℕ) {p : ℕ} (hp : p ≠ 0) :
    exp (2 * Real.pi * I * (k : ℂ) / (p : ℂ)) ^ p = 1 := by
  rw [exp_two_pi_mul_I_mul_natCast_div, pow_right_comm,
    (isPrimitiveRoot_exp p hp).pow_eq_one, one_pow]

/-- The numbers `e^{2πik/p}` with `k < p` are distinct. -/
theorem exp_two_pi_mul_I_mul_natCast_div_inj {p k l : ℕ} (hk : k < p) (hl : l < p)
    (h : exp (2 * Real.pi * I * (k : ℂ) / (p : ℂ)) = exp (2 * Real.pi * I * (l : ℂ) / (p : ℂ))) :
    k = l := by
  rw [exp_two_pi_mul_I_mul_natCast_div, exp_two_pi_mul_I_mul_natCast_div] at h
  exact (isPrimitiveRoot_exp p (by omega)).pow_inj hk hl h

/-- The number `e^{2πi·0/p}` is one. -/
theorem exp_two_pi_mul_I_mul_zero_div (p : ℕ) :
    exp (2 * Real.pi * I * ((0 : ℕ) : ℂ) / (p : ℂ)) = 1 := by
  rw [Nat.cast_zero, mul_zero, zero_div, exp_zero]

/-- The number `e^{2πi·1/2}` is `-1`. -/
theorem exp_two_pi_mul_I_mul_one_div_two :
    exp (2 * Real.pi * I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
  rw [← exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- The number `e^{2πi·1/4}` is `i`. -/
theorem exp_two_pi_mul_I_mul_one_div_four :
    exp (2 * Real.pi * I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) = I := by
  have h : 2 * (Real.pi : ℂ) * I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = (Real.pi : ℂ) / 2 * I := by
    push_cast
    ring
  rw [h, exp_mul_I, cos_pi_div_two, sin_pi_div_two, zero_add, one_mul]

/-- For positive reals `r`, `s` and complex numbers `u`, `v` of norm one, `r u = s v` exactly
when `r = s` and `u = v`. -/
theorem ofReal_mul_eq_ofReal_mul_iff {r s : ℝ} {u v : ℂ} (hr : 0 < r) (hs : 0 < s)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : (r : ℂ) * u = s * v ↔ r = s ∧ u = v := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
  have hrs : r = s := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, hu, hv, mul_one, mul_one, norm_real, norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le] at this
  refine ⟨hrs, ?_⟩
  rw [hrs] at h
  exact mul_left_cancel₀ (ofReal_ne_zero.2 hs.ne') h

end Complex
