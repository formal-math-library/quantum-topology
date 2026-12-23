import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The numbers `e^{2πi q}` for rational `q`, and `ℚ/ℤ`

The roots of unity in `ℂ` are the numbers `e^{2πi q}` with `q` rational, and `q` is determined by
`e^{2πi q}` up to an integer: `q ↦ e^{2πi q}` is an injective homomorphism from `ℚ/ℤ`, written
`ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`, onto the roots of unity.

## Main statements

* `Rat.mk_eq_mk_iff_exists_int`, `Rat.mk_intCast_div_eq_mk_intCast_div_iff`: equality in `ℚ/ℤ`.
* `Complex.exp_two_pi_I_mul_ratCast_eq_iff`: `e^{2πi q} = e^{2πi r}` exactly when `q` and `r` have
  the same class in `ℚ/ℤ`.
* `Complex.exists_rat_eq_exp_two_pi_I_mul_of_isOfFinOrder`: an element of finite order is
  `e^{2πi q}` for a rational `q`.
* `Complex.orderOf_exp_two_pi_I_mul_ratCast`: the order of `e^{2πi q}` is the order of the class
  of `q` in `ℚ/ℤ`.
-/

namespace Rat

/-- Two rational numbers have the same class in `ℚ/ℤ` exactly when they differ by an integer. -/
theorem mk_eq_mk_iff_exists_int (q r : ℚ) :
    (QuotientAddGroup.mk q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = QuotientAddGroup.mk r ↔
      ∃ n : ℤ, q - r = n := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h : (n : ℚ) = -q + r := by simpa using hn
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h : ((-n : ℤ) : ℚ) = -q + r := by
      push_cast
      linarith
    simpa using h

/-- The classes in `ℚ/ℤ` of two fractions `a / N` and `b / N` with integer numerators are equal
exactly when `N` divides `a - b`. -/
theorem mk_intCast_div_eq_mk_intCast_div_iff (a b : ℤ) {N : ℕ} (hN : N ≠ 0) :
    (QuotientAddGroup.mk ((a : ℚ) / N) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
        QuotientAddGroup.mk ((b : ℚ) / N) ↔ (N : ℤ) ∣ a - b := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [mk_eq_mk_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (a : ℚ) - b = N * n := by
      field_simp at hn
      linarith
    exact_mod_cast h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (a : ℚ) - b = N * n := by exact_mod_cast hn
    field_simp
    linarith

end Rat

namespace Complex

/-- Two rational numbers `q`, `r` give the same complex number `e^{2πi q} = e^{2πi r}` exactly
when they have the same class in `ℚ/ℤ`. -/
theorem exp_two_pi_I_mul_ratCast_eq_iff (q r : ℚ) :
    exp (2 * Real.pi * I * q) = exp (2 * Real.pi * I * r) ↔
      (QuotientAddGroup.mk q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = QuotientAddGroup.mk r := by
  rw [exp_eq_exp_iff_exists_int, Rat.mk_eq_mk_iff_exists_int]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := two_pi_I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (q : ℂ) = r + n := by
      have h : 2 * (Real.pi : ℂ) * I * q = 2 * Real.pi * I * (r + n) := by
        rw [hn]
        ring
      exact mul_left_cancel₀ hpi h
    have h2 : ((q - r : ℚ) : ℂ) = ((n : ℚ) : ℂ) := by
      push_cast
      rw [h1]
      ring
    exact_mod_cast h2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (q : ℂ) = r + n := by
      have h' : ((q : ℚ) : ℂ) = ((r + n : ℚ) : ℂ) := by
        rw [← hn]
        ring_nf
      exact_mod_cast h'
    rw [h]
    ring

/-- The powers of `e^{2πi q}`: `(e^{2πi q})^n = e^{2πi (n q)}`. -/
theorem exp_two_pi_I_mul_ratCast_pow (q : ℚ) (n : ℕ) :
    exp (2 * Real.pi * I * q) ^ n = exp (2 * Real.pi * I * ((n • q : ℚ) : ℂ)) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast [nsmul_eq_mul]
  ring

/-- `e^{2πi q} = 1` for `q = 0`. -/
theorem exp_two_pi_I_mul_ratCast_zero : exp (2 * Real.pi * I * ((0 : ℚ) : ℂ)) = 1 := by
  simp

/-- `e^{2πi q} = i` for `q = 1/4`. -/
theorem exp_two_pi_I_mul_ratCast_quarter : exp (2 * Real.pi * I * ((1 / 4 : ℚ) : ℂ)) = I := by
  have h : 2 * (Real.pi : ℂ) * I * ((1 / 4 : ℚ) : ℂ) = (Real.pi : ℂ) / 2 * I := by
    push_cast
    ring
  rw [h, exp_mul_I, cos_pi_div_two, sin_pi_div_two]
  ring

/-- `e^{2πi q} = -1` for `q = 1/2`. -/
theorem exp_two_pi_I_mul_ratCast_half : exp (2 * Real.pi * I * ((1 / 2 : ℚ) : ℂ)) = -1 := by
  have h : 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℚ) : ℂ) = (Real.pi : ℂ) * I := by
    push_cast
    ring
  rw [h, exp_pi_mul_I]

/-- `e^{2πi q}` has absolute value `1`. -/
theorem norm_exp_two_pi_I_mul_ratCast (q : ℚ) : ‖exp (2 * Real.pi * I * q)‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * I * q = ((2 * Real.pi * q : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, norm_exp_ofReal_mul_I]

/-- A complex number of finite multiplicative order is `e^{2πi q}` for a rational number `q`. -/
theorem exists_rat_eq_exp_two_pi_I_mul_of_isOfFinOrder {z : ℂ} (hz : IsOfFinOrder z) :
    ∃ q : ℚ, z = exp (2 * Real.pi * I * q) := by
  obtain ⟨n, hn, hzn⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
  have : NeZero n := ⟨hn.ne'⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hzn
    exact zero_ne_one hzn
  have hmem : Units.mk0 z hz0 ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity']
    exact hzn
  obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity n (Units.mk0 z hz0)).1 hmem
  refine ⟨(i : ℚ) / n, ?_⟩
  rw [Units.val_mk0] at hi
  rw [← hi]
  push_cast
  rfl

/-- The multiplicative order of `e^{2πi q}`, for rational `q`, is the additive order of the class
of `q` in `ℚ/ℤ`. -/
theorem orderOf_exp_two_pi_I_mul_ratCast (q : ℚ) :
    orderOf (exp (2 * Real.pi * I * q)) =
      addOrderOf (QuotientAddGroup.mk q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  have key : ∀ n : ℕ, exp (2 * Real.pi * I * q) ^ n = 1 ↔
      n • (QuotientAddGroup.mk q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := fun n => by
    rw [exp_two_pi_I_mul_ratCast_pow, ← exp_two_pi_I_mul_ratCast_zero,
      exp_two_pi_I_mul_ratCast_eq_iff]
    rfl
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, key]
    exact addOrderOf_nsmul_eq_zero _
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← key]
    exact pow_orderOf_eq_one _

end Complex
