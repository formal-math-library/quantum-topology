import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Derivations of the coefficients and exponentials of power series

* `coeffDerivation D`: a derivation `D` of `R`, applied to the coefficients of power series over
  `R`.
* `expSeries f`: the exponential of a power series `f` without constant term.
* `coeffDerivation_expSeries`: `D (exp f) = D f exp f`.
-/

open PowerSeries Finset

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A derivation applied to the coefficients of power series. -/
def coeffDerivation (D : Derivation ℂ R R) : Derivation ℂ (PowerSeries R) (PowerSeries R) :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => D (coeff n f)
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
    fun f g => by
      ext n
      rw [smul_eq_mul, smul_eq_mul, mul_comm g]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul, map_add, map_sum,
        Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The coefficients. -/
@[simp]
theorem coeff_coeffDerivation (D : Derivation ℂ R R) (f : PowerSeries R) (n : ℕ) :
    coeff n (coeffDerivation D f) = D (coeff n f) :=
  coeff_mk n fun n => D (coeff n f)

/-- The exponential of a power series without constant term. -/
def expSeries (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ l ∈ range (n + 1), (l.factorial : ℂ)⁻¹ • coeff n (f ^ l)

omit [Algebra ℂ R] in
/-- The powers of a power series without constant term start in higher degree. -/
theorem coeff_pow_mul_eq_zero {f : PowerSeries R} (hf : constantCoeff f = 0) {n l : ℕ} (h : n < l)
    (g : PowerSeries R) : coeff n (f ^ l * g) = 0 := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 hf
  rw [mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

/-- The coefficients of a product with an exponential. -/
theorem coeff_expSeries_mul {f : PowerSeries R} (hf : constantCoeff f = 0) (g : PowerSeries R)
    (n : ℕ) : coeff n (expSeries f * g) =
      ∑ l ∈ range (n + 1), (l.factorial : ℂ)⁻¹ • coeff n (f ^ l * g) := by
  simp only [coeff_mul, expSeries, coeff_mk, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.sum_mul]
  have hij' := mem_antidiagonal.1 hij
  rw [← Finset.sum_subset (range_subset_range.2 (show ij.1 + 1 ≤ n + 1 by omega))]
  · exact Finset.sum_congr rfl fun l _ => smul_mul_assoc _ _ _
  · intro l _ hl
    have h := coeff_pow_mul_eq_zero hf (show ij.1 < l by simpa using hl) 1
    rw [mul_one] at h
    rw [h, zero_mul, smul_zero]

/-- **The derivative of an exponential.** -/
theorem coeffDerivation_expSeries (D : Derivation ℂ R R) {f : PowerSeries R}
    (hf : constantCoeff f = 0) :
    coeffDerivation D (expSeries f) = expSeries f * coeffDerivation D f := by
  ext n
  have h0 : constantCoeff (coeffDerivation D f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffDerivation,
      coeff_zero_eq_constantCoeff_apply, hf, map_zero]
  have h1 : coeff n (f ^ n * coeffDerivation D f) = 0 := by
    obtain ⟨q, hq⟩ := X_dvd_iff.2 h0
    rw [hq, mul_left_comm]
    cases n with
    | zero => exact coeff_zero_X_mul _
    | succ n => rw [coeff_succ_X_mul, coeff_pow_mul_eq_zero hf n.lt_succ_self]
  rw [coeff_expSeries_mul hf, Finset.sum_range_succ, h1, smul_zero, add_zero,
    coeff_coeffDerivation, expSeries, coeff_mk, map_sum, Finset.sum_range_succ', pow_zero,
    Derivation.map_smul, ← coeff_coeffDerivation, Derivation.map_one_eq_zero, map_zero, smul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.map_smul, ← coeff_coeffDerivation, Derivation.leibniz_pow, Nat.add_sub_cancel,
    smul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.succ_ne_zero), one_mul]

end ComplementaryLemmas.TwoMatrix
