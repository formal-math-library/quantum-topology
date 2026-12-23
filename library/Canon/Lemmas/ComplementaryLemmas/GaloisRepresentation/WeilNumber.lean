import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree

/-!
# A Weil number that is not integral

The number `(3 + 4 i) / 5` has absolute value one for all embeddings into the complex numbers, so it
is a Weil number of weight zero. No product with a power of two is an algebraic integer.

## Main results

* `ComplementaryLemmas.isWeilNumber_zero_of_quadratic`
* `ComplementaryLemmas.not_isIntegral_two_pow_mul`
-/

open Polynomial

namespace ComplementaryLemmas

variable {F : Type*} [Field F] [CharZero F] {α : F} (hα : 5 * α ^ 2 - 6 * α + 5 = 0)

include hα

/-- The number `(3 + 4 i) / 5` is a Weil number of weight zero. -/
theorem isWeilNumber_zero_of_quadratic (q : ℕ) : IsWeilNumber q 0 α := by
  let p : ℚ[X] := C 5 * X ^ 2 - C 6 * X + C 5
  have hp : p ≠ 0 := fun h => by
    have h1 := congrArg (eval 0) h
    simp [p] at h1
  have hp' : aeval α p = 0 := by simpa [p] using hα
  refine ⟨⟨p, hp, hp'⟩, fun β hβ => ?_⟩
  have h1 : 5 * β ^ 2 - 6 * β + 5 = 0 := by
    have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ α hp') hβ
    simpa [p] using h2
  have h2 : (5 * β - 3 - 4 * Complex.I) * (5 * β - 3 + 4 * Complex.I) = 0 := by
    linear_combination 5 * h1 - 16 * Complex.I_sq
  have h4 : ‖(5 : ℂ) * β‖ = 5 := by
    have h5 : √((3 : ℝ) * 3 + 4 * 4) = 5 := by
      rw [show (3 : ℝ) * 3 + 4 * 4 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rcases mul_eq_zero.1 h2 with h | h
    · rw [show 5 * β = ⟨3, 4⟩ by
        rw [sub_sub, sub_eq_zero] at h
        rw [h]
        apply Complex.ext <;> simp, Complex.norm_def, Complex.normSq_mk, h5]
    · rw [show 5 * β = ⟨3, -4⟩ by
        rw [sub_add, sub_eq_zero] at h
        rw [h]
        apply Complex.ext <;> simp, Complex.norm_def, Complex.normSq_mk, neg_mul_neg, h5]
  have h3 : ‖β‖ = 1 := by
    rw [norm_mul, Complex.norm_ofNat] at h4
    linarith
  rw [h3]
  simp

/-- No product of `(3 + 4 i) / 5` with a power of two is an algebraic integer. -/
theorem not_isIntegral_two_pow_mul (i : ℕ) : ¬ IsIntegral ℤ ((2 : F) ^ i * α) := by
  intro h
  let p : ℚ[X] := X ^ 2 + (C (-(6 * 2 ^ i / 5)) * X + C (4 ^ i))
  have hp : p.Monic := monic_X_pow_add (degree_linear_le.trans_lt (by decide))
  have hp2 : p.natDegree = 2 := by
    simp only [p]
    compute_degree!
  have h1 : aeval ((2 : F) ^ i * α) p = 0 := by
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_div₀, map_ofNat]
    have h4 : (4 : F) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
    rw [h4]
    linear_combination (2 ^ i * 2 ^ i / 5) * hα
  have h2 : minpoly ℚ ((2 : F) ^ i * α) = p := by
    have h3 : IsIntegral ℚ ((2 : F) ^ i * α) := ⟨p, hp, h1⟩
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h3) hp (minpoly.dvd ℚ _ h1) ?_).symm
    rw [hp2, minpoly.two_le_natDegree_iff h3]
    rintro ⟨r, hr⟩
    rw [← hr, aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap ℚ F).injective] at h1
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h1
    have h4 : (4 : ℚ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℚ) < 2 ^ i := by positivity
    rw [h4] at h1
    nlinarith [sq_nonneg (r - 3 * 2 ^ i / 5), mul_pos h5 h5]
  -- the trace would be an integer
  have h3 := congrArg (coeff · 1)
    (h2.symm.trans (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h))
  simp only [p, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C, coeff_map] at h3
  norm_num at h3
  set n := (minpoly ℤ ((2 : F) ^ i * α)).coeff 1
  have h4 : (5 : ℤ) ∣ 6 * 2 ^ i := ⟨-n, by
    have h5 : (6 : ℚ) * 2 ^ i = 5 * -n := by linarith
    exact_mod_cast h5⟩
  have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 Nat.prime_five
  rcases h5.dvd_or_dvd h4 with h6 | h6
  · omega
  · have := h5.dvd_of_dvd_pow h6
    omega

end ComplementaryLemmas
