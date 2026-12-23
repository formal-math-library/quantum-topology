/-
Values of Laurent polynomials at a point of the unit circle, and the torsion of a knot exterior
at an abelian representation in terms of the sine.
-/
import Canon.Alexander.Normalized
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Laurent polynomials at a point of the unit circle

Let `ζ = e ^ (2 π i N / k)` for integers `N` and `k ≠ 0`, and let `ev` be the evaluation of
integral Laurent polynomials at `t = ζ`.

* `Alexander.eval₂_exp_T_one_sub_one_ne_zero`: `ev (t - 1) ≠ 0` when `k` does not divide `N`.
* `Alexander.conj_eval₂_exp_T`, `Alexander.conj_eval₂_exp`: the complex conjugate of
  `ev (t ^ n)` is `ev (t ^ (-n))`, and the complex conjugate of `ev p` is `ev` of `p(t⁻¹)`.
* `Alexander.exp_sub_one_mul_inv_sub_one`: `(ζ - 1) (ζ⁻¹ - 1) = (2 sin(π N / k)) ^ 2`.
* `Alexander.inv_mul_conj_eval₂_eq_sq_sin_div`: for a Laurent polynomial `Δ` with
  `Δ(t⁻¹) = Δ(t)` and a unit `u` of `ℤ[t, t⁻¹]`, the number `x = ev u * ev Δ / ev (t - 1)`
  satisfies `(x * conj x)⁻¹ = (2 sin(π N / k) / ev Δ) ^ 2`: the value `ev Δ` is real, the
  value of a unit has absolute value `1`, and `|ζ - 1| = 2 |sin(π N / k)|`.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Alexander

/-- The value of `t - 1` at `t = e ^ (2 π i N / k)` is not zero when `k` does not divide
`N`. -/
theorem eval₂_exp_T_one_sub_one_ne_zero (N k : ℤ) (hk : k ≠ 0) (ha : ¬ k ∣ N) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
      (T 1 - 1) ≠ 0 := by
  rw [map_sub, map_one, LaurentPolynomial.eval₂_T, zpow_one, Units.val_mk0, sub_ne_zero]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ha ⟨n, ?_⟩
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : (N : ℂ) / k = n := by
    have h4 : 2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) / k) =
        2 * (Real.pi : ℂ) * Complex.I * n := by
      rw [hn]
      ring
    exact mul_left_cancel₀ h2 h4
  rw [div_eq_iff hk'] at h3
  have h5 : (N : ℂ) = ((k * n : ℤ) : ℂ) := by
    rw [h3]
    push_cast
    ring
  exact_mod_cast h5

/-- The complex conjugate of `e ^ (2 π i N / k)` is its inverse. -/
theorem conj_exp_two_pi_mul (N k : ℤ) :
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (N / k))) =
      (Complex.exp (2 * Real.pi * Complex.I * (N / k)))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
  ring

/-- The complex conjugate of the value of `t ^ n` at `t = e ^ (2 π i N / k)` is the value of
`t ^ (-n)`. -/
theorem conj_eval₂_exp_T (N k n : ℤ) :
    (starRingEnd ℂ) (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
      (T n)) =
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
      (T (-n)) := by
  rw [LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, conj_exp_two_pi_mul, inv_zpow,
    zpow_neg]

/-- The complex conjugate of the value of an integral Laurent polynomial at
`t = e ^ (2 π i N / k)` is the value of the polynomial with `t` replaced by `t⁻¹`. -/
theorem conj_eval₂_exp (N k : ℤ) (p : ℤ[T;T⁻¹]) :
    (starRingEnd ℂ) (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _)) p) =
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
      (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, map_mul, invert_C, invert_T, conj_eval₂_exp_T,
      LaurentPolynomial.eval₂_C, eq_intCast, map_intCast]

/-- The value of `(t - 1) (t⁻¹ - 1)` at `t = e ^ (2 π i N / k)` is `(2 sin(π N / k)) ^ 2`. -/
theorem exp_sub_one_mul_inv_sub_one (N k : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I * (N / k)) - 1) *
        ((Complex.exp (2 * Real.pi * Complex.I * (N / k)))⁻¹ - 1) =
      (2 * Complex.sin (Real.pi * (N / k))) ^ 2 := by
  have hw : Complex.exp (Real.pi * (N / k) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hζ : Complex.exp (2 * Real.pi * Complex.I * (N / k)) =
      Complex.exp (Real.pi * (N / k) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsin : Complex.sin (Real.pi * (N / k)) =
      ((Complex.exp (Real.pi * (N / k) * Complex.I))⁻¹ -
        Complex.exp (Real.pi * (N / k) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin, neg_mul, Complex.exp_neg]
  rw [hζ, hsin]
  generalize Complex.exp (Real.pi * (N / k) * Complex.I) = w at hw
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  linear_combination (-(w ^ 2 - 1) ^ 2) * hI

/-- **The absolute value squared of `u Δ / (t - 1)` at a point of the unit circle.**  Let
`Δ` be an integral Laurent polynomial with `Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`, `u` a unit of
`ℤ[t, t⁻¹]` and `x` the value of `u Δ / (t - 1)` at `t = e ^ (2 π i N / k)`.  Then
`(x * conj x)⁻¹ = (2 sin(π N / k) / Δ(e ^ (2 π i N / k))) ^ 2`. -/
theorem inv_mul_conj_eval₂_eq_sq_sin_div (N k : ℤ) (Δ : ℤ[T;T⁻¹]) (hΔ : IsConwayNormalized Δ)
    (u : ℤ[T;T⁻¹]ˣ) :
    ((LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          (u : ℤ[T;T⁻¹]) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          Δ /
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          (T 1 - 1)) *
      (starRingEnd ℂ) (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          (u : ℤ[T;T⁻¹]) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          Δ /
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          (T 1 - 1)))⁻¹ =
      (2 * Complex.sin (Real.pi * (N / k)) /
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
          Δ) ^ 2 := by
  have hu : LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
        (u : ℤ[T;T⁻¹]) *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
        (invert (u : ℤ[T;T⁻¹])) = 1 := by
    rw [← map_mul]
    obtain ⟨n, h | h⟩ := LaurentPolynomial.int_isUnit_iff.mp u.isUnit
    · rw [h, invert_T, ← T_add, add_neg_cancel, T_zero, map_one]
    · rw [h, map_neg, invert_T, neg_mul_neg, ← T_add, add_neg_cancel, T_zero, map_one]
  have hden : LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
        (T 1 - 1) *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k))) (Complex.exp_ne_zero _))
        (invert (T 1 - 1)) = (2 * Complex.sin (Real.pi * (N / k))) ^ 2 := by
    have hinv : invert (T 1 - 1 : ℤ[T;T⁻¹]) = T (-1) - 1 := by
      rw [map_sub, invert_T, map_one]
    rw [hinv, map_sub, map_sub, map_one, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, zpow_one, zpow_neg, zpow_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, exp_sub_one_mul_inv_sub_one]
  rw [map_div₀, map_mul, conj_eval₂_exp, conj_eval₂_exp, conj_eval₂_exp, hΔ.1,
    div_mul_div_comm, hden, mul_mul_mul_comm, hu, one_mul, inv_div, div_pow, sq
      (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) _ Δ)]

end Alexander
