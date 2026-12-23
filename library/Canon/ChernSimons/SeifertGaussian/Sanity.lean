/-
Tests for the series in the sl(2) invariant of Seifert fibred homology spheres.
-/
import Canon.ChernSimons.SeifertGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Tests of the Seifert Gaussian series

* The constant terms, low coefficients and the defining identities of the series.
* All coefficients: the series are quotients of the exponential series of `sinh`, and the bracket of
  a power of `x` is a Gaussian integral.
* The product of the series for the Poincaré sphere begins `1 - 6ℏ + 42ℏ²`.
-/

noncomputable section

namespace ChernSimons.SeifertGaussianSanity

open PowerSeries Finset

/-- The inverse of a rational series with constant term one, in low degrees. -/
theorem coeff_inv_one_two {φ : PowerSeries ℚ} (h : constantCoeff φ = 1) :
    constantCoeff φ⁻¹ = 1 ∧ coeff 1 φ⁻¹ = -coeff 1 φ ∧
      coeff 2 φ⁻¹ = coeff 1 φ ^ 2 - coeff 2 φ := by
  have hm : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel φ (by rw [h]; exact one_ne_zero)
  have h0 : constantCoeff φ⁻¹ = 1 := by simp [PowerSeries.constantCoeff_inv, h]
  have h1 := congrArg (coeff 1) hm
  have h2 := congrArg (coeff 2) hm
  rw [coeff_mul] at h1 h2
  simp [Finset.Nat.antidiagonal_succ, h, h0] at h1 h2
  refine ⟨h0, by linarith, ?_⟩
  have e : coeff 1 φ⁻¹ = -coeff 1 φ := by linarith
  rw [e] at h2
  linarith [sq (coeff 1 φ)]

/-- The constant term of `G` is `1`. -/
theorem constantCoeff_sinhRatioSeries {n : ℕ} (p : Fin n → ℕ) :
    constantCoeff (sinhRatioSeries p) = 1 := by
  have h : ∀ a : ℚ, constantCoeff (rescale a sinhSqrtSeries) = 1 := fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp [sinhSqrtSeries]
  have h1 : constantCoeff sinhSqrtSeries = 1 := by simp [sinhSqrtSeries]
  simp [sinhRatioSeries, map_prod, h, h1]

/-- The defining identity: `G S^n = ∏ S(x / pᵢ²) S²`, with `S = sinh (√x) / √x`. -/
theorem sinhRatioSeries_mul_pow {n : ℕ} (p : Fin n → ℕ) :
    sinhRatioSeries p * sinhSqrtSeries ^ n =
      (∏ i, rescale (((p i : ℚ) ^ 2)⁻¹) sinhSqrtSeries) * sinhSqrtSeries ^ 2 := by
  have h : constantCoeff sinhSqrtSeries ≠ 0 := by
    simp [sinhSqrtSeries]
  rw [sinhRatioSeries, mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel _ h, one_pow, mul_one]

/-- The series `sinh (a x) = (exp (a x) - exp (-a x)) / 2`. -/
def sinhSeries (a : ℚ) : PowerSeries ℚ :=
  C (1 / 2) * (rescale a (exp ℚ) - rescale (-a) (exp ℚ))

/-- The series `sinh (a x)` is `a x S(a² x²)`, with `S(x) = sinh (√x) / √x`. -/
theorem sinhSeries_eq (a : ℚ) :
    sinhSeries a = C a * (X * expand 2 two_ne_zero (rescale (a ^ 2) sinhSqrtSeries)) := by
  ext m
  rw [sinhSeries, coeff_C_mul, map_sub, coeff_rescale, coeff_rescale, coeff_exp, coeff_C_mul]
  rcases m with _ | m
  · simp
  rw [coeff_succ_X_mul, coeff_expand]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left _ two_pos, coeff_rescale,
      (odd_two_mul_add_one j).neg_pow, sinhSqrtSeries, coeff_mk, ← pow_mul]
    simp
    ring
  · rw [if_neg (by omega), (show Even (2 * j + 1 + 1) from ⟨j + 1, by ring⟩).neg_pow]
    simp

/-- The formula of the source with `x = y²`: the series `G(y²)` is
`∏ᵢ pᵢ sinh (y / pᵢ) / (y² (sinh y) ^ (n - 2))`. -/
theorem expand_sinhRatioSeries {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, p i ≠ 0) :
    expand 2 two_ne_zero (sinhRatioSeries p) * X ^ 2 * sinhSeries 1 ^ n =
      (∏ i, C (p i : ℚ) * sinhSeries (p i : ℚ)⁻¹) * sinhSeries 1 ^ 2 := by
  have h1 : sinhSeries 1 = X * expand 2 two_ne_zero sinhSqrtSeries := by
    simp [sinhSeries_eq]
  have hi (i : Fin n) : C (p i : ℚ) * sinhSeries (p i : ℚ)⁻¹ =
      X * expand 2 two_ne_zero (rescale ((p i : ℚ) ^ 2)⁻¹ sinhSqrtSeries) := by
    rw [sinhSeries_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hp i)),
      map_one, one_mul, inv_pow]
  have h := congrArg (expand 2 two_ne_zero) (sinhRatioSeries_mul_pow p)
  simp only [map_mul, map_pow, map_prod] at h
  simp only [hi, h1, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  linear_combination X ^ (n + 2) * h

/-- Without fibres `G` is `sinh² √x / x = 1 + x/3 + 2x²/45 + ⋯`. -/
theorem sinhRatioSeries_empty :
    coeff 1 (sinhRatioSeries ![]) = 1 / 3 ∧ coeff 2 (sinhRatioSeries ![]) = 2 / 45 := by
  constructor <;>
    norm_num [sinhRatioSeries, sinhSqrtSeries, sq, coeff_mul, Finset.Nat.antidiagonal_succ,
      coeff_mk, Nat.factorial]

/-- One fibre of order `a`: `G = S(x / a²) S(x)` begins `1 + (a⁻² + 1) x / 6`. -/
theorem sinhRatioSeries_singleton (a : ℕ) :
    coeff 1 (sinhRatioSeries ![a]) = (((a : ℚ) ^ 2)⁻¹ + 1) / 6 := by
  obtain ⟨hi0, hi1, -⟩ := coeff_inv_one_two (φ := sinhSqrtSeries) (by simp [sinhSqrtSeries])
  simp only [← coeff_zero_eq_constantCoeff] at hi0
  norm_num [sinhRatioSeries, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_rescale,
    hi0, hi1]
  norm_num [sinhSqrtSeries, coeff_mk, Nat.factorial]
  ring

/-- For the fibres of orders `2, 3, 5` the first two coefficients of `G`. -/
theorem sinhRatioSeries_poincare :
    coeff 1 (sinhRatioSeries ![2, 3, 5]) = -539 / 5400 ∧
      coeff 2 (sinhRatioSeries ![2, 3, 5]) = 982921 / 97200000 := by
  obtain ⟨hi0, hi1, hi2⟩ := coeff_inv_one_two (φ := sinhSqrtSeries) (by simp [sinhSqrtSeries])
  simp only [← coeff_zero_eq_constantCoeff] at hi0
  constructor <;>
    norm_num [sinhRatioSeries, Fin.prod_univ_three, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, coeff_rescale, hi0, hi1, hi2] <;>
    norm_num [sinhSqrtSeries, coeff_mk, Nat.factorial, hi0, hi1, hi2,
      show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl]

/-- The formal integral of `1` is `1`. -/
theorem gaussianBracket_one (e : ℚ) : gaussianBracket e 1 = 1 := by
  ext m
  rcases m with _ | m <;> simp [gaussianBracket, coeff_one]

/-- The formal integral of `x` is `(3 / 2e) ℏ`. -/
theorem gaussianBracket_X (e : ℚ) : gaussianBracket e X = C (3 / (2 * e)) * X := by
  ext m
  rcases m with _ | _ | m <;> simp [gaussianBracket, coeff_X, Nat.factorial]
  ring

/-- Consecutive values of the bracket on powers of `x` differ by the factor `(2m + 3) / (2e)`. -/
theorem gaussianBracket_X_pow_succ (e : ℚ) (m : ℕ) :
    coeff (m + 1) (gaussianBracket e (X ^ (m + 1))) =
      (2 * m + 3) / (2 * e) * coeff m (gaussianBracket e (X ^ m)) := by
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  simp only [gaussianBracket, coeff_mk, coeff_X_pow_self]
  rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Nat.factorial_succ,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m, pow_succ]
  rcases eq_or_ne e 0 with rfl | he
  · simp
  push_cast
  field_simp
  ring

/-- The formal integral is linear in the series. -/
theorem gaussianBracket_add (e : ℚ) (G H : PowerSeries ℚ) :
    gaussianBracket e (G + H) = gaussianBracket e G + gaussianBracket e H := by
  ext m
  simp [gaussianBracket, add_mul, add_div]

open Real MeasureTheory Nat in
/-- The bracket is a Gaussian integral: for `h, e > 0` the value on `x ^ m` is
`√(h³ e³ / 16π) ∫ exp (-h e β² / 4) β² (h β / 2) ^ (2m) dβ`. -/
theorem gaussianBracket_eq_integral {e : ℚ} (he : 0 < e) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ((coeff m (gaussianBracket e (X ^ m)) : ℚ) : ℝ) * h ^ m =
      √(h ^ 3 * e ^ 3 / (16 * π)) *
        ∫ β : ℝ, Real.exp (-(h * e * β ^ 2 / 4)) * β ^ 2 * (h * β / 2) ^ (2 * m) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = h * e / 4 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have h1 : ∫ β : ℝ, Real.exp (-(h * e * β ^ 2 / 4)) * β ^ 2 * (h * β / 2) ^ (2 * m) =
      2 * ∫ β in Set.Ioi (0 : ℝ), (h / 2) ^ (2 * m) *
        (β ^ (2 * m + 2 : ℝ) * Real.exp (-b * β ^ (2 : ℝ))) := by
    rw [← integral_comp_abs (f := fun β => (h / 2) ^ (2 * m) *
        (β ^ (2 * m + 2 : ℝ) * Real.exp (-b * β ^ (2 : ℝ))))]
    congr 1
    ext β
    have h2 : |β| ^ (2 * m + 2 : ℝ) = β ^ (2 * m) * β ^ 2 := by
      rw [← pow_add, ← (show Even (2 * m + 2) from ⟨m + 1, by ring⟩).pow_abs, ← rpow_natCast]
      push_cast
      rfl
    rw [h2, rpow_two, sq_abs, hb, mul_div_right_comm h β 2, mul_pow]
    ring_nf
  have h3 : √(h ^ 3 * e ^ 3 / (16 * π)) = 2 * b * √b / √π := by
    rw [show h ^ 3 * e ^ 3 / (16 * π) = (2 * b) ^ 2 * b / π by rw [hb]; field_simp; ring,
      sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [h1, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos
    (by linarith [m.cast_nonneg (α := ℝ)]) hb0, h3]
  have h4 : ((2 * m + 2 : ℝ) + 1) / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by
    push_cast
    ring
  have h5 : b ^ (-((2 * m + 2 : ℝ) + 1) / 2) = (b ^ (m + 1) * √b)⁻¹ := by
    rw [neg_div, h4, rpow_neg hb0.le, rpow_add hb0, rpow_natCast, sqrt_eq_rpow]
  have h6 : ((2 * m + 1)! : ℝ) = (2 * m + 1)‼ * (2 ^ m * m !) := by
    exact_mod_cast (factorial_eq_mul_doubleFactorial (2 * m)).trans
      (congrArg _ (doubleFactorial_two_mul m))
  rw [h5, h4, Gamma_nat_add_half, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have h7 : √b ≠ 0 := (sqrt_pos.2 hb0).ne'
  have h8 : (h : ℝ) = 4 * b / e := by rw [hb]; field_simp
  simp only [gaussianBracket, coeff_mk, coeff_X_pow_self]
  push_cast
  have h9 : (4 : ℝ) ^ (2 * m) = 2 ^ (4 * m) := by
    rw [pow_mul, pow_mul]
    norm_num
  rw [h6, h8]
  simp only [div_pow, mul_pow, pow_mul']
  field_simp
  linear_combination -(b * b ^ m * 2) * h9

/-- The series `(ℏ/2) / sinh (ℏ/2) = 1 - ℏ²/24 + ⋯`. -/
theorem halfSinhQuotient_coeff :
    coeff 0 halfSinhQuotient = 1 ∧ coeff 1 halfSinhQuotient = 0 ∧
      coeff 2 halfSinhQuotient = -1 / 24 := by
  obtain ⟨h0, h1, h2⟩ := coeff_inv_one_two
    (φ := PowerSeries.mk fun m => if Even m then (1 / 2 : ℚ) ^ m / ((m + 1).factorial : ℚ) else 0)
    (by simp)
  unfold halfSinhQuotient
  refine ⟨by rw [coeff_zero_eq_constantCoeff]; exact h0, ?_, ?_⟩
  · rw [h1, coeff_mk]
    simp
  · rw [h2, coeff_mk, coeff_mk]
    norm_num [Nat.factorial]

/-- The product of `(x/2) / sinh (x/2)` and `2 sinh (x/2)` is `x`. -/
theorem halfSinhQuotient_mul_sinhSeries : halfSinhQuotient * (C 2 * sinhSeries (1 / 2)) = X := by
  have h : C 2 * sinhSeries (1 / 2) = X *
      PowerSeries.mk fun m => if Even m then (1 / 2 : ℚ) ^ m / ((m + 1).factorial : ℚ) else 0 := by
    ext m
    rw [sinhSeries, coeff_C_mul, coeff_C_mul, map_sub, coeff_rescale, coeff_rescale, coeff_exp]
    rcases m with _ | m
    · simp
    rw [coeff_succ_X_mul, coeff_mk]
    split_ifs with hm
    · rw [hm.add_one.neg_pow]
      simp
      ring
    · rw [(Nat.not_even_iff_odd.1 hm).add_one.neg_pow]
      simp
  rw [h, halfSinhQuotient, mul_left_comm, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

/-- The series for the Poincaré sphere, the boundary of the negative `E₈` plumbing, where
`e = 1/30` and the Casson–Walker invariant is `-2`: it begins `1 - 6ℏ + 42ℏ²`. -/
theorem series_poincare :
    coeff 1 (halfSinhQuotient * rescale (-6 : ℚ) (exp ℚ) *
        rescale (539 / 120 : ℚ) (exp ℚ) * gaussianBracket (1 / 30) (sinhRatioSeries ![2, 3, 5])) =
        -6 ∧
      coeff 2 (halfSinhQuotient * rescale (-6 : ℚ) (exp ℚ) *
        rescale (539 / 120 : ℚ) (exp ℚ) * gaussianBracket (1 / 30) (sinhRatioSeries ![2, 3, 5])) =
        42 := by
  obtain ⟨h0, h1, h2⟩ := halfSinhQuotient_coeff
  obtain ⟨g1, g2⟩ := sinhRatioSeries_poincare
  have g0 : coeff 0 (sinhRatioSeries ![2, 3, 5]) = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_sinhRatioSeries _
  constructor <;>
    norm_num [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_rescale, coeff_exp, gaussianBracket,
      h0, h1, h2, g0, g1, g2, Nat.factorial]

end ChernSimons.SeifertGaussianSanity

end
