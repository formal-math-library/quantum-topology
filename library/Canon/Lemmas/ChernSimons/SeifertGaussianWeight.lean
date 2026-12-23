/-
The weight of a star as the series of a Seifert fibred space.
-/
import Canon.Lemmas.ChernSimons.SeifertGaussianSeries
import Canon.Lemmas.LieSuper.SlTwoPairing.SignedWheels

/-!
# From the weight of a star to the Seifert series

The weight of the value of a surgery on a star is `(ℏ/2) / sinh (ℏ/2)` times an exponential times
the radial moments of a product of powers of `sinh √z / √z`. The moments are the formal Gaussian
integral of the ratio of hyperbolic sines, and the exponent is fixed by the coefficient of `ℏ`.

## Main results

* `ChernSimons.map_halfSinhQuotient`, `ChernSimons.map_sinhRatioSeries`.
* `ChernSimons.radialMoments_map`.
* `ChernSimons.eq_map_seifertSeries_of_coeff_one`.
-/

open PowerSeries

noncomputable section

namespace ChernSimons

/-- The two forms of `(ℏ/2) / sinh (ℏ/2)`. -/
theorem map_halfSinhQuotient :
    PowerSeries.map (algebraMap ℚ ℂ) halfSinhQuotient =
      (PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf)⁻¹ := by
  have hD : (PowerSeries.mk fun m : ℕ =>
      if Even m then (1 / 2 : ℚ) ^ m / ((m + 1).factorial : ℚ) else 0) =
        PowerSeries.sinhHalfDivHalf := by
    ext m
    rw [PowerSeries.sinhHalfDivHalf, coeff_mk, coeff_mk, map_sub, coeff_rescale, coeff_rescale,
      coeff_exp, neg_pow]
    rcases Nat.even_or_odd m with hm | hm
    · rw [if_pos hm, hm.add_one.neg_one_pow, pow_succ]
      simp
      ring
    · rw [if_neg (Nat.not_even_iff_odd.2 hm), hm.add_one.neg_one_pow]
      simp
  have h : constantCoeff PowerSeries.sinhHalfDivHalf ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.sinhHalfDivHalf, coeff_mk]
    simp
  rw [halfSinhQuotient, hD, show algebraMap ℚ ℂ = Rat.castHom ℂ from Subsingleton.elim _ _,
    PowerSeries.eq_inv_iff_mul_eq_one, ← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,
    map_ne_zero]
  exact h

/-- The two forms of `sinh √z / √z`. -/
theorem map_sinhSqrtSeries :
    PowerSeries.map (algebraMap ℚ ℂ) sinhSqrtSeries = Jacobi.sinhSqrtSeries := by
  ext m
  simp [sinhSqrtSeries, Jacobi.sinhSqrtSeries]

/-- The ratio of hyperbolic sines with complex coefficients. -/
theorem map_sinhRatioSeries {n : ℕ} (p : Fin n → ℕ) :
    PowerSeries.map (algebraMap ℚ ℂ) (sinhRatioSeries p) =
      Jacobi.sinhSqrtSeries ^ 2 * Jacobi.sinhSqrtSeries⁻¹ ^ n *
        ∏ i, PowerSeries.rescale ((p i : ℂ) ^ 2)⁻¹ Jacobi.sinhSqrtSeries := by
  have hr : ∀ a : ℚ, PowerSeries.map (algebraMap ℚ ℂ) (rescale a sinhSqrtSeries) =
      rescale (a : ℂ) Jacobi.sinhSqrtSeries := fun a => by
    ext m
    rw [← map_sinhSqrtSeries, PowerSeries.coeff_map, coeff_rescale, coeff_rescale,
      PowerSeries.coeff_map, map_mul, map_pow]
    simp
  have hI : PowerSeries.map (algebraMap ℚ ℂ) sinhSqrtSeries⁻¹ = Jacobi.sinhSqrtSeries⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one, ← map_sinhSqrtSeries, ← map_mul,
      PowerSeries.inv_mul_cancel _ (by simp [constantCoeff_sinhSqrtSeries_eq]), map_one]
    rw [Jacobi.constantCoeff_sinhSqrtSeries]
    exact one_ne_zero
  simp only [sinhRatioSeries, map_mul, map_prod, map_pow, hr, hI, map_sinhSqrtSeries]
  push_cast
  ring

/-- **The radial moments at coupling `-1/e`** are the formal Gaussian integral. -/
theorem radialMoments_map (e : ℚ) (G : PowerSeries ℚ) :
    Jacobi.radialMoments (-(e : ℂ))⁻¹ (PowerSeries.map (algebraMap ℚ ℂ) G) =
      PowerSeries.map (algebraMap ℚ ℂ) (gaussianBracket e G) := by
  ext m
  rw [Jacobi.radialMoments, coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_map,
    gaussianBracket, coeff_mk, inv_neg, neg_neg, eq_ratCast, eq_ratCast, div_pow, inv_pow]
  push_cast
  rw [mul_pow]
  field_simp

/-- **The exponent is fixed by the coefficient of `ℏ`.** -/
theorem eq_map_seifertSeries_of_coeff_one {n : ℕ} (p : Fin n → ℕ) (e₀ l : ℚ) {K : ℂ}
    {x : PowerSeries ℂ}
    (hx : x = (PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf)⁻¹ *
      PowerSeries.rescale K (PowerSeries.exp ℂ) *
        Jacobi.radialMoments (-(e₀ : ℂ))⁻¹ (Jacobi.sinhSqrtSeries ^ 2 *
          Jacobi.sinhSqrtSeries⁻¹ ^ n *
            ∏ i, PowerSeries.rescale ((p i : ℂ) ^ 2)⁻¹ Jacobi.sinhSqrtSeries))
    (h1 : PowerSeries.coeff 1 x = 6 * (l : ℂ)) :
    x = PowerSeries.map (algebraMap ℚ ℂ) (halfSinhQuotient *
      PowerSeries.rescale (3 * (2 * l)) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (((n : ℚ) - 2 - ∑ i, ((p i : ℚ) ^ 2)⁻¹) / (4 * e₀)) (PowerSeries.exp ℚ) *
      gaussianBracket e₀ (sinhRatioSeries p)) := by
  set c := ((n : ℚ) - 2 - ∑ i, ((p i : ℚ) ^ 2)⁻¹) / (4 * e₀) with hc
  have hexp : ∀ a : ℚ, PowerSeries.map (algebraMap ℚ ℂ) (rescale a (PowerSeries.exp ℚ)) =
      rescale (a : ℂ) (PowerSeries.exp ℂ) := fun a => by
    ext m
    simp [coeff_rescale, coeff_exp]
  rw [← map_sinhRatioSeries, radialMoments_map, ← map_halfSinhQuotient] at hx
  have hH0 : constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) halfSinhQuotient) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    simp [halfSinhQuotient, constantCoeff_inv]
  have hH1 : coeff 1 (PowerSeries.map (algebraMap ℚ ℂ) halfSinhQuotient) = 0 := by
    set D := (PowerSeries.mk fun m : ℕ =>
      if Even m then (1 / 2 : ℚ) ^ m / ((m + 1).factorial : ℚ) else 0) with hD
    have hD0 : constantCoeff D = 1 := by simp [hD]
    have h := congrArg (coeff 1) (PowerSeries.mul_inv_cancel D (by rw [hD0]; exact one_ne_zero))
    rw [coeff_one_mul, coeff_one, if_neg one_ne_zero, constantCoeff_inv, hD0, inv_one, mul_one,
      mul_one] at h
    rw [PowerSeries.coeff_map, halfSinhQuotient, ← hD]
    simp only [show coeff 1 D = 0 by simp [hD], zero_add] at h
    rw [h, map_zero]
  have hB0 : constantCoeff (PowerSeries.map (algebraMap ℚ ℂ)
      (gaussianBracket e₀ (sinhRatioSeries p))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, gaussianBracket, coeff_mk,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_sinhRatioSeries_eq]
    simp
  have hB1 : coeff 1 (PowerSeries.map (algebraMap ℚ ℂ)
      (gaussianBracket e₀ (sinhRatioSeries p))) = -(c : ℂ) := by
    rw [PowerSeries.coeff_map, gaussianBracket, coeff_mk, coeff_one_sinhRatioSeries, hc,
      eq_ratCast, ← Rat.cast_neg]
    congr 1
    norm_num [Nat.factorial]
    ring
  have hE : ∀ a : ℂ, constantCoeff (rescale a (PowerSeries.exp ℂ)) = 1 ∧
      coeff 1 (rescale a (PowerSeries.exp ℂ)) = a := fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_rescale, coeff_exp]
  have hK : K = (3 * (2 * l) : ℚ) + (c : ℂ) := by
    rw [hx, coeff_one_mul, coeff_one_mul, map_mul, hH0, hH1, hB0, hB1, (hE K).1, (hE K).2] at h1
    push_cast
    linear_combination h1
  rw [hx, hK, map_mul, map_mul, map_mul, hexp, hexp, mul_assoc (PowerSeries.map _ _) (rescale _ _)
    (rescale _ _), PowerSeries.exp_mul_exp_eq_exp_add]

end ChernSimons

end
