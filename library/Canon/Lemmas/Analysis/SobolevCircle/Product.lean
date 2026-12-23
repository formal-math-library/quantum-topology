/-
The product estimate for Sobolev energies of functions on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Approximation

/-!
# Products in the Sobolev energy

For `s > 1/2` and `|t| ≤ s` the energy of order `t` of a product is at most a constant times the
energy of order `s` of one factor and that of order `t` of the other: the coefficients of the
product are the convolution of those of the factors.

## Main results

* `SobolevCircle.hasSum_fourierCoeff_mul`: the coefficients of a product.
* `SobolevCircle.exists_energy_mul_le`: the product estimate.
-/

open MeasureTheory AddCircle Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace SobolevCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- A Fourier monomial shifts the coefficients. -/
theorem fourierCoeff_fourier_mul (k : ℤ) (b : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeff (fourier k * b : C(AddCircle T, ℂ)) n = fourierCoeff b (n - k) :=
  integral_congr_ae (Eventually.of_forall fun x => by
    simp only [smul_eq_mul, ContinuousMap.mul_apply, neg_sub, ← mul_assoc, ← fourier_add]
    rw [show -n + k = k - n by ring])

/-- The coefficients of a product are the convolution of those of the factors, when one family is
absolutely summable. -/
theorem hasSum_fourierCoeff_mul {a : C(AddCircle T, ℂ)} (ha : Summable (fourierCoeff a))
    (b : C(AddCircle T, ℂ)) (n : ℤ) :
    HasSum (fun k => fourierCoeff a k * fourierCoeff b (n - k))
      (fourierCoeff (a * b : C(AddCircle T, ℂ)) n) := by
  have h := (hasSum_fourier_series_of_summable ha).mul_right b
  rw [HasSum] at h ⊢
  refine (tendsto_fourierCoeff h n).congr fun S => ?_
  rw [ContinuousMap.coe_sum, fourierCoeff.sum _ _ fun i _ => (map_continuous _)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, ContinuousMap.coe_smul, fourierCoeff.const_smul, smul_eq_mul,
    fourierCoeff_fourier_mul]

/-- **The product estimate.** -/
theorem exists_energy_mul_le {s t : ℝ} (hs : 1 / 2 < s) (ht : |t| ≤ s) :
    ∃ C : ℝ≥0, ∀ a b : C(AddCircle T, ℂ), energy s a ≠ ⊤ →
      energy t (a * b : C(AddCircle T, ℂ)) ≤ C * energy s a * energy t b := by
  obtain ⟨C, hC⟩ := exists_tsum_weight_mul_conv_sq_le hs ht
  refine ⟨C, fun a b ha => le_trans (ENNReal.tsum_le_tsum fun n => ?_)
    (hC (fun k => ‖fourierCoeff a k‖ₑ) fun k => ‖fourierCoeff b k‖ₑ)⟩
  gcongr
  rw [← (hasSum_fourierCoeff_mul (summable_fourierCoeff hs ha) b n).tsum_eq]
  exact enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun k => enorm_mul _ _))

end SobolevCircle
