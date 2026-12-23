/-
The sl(2) weight of an integral homology sphere in degree one and on the theta exponential.
-/
import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Bridge.Proofs.LMO.CassonTerm
import Canon.Lemmas.ChernSimons.SeifertGaussianWeight
import Canon.Lemmas.LieSuper.SlTwoPairing.Evaluation

/-!
# The sl(2) weight of the Århus integral in degree one

For an integral homology sphere the Århus integral is the invariant of Le, Murakami and Ohtsuki,
whose term of degree one is `λ θ / 2` for the Casson invariant `λ`, so its weight has `6 λ` as
coefficient of `ℏ`. This fixes the exponential in the series of a Seifert fibred space.

## Main results

* `ChernSimons.coeff_one_slWeightSeries_two_of_isValue`: the degree one term.
* `ChernSimons.slWeightSeries_two_eq_seifertSeries`: the series from the weight of a star.
* `ChernSimons.coeff_one_slWeightSeries_two_thetaExp`: `12`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

/-- **The degree one term is six times the Casson invariant.** -/
theorem coeff_one_slWeightSeries_two_of_isValue {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam) {z : Jacobi.Space.Completed ℂ}
    (hz : Aarhus.IsValue M z) :
    PowerSeries.coeff 1 (Jacobi.slWeightSeries ℂ 2 z) =
      6 * (lam M.carrier M.orientation hM : ℂ) := by
  have hh : Manifold3.firstHomologyOrder M.carrier = 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
    exact Nat.card_unique
  have hRHS : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
    exact ⟨h1, h2, h3, h4, h5, Finite.of_subsingleton⟩
  obtain ⟨-, ⟨-, k, L, hL, hS, rfl⟩, h⟩ :=
    Aarhus.integral_eq_lmo_of Aarhus.isReducedClosure_of_closesTo M hRHS
  have hd := h z _ hz ⟨k, L, hL, hS, rfl⟩ 1
  rw [hh, Nat.cast_one, inv_one, one_pow, one_smul] at hd
  rw [Jacobi.coeff_slWeightSeries_two, hd, LMO.component_omegaSeries, if_neg one_ne_zero,
    LMO.topPart_omega_one_eq_casson M hM hlam hL hS, map_smul, Jacobi.epsilonWeight_theta,
    smul_eq_mul]
  ring

/-- The linear term of the weight of `exp θ`. -/
theorem coeff_one_slWeightSeries_two_thetaExp :
    PowerSeries.coeff 1 (Jacobi.slWeightSeries ℂ 2 (Aarhus.thetaExp 1)) = 12 := by
  rw [Jacobi.slWeightSeries_two_thetaExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  norm_num

/-- **The series of a Seifert fibred homology sphere**, from the weight of the value of a surgery
on a star with the effective framing `E = -e₀`. -/
theorem slWeightSeries_two_eq_seifertSeries {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam) {z : Jacobi.Space.Completed ℂ}
    (hz : Aarhus.IsValue M z) {n : ℕ} (p : Fin n → ℕ) (e₀ : ℚ) {K : ℂ}
    (hW : Jacobi.slWeightSeries ℂ 2 z =
      (PowerSeries.map (Rat.castHom ℂ) PowerSeries.sinhHalfDivHalf)⁻¹ *
        PowerSeries.rescale K (PowerSeries.exp ℂ) *
          Jacobi.radialMoments (-(e₀ : ℂ))⁻¹ (Jacobi.sinhSqrtSeries ^ 2 *
            Jacobi.sinhSqrtSeries⁻¹ ^ n *
              ∏ i, PowerSeries.rescale ((p i : ℂ) ^ 2)⁻¹ Jacobi.sinhSqrtSeries)) :
    Jacobi.slWeightSeries ℂ 2 z = PowerSeries.map (algebraMap ℚ ℂ) (halfSinhQuotient *
      PowerSeries.rescale (3 * (2 * (lam M.carrier M.orientation hM : ℚ))) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (((n : ℚ) - 2 - ∑ i, ((p i : ℚ) ^ 2)⁻¹) / (4 * e₀)) (PowerSeries.exp ℚ) *
      gaussianBracket e₀ (sinhRatioSeries p)) :=
  eq_map_seifertSeries_of_coeff_one p e₀ _ hW
    (by rw [coeff_one_slWeightSeries_two_of_isValue hM hlam hz]; push_cast; rfl)

end ChernSimons

end
