/-
Pushing forward the pairing of two states along a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Embedding
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.CancelledBounds
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Scaling
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.States

/-!
# The pushforward of the pairing of two states

The residual fields of a glued manifold are embedded into those of the pieces as the reduced space.
In coordinates this is a symplectic embedding, and the pairing of two states along the seam can be
pushed forward along it.

## Main results

* `FieldTheoryResults.BVBFV.isSymplecticEmbedding_identificationMatrix`
* `FieldTheoryResults.BVBFV.isSeriesSeamPairing_feynmanState_iff`: the pairing of two states.
* `FieldTheoryResults.BVBFV.isSeriesPushforward_identificationMatrix_iff`: its pushforward.
* `FieldTheoryResults.BVBFV.exists_isSeriesPushforward_feynmanState`: existence.
-/

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV ResidualSpace

variable {n : ℕ}

section Symplectic

variable {ι : Type} [Fintype ι] {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}

/-- A matrix is a symplectic embedding if it keeps the pairings of unit vectors. -/
theorem isSymplecticEmbedding_of_units [DecidableEq ι] [DecidableEq ρ']
    {A : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    (h0 : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → A x y = 0)
    (h : ∀ x x', coordinatePairing n deg (A x') (A (!x.1, x.2)) =
      if x' = x then koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg' x.2.2 : ℤ))) else 0) :
    IsSymplecticEmbedding n deg deg' A := by
  refine ⟨h0, fun v w => ?_⟩
  let p : Bool × ι × ρ → (Bool × ι × ρ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  let B := ∑ i : ι, ∑ r : ρ, koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg r : ℤ))) •
    ((p (false, i, r)).smulRight (p (true, i, r)) + (p (true, i, r)).smulRight (p (false, i, r)))
  have hB : ∀ v w, B v w = coordinatePairing n deg v w := fun v w => by
    simp [B, p, coordinatePairing, LinearMap.sum_apply, mul_add]
  let σ : Bool × ι × ρ' ≃ Bool × ι × ρ' := Bool.involutive_not.toPerm.prodCongr (Equiv.refl _)
  calc coordinatePairing n deg (∑ x, v x • A x) (∑ x, w x • A x)
      = ∑ y, ∑ x, w y * (v x * B (A x) (A y)) := by
        rw [← hB]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
    _ = ∑ y, ∑ x, w (σ y) * (v x * B (A x) (A (σ y))) :=
        (σ.sum_comp fun y => ∑ x, w y * (v x * B (A x) (A y))).symm
    _ = ∑ y, w (σ y) * (v y * koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg' y.2.2 : ℤ)))) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hy : ∀ x, B (A x) (A (σ y)) = _ := fun x => (hB _ _).trans (h y x)
        simp only [hy, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ = coordinatePairing n deg' v w := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, coordinatePairing, Fintype.sum_prod_type,
          Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        show w (false, i, r) * _ + w (true, i, r) * _ = _
        ring

end Symplectic

variable {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {gf : GaugeFixing M}
  {c₂ : ResidualBases gf₂} {c₁ : ResidualBases gf₁} {c : ResidualBases gf} {ι : Type} [Fintype ι]

section Embedding

variable {Φ : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g} (hΦ : IsReducedEmbedding G Φ)

include hΦ

/-- **The reduced space is a symplectic subspace** in coordinates. -/
theorem isSymplecticEmbedding_identificationMatrix :
    IsSymplecticEmbedding n (Sum.elim (ofBases c₂).deg (ofBases c₁).deg) (ofBases c).deg
      (identificationMatrix c₂ c₁ c ι Φ) := by
  classical
  have hb := fun P : PolarisedManifold n => isResidualPairing_residualPairing P
  have hΦ' := hΦ.isCompatibleIdentification (hb M₂) (hb M₁) (hb M)
  refine isSymplecticEmbedding_of_units (fun x y h => ?_)
    (coordinatePairing_identificationMatrix G (hb M₂) (hb M₁) (hb M) hΦ')
  refine (congrFun (identificationMatrix_eq (c := c) (hb M₂) (hb M₁) hΦ' x) y).trans ?_
  exact componentCoordinates_eq_zero (hb M₂) (hb M₁) _ _ y
    (by rw [← c.coordinateVector_degree x.2.1]; exact h)

/-- **The pushforward to the reduced space is a fibre integral.** -/
theorem isSeriesPushforward_identificationMatrix_iff
    {L : Submodule ℝ (Bool × ι × ((ofBases c₂).Res ⊕ (ofBases c₁).Res) → ℝ)}
    {F : List (gluedVariables c₂ c₁ G ι).Point → StateRing}
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing} :
    IsSeriesPushforward n M.aPart (Sum.elim (ofBases c₂).deg (ofBases c₁).deg) (ofBases c).deg
        (identificationMatrix c₂ c₁ c ι Φ) L F Ψ ↔
      F ∈ formalFunctions (gluedVariables c₂ c₁ G ι) StateRing ∧ ∃ Ψ₀ z e,
        IsFibreIntegral n M.aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg) c.gaugeData.deg
          (identificationMatrix c₂ c₁ c ι Φ) L F Ψ₀ (HahnSeries.single e z) ∧
        Ψ = constantCoefficient z e • Ψ₀ :=
  isSeriesPushforward_iff.trans (and_congr_right fun _ =>
    and_iff_right (isSymplecticEmbedding_identificationMatrix hΦ))

end Embedding

variable {V₂ : Interaction n M₂.M ι} {V₁ : Interaction n M₁.M ι} {z₂ z₁ : ℂ} {e₂ e₁ : ℤ}

/-- **The pairing of two states along the seam** is the sum over the divisions of the variables. -/
theorem isSeriesSeamPairing_feynmanState_iff (hz₂ : z₂ ≠ 0) (hz₁ : z₁ ≠ 0)
    {F : List (gluedVariables c₂ c₁ G ι).Point → StateRing} :
    IsSeriesSeamPairing (deg₂ := (ofBases c₂).deg) (deg₁ := (ofBases c₁).deg) G
      (constantCoefficient z₂ e₂ •
        feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
      (constantCoefficient z₁ e₁ •
        feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) F ↔
    IsCompositeSeamPairing G
      (constantCoefficient z₂ e₂ •
        feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
      (constantCoefficient z₁ e₁ •
        feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) F :=
  isSeriesSeamPairing_iff
    (seamContractible_smul G (seamContractible_feynmanState G c₂ c₁ V₂ V₁) hz₂ hz₁ e₂ e₁)
    (Submodule.smul_mem _ _ (feynmanState_mem_formalFunctionals (ofBases c₂).deg_le
      (feynmanStateConverges (ofBases c₂) V₂)))
    (Submodule.smul_mem _ _ (feynmanState_mem_formalFunctionals (ofBases c₁).deg_le
      (feynmanStateConverges (ofBases c₁) V₁)))

/-- **The pairing of two states along the seam can be pushed forward** to the reduced space, over
every Lagrangian `L` of its orthogonal on which the form of the seam is nondegenerate. -/
theorem _root_.Supplements.exists_isSeriesPushforward_of_isLagrangianIn (hn : n ≠ 0)
    (hz₂ : z₂ ≠ 0) (hz₁ : z₁ ≠ 0) {Φ : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g}
    (hΦ : IsReducedEmbedding G Φ) {L : ∀ g, Submodule ℝ (PairResidual M₂ M₁ g)}
    (hL : IsLagrangianIn (pairForm (residualPairing M₂) (residualPairing M₁)) L
      (orthogonal (pairForm (residualPairing M₂) (residualPairing M₁)) fun g =>
        LinearMap.range (Φ g)))
    (hLnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G gf₂ gf₁ g h v w = 0) → v = 0) :
    ∃ F, ∃ Ψ : List (c.gaugeData.variables ι).Point → StateRing,
      IsSeriesSeamPairing (deg₂ := (ofBases c₂).deg) (deg₁ := (ofBases c₁).deg) G
        (constantCoefficient z₂ e₂ •
          feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
        (constantCoefficient z₁ e₁ •
          feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) F ∧
      IsSeriesPushforward n M.aPart (Sum.elim (ofBases c₂).deg (ofBases c₁).deg) (ofBases c).deg
        (identificationMatrix c₂ c₁ c ι Φ) (⨆ (i : ι) (g : ℤ), (L g).map
          (componentCoordinates (residualPairing M₂) (residualPairing M₁) i g)) F Ψ := by
  classical
  have hb := fun P : PolarisedManifold n => isResidualPairing_residualPairing P
  obtain ⟨w, hw, hwc⟩ := exists_isBiformal_contraction G
    (seamContractible_feynmanState G c₂ c₁ V₂ V₁)
    (feynmanState_mem_formalFunctionals (ofBases c₂).deg_le
      (feynmanStateConverges (ofBases c₂) V₂))
    (feynmanState_mem_formalFunctionals (ofBases c₁).deg_le
      (feynmanStateConverges (ofBases c₁) V₁))
  obtain ⟨htwo, hlong⟩ := hasCancelledBounds_of_staysInFamily (staysInFamily hn G c₂ c₁ V₂ V₁) hwc
  obtain ⟨F, hF⟩ := exists_isCompositeSeamPairing_of_contraction G w hw hwc
  obtain ⟨R, hR, hFR, hR₂, hRb⟩ := exists_factor_of_stripped G c₂ c₁ hw hwc htwo hlong hF
  obtain ⟨Ψ₀, κ, hint⟩ := Supplements.exists_isFibreIntegral_of_isLagrangianIn G c₂ c₁ c (hb M₂)
    (hb M₁) (hb M) (hΦ.isCompatibleIdentification (hb M₂) (hb M₁) (hb M)) hL hLnd hR hFR hR₂ hRb
  obtain ⟨q, hq⟩ : ∃ q, constantCoefficient z₂ e₂ * constantCoefficient z₁ e₁ =
      (PowerSeries.C q : StateRing) := ⟨_, (map_mul _ _ _).symm⟩
  have hF' := isCompositeSeamPairing_smul G hF z₂ z₁ e₂ e₁
  rw [hq] at hF'
  obtain ⟨e, z, rfl⟩ : ∃ e z, κ = HahnSeries.single e z := by
    obtain ⟨m, de, e', f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hint
    exact ⟨_, _, rfl⟩
  exact ⟨_, _, (isSeriesSeamPairing_feynmanState_iff hz₂ hz₁).2 hF',
    (isSeriesPushforward_identificationMatrix_iff hΦ).2 ⟨hF'.1, _, z, e, hint.smul q, rfl⟩⟩

/-- **The pairing of two states along the seam can be pushed forward** to the reduced space. -/
theorem exists_isSeriesPushforward_feynmanState (hn : n ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁ : z₁ ≠ 0)
    {Φ : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g} (hΦ : IsReducedEmbedding G Φ) :
    ∃ F L, ∃ Ψ : List (c.gaugeData.variables ι).Point → StateRing,
      IsSeriesSeamPairing (deg₂ := (ofBases c₂).deg) (deg₁ := (ofBases c₁).deg) G
        (constantCoefficient z₂ e₂ •
          feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
        (constantCoefficient z₁ e₁ •
          feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) F ∧
      IsSeriesPushforward n M.aPart (Sum.elim (ofBases c₂).deg (ofBases c₁).deg) (ofBases c).deg
        (identificationMatrix c₂ c₁ c ι Φ) L F Ψ := by
  have hb := fun P : PolarisedManifold n => isResidualPairing_residualPairing P
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential (hb M₂) (hb M₁) gf₂ gf₁
  obtain ⟨L, hL, hLnd⟩ := G.exists_seamLagrangian gf₂ gf₁ (hb M₂) (hb M₁) (hb M) hD
    (hΦ.isCompatibleIdentification (hb M₂) (hb M₁) (hb M))
  obtain ⟨F, Ψ, h⟩ := Supplements.exists_isSeriesPushforward_of_isLagrangianIn (c := c) (V₂ := V₂)
    (V₁ := V₁) (e₂ := e₂) (e₁ := e₁) hn hz₂ hz₁ hΦ hL hLnd
  exact ⟨F, _, Ψ, h⟩

end FieldTheoryResults.BVBFV
