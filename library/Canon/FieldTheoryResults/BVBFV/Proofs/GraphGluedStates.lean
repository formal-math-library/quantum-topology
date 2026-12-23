/-
Glued states as sums over graphs.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SeamGluing
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamConstant
import Canon.Lemmas.FieldTheoryResults.BVBFV.CohomologicalPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedSeries

/-!
# Glued states as sums over graphs

A glued state is obtained from the states of two pieces by pushforward to cohomological residual
fields, pairing along the seam and a second pushforward.  Over a Lagrangian subspace that is the
same for every component, the first pushforward is the sum over graphs of a gauge fixing, times the
torsion factor.  So a glued state comes from the sums over graphs of gauge fixings of the pieces.

## Main definitions

* `StatementNotions.BVBFV.IsGraphGluedState`

## Main results

* `StatementNotions.BVBFV.isGraphGluedState_of_isGluedState`
* `StatementNotions.BVBFV.exists_isGluedState`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Gluing

variable {n : ℕ} {A B C : PolarisedManifold n} (G : BoundaryGluing A B C) {ι : Type} [Fintype ι]
  (V : ∀ P : PolarisedManifold n, Interaction n P.M ι) (W₁ : ResidualSpace A)
  (W₂ : ResidualSpace B) {g : GaugeFixing C} (c : ResidualBases g)

/-- **A glued state of sums over graphs**: the number `κ` times the value at one of a pushforward of
the pairing of the sums over graphs of two gauge fixings, whose propagators are those of the spaces
`W₁` and `W₂` up to smooth forms. -/
def IsGraphGluedState (κ : LaurentSeries ℂ)
    (φ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ (g₁ : GaugeFixing A) (g₂ : GaugeFixing B) (d₁ : ResidualBases g₁) (d₂ : ResidualBases g₂)
    (F : List (gluedVariables d₁ d₂ G ι).Point → StateRing)
    (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing)
    (f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ),
    (∃ γ : A.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      g₁.propagator = W₁.propagator + γ) ∧
    (∃ γ : B.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      g₂.propagator = W₂.propagator + γ) ∧
    IsCompositeSeamPairing G
      (feynmanState (V A) d₁.gaugeData A.orientation A.boundaryOrientation)
      (feynmanState (V B) d₂.gaugeData B.orientation B.boundaryOrientation) F ∧
    IsResidualPushforward G d₁ d₂ c F Ψ₀ ∧
    (∃ (M : Bool × ι × c.gaugeData.Res → Bool × ι × (d₁.gaugeData.Res ⊕ d₂.gaugeData.Res) → ℝ)
      (κ₀ : LaurentSeries ℂ), ∃ L, IsFibreIntegral n C.aPart
        (Sum.elim d₁.gaugeData.deg d₂.gaugeData.deg) c.gaugeData.deg M L F Ψ₀ κ₀) ∧
    IsValueAtOne Ψ₀ f ∧ φ = κ • f

variable {G V W₁ W₂ c}

/-- **A glued series of two sums over graphs with their torsion factors** is the torsion factor of
the whole times a pushforward of the pairing of the sums. -/
theorem exists_pairing_of_isGluedSeries (hn : n ≠ 0) {V₁ : Interaction n A.M ι}
    {V₂ : Interaction n B.M ι} {g₁ : GaugeFixing A} {g₂ : GaugeFixing B} {d₁ : ResidualBases g₁}
    {d₂ : ResidualBases g₂} {z₁ z₂ : ℂ} {e₁ e₂ : ℤ}
    (h₁ : FieldTheoryResults.BVBFV.IsTorsionFactor d₁ (Fintype.card ι) (HahnSeries.single e₁ z₁))
    (h₂ : FieldTheoryResults.BVBFV.IsTorsionFactor d₂ (Fintype.card ι) (HahnSeries.single e₂ z₂))
    {z : ℂ} {e : ℤ} (hκ : FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z))
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing} (h : IsGluedSeries G d₁ d₂ c
      (constantCoefficient z₁ e₁ • feynmanState V₁ d₁.gaugeData A.orientation A.boundaryOrientation)
      (constantCoefficient z₂ e₂ • feynmanState V₂ d₂.gaugeData B.orientation B.boundaryOrientation)
      Ψ) :
    ∃ (F : List (gluedVariables d₁ d₂ G ι).Point → StateRing)
      (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing),
      IsCompositeSeamPairing G
        (feynmanState V₁ d₁.gaugeData A.orientation A.boundaryOrientation)
        (feynmanState V₂ d₂.gaugeData B.orientation B.boundaryOrientation) F ∧
      IsResidualPushforward G d₁ d₂ c F Ψ₀ ∧
      (∃ (M : Bool × ι × c.gaugeData.Res → Bool × ι × (d₁.gaugeData.Res ⊕ d₂.gaugeData.Res) → ℝ)
        (κ₀ : LaurentSeries ℂ), ∃ L, IsFibreIntegral n C.aPart
          (Sum.elim d₁.gaugeData.deg d₂.gaugeData.deg) c.gaugeData.deg M L F Ψ₀ κ₀) ∧
      Ψ = constantCoefficient z e • Ψ₀ := by
  have hz₁ : z₁ ≠ 0 := ne_zero_of_isTorsionFactor_single h₁
  have hz₂ : z₂ ≠ 0 := ne_zero_of_isTorsionFactor_single h₂
  obtain ⟨Θ, F, Ψ₀, e₀, z₀, hΘ, hF, ⟨L, hI⟩, rfl⟩ :=
    exists_isFibreIntegral_of_isGluedSeries hz₁ hz₂ h
  have hb := fun P : PolarisedManifold n => isResidualPairing_residualPairing P
  have hF' := isCompositeSeamPairing_smul G hF z₁⁻¹ z₂⁻¹ (-e₁) (-e₂)
  have hI' := hI.smul (hbarMonomial z₁⁻¹ (-e₁) * hbarMonomial z₂⁻¹ (-e₂))
  rw [map_mul] at hI'
  rw [smul_smul, GluedState.constantCoefficient_inv_mul hz₁, one_smul, smul_smul,
    GluedState.constantCoefficient_inv_mul hz₂, one_smul] at hF'
  refine ⟨_, _, hF', isResidualPushforward_of_fibreIntegral G _ _ c (hb A) (hb B) (hb C) hΘ
    ⟨L, hI'⟩, ⟨_, _, L, hI'⟩, ?_⟩
  have hm := torsionFactor_mul_of_seamPairing hn (hb A) (hb B) (hb C) hΘ hF' ⟨L, hI'⟩ h₁ h₂ hκ
  rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single,
    single_eq_single_iff (ne_zero_of_isTorsionFactor_single hκ)] at hm
  obtain ⟨rfl, rfl⟩ := hm
  show _ = constantCoefficient (z₁ * z₂ * z₀) (e₁ + e₂ + e₀) •
    (constantCoefficient z₁⁻¹ (-e₁) * constantCoefficient z₂⁻¹ (-e₂)) • Ψ₀
  rw [smul_smul]
  congr 1
  simp only [constantCoefficient, ← map_mul, hbarMonomial_mul]
  congr 2
  · field_simp
  · ring

/-- A glued series in the bases of other gauge fixings. -/
theorem isGluedSeries_transported_iff {gf₁ g₁ : GaugeFixing A} {gf₂ g₂ : GaugeFixing B}
    {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
    {Φ₁ : List ((ResidualSpace.ofBases c₁).fields ι).Point → StateRing}
    {Φ₂ : List ((ResidualSpace.ofBases c₂).fields ι).Point → StateRing}
    {Φ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing} :
    IsGluedSeries G c₁ c₂ c Φ₁ Φ₂ Φ ↔
      IsGluedSeries G (transportedBases c₁ g₁) (transportedBases c₂ g₂) c Φ₁ Φ₂ Φ := by
  have hM : ∀ Θ, componentMatrix ι (reductionMatrix c₁ c₂ c Θ) = componentMatrix ι
      (reductionMatrix (transportedBases c₁ g₁) (transportedBases c₂ g₂) c Θ) := fun Θ => by
    rw [componentMatrix_reductionMatrix, componentMatrix_reductionMatrix]
    funext x y
    rcases x with ⟨_ | _, i, p, j⟩ <;> rcases y with ⟨_ | _, i', ⟨p', j'⟩ | ⟨p', j'⟩⟩ <;> rfl
  refine exists_congr fun Θ => exists_congr fun F => ?_
  rw [hM]
  exact Iff.rfl

variable [hd : DecidableEq ι] {V : ∀ P : PolarisedManifold n, BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **Every glued state** is one of sums over graphs. -/
theorem isGraphGluedState_of_isGluedState (hn : n ≠ 0)
    (hV : ∀ P, (V P).toInteraction.IsUnimodular)
    {φ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsGluedState G c (V A) (V B) W₁ W₂ φ)
    {κ : LaurentSeries ℂ} (hκ : (ResidualSpace.ofBases c).IsTorsionFactor ι κ) :
    IsGraphGluedState G (fun P => (V P).toInteraction) W₁ W₂ c κ φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨gf₁, gf₂, c₁, c₂, R₁, R₂, K₁, K₂, Ψ₁, Ψ₂, Φ₁, Φ₂, Φ, hΨ₁, hΦ₁, hΨ₂, hΦ₂, hG, hφ⟩ := h
  obtain ⟨f₁, z₁, e₁, hf₁, ht₁, rfl⟩ := exists_feynmanState_of_isPushforward (hV A) hΨ₁ hΦ₁
  obtain ⟨f₂, z₂, e₂, hf₂, ht₂, rfl⟩ := exists_feynmanState_of_isPushforward (hV B) hΨ₂ hΦ₂
  obtain ⟨e, z, hz, rfl⟩ := Supplements.ResidualTorsion.exists_eq_single hκ
  obtain ⟨F, Ψ₀, hF, hP, hI, rfl⟩ := exists_pairing_of_isGluedSeries (d₁ := transportedBases c₁ f₁)
    (d₂ := transportedBases c₂ f₂) hn ht₁ ht₂ ((isTorsionFactor_ofBases_iff (c := c) ι).1 hκ)
    (isGluedSeries_transported_iff.1 hG)
  have hf := hφ.monomial_smul z⁻¹ (-e)
  erw [monomial_smul_cancel hz] at hf
  refine ⟨f₁, f₂, transportedBases c₁ f₁, transportedBases c₂ f₂, F, Ψ₀, _, hf₁, hf₂, hF, hP, hI,
    hf, funext fun l => ?_⟩
  show φ l = HahnSeries.single e z * (HahnSeries.single (-e) z⁻¹ * φ l)
  rw [← mul_assoc, HahnSeries.single_mul_single, mul_inv_cancel₀ hz, add_neg_cancel,
    HahnSeries.single_zero_one, one_mul]

/-- **Any two spaces of residual fields have a glued state.** -/
theorem exists_isGluedState (hn : n ≠ 0) (hV : ∀ P, (V P).toInteraction.IsUnimodular)
    (h3 : ∀ P t, 3 ≤ (V P).toInteraction.arity t) (W₁ : ResidualSpace A) (W₂ : ResidualSpace B)
    (c : ResidualBases g) : ∃ φ, IsGluedState G c (V A) (V B) W₁ W₂ φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨g₁⟩ := nonempty_gaugeFixing A
  obtain ⟨c₁⟩ := nonempty_residualBases g₁
  obtain ⟨g₂⟩ := nonempty_gaugeFixing B
  obtain ⟨c₂⟩ := nonempty_residualBases g₂
  obtain ⟨κ₁, hκ₁⟩ := exists_isTorsionFactor
    (fun _ b => exists_isRelativeTorsion_of_bases b) W₁ g₁ ι
  obtain ⟨κ₂, hκ₂⟩ := exists_isTorsionFactor
    (fun _ b => exists_isRelativeTorsion_of_bases b) W₂ g₂ ι
  obtain ⟨R₁, K₁, Ψ₁, Φ₁, hΨ₁, hΦ₁⟩ := exists_isPushforward_componentSubspace (hV A) hκ₁ c₁
  obtain ⟨R₂, K₂, Ψ₂, Φ₂, hΨ₂, hΦ₂⟩ := exists_isPushforward_componentSubspace (hV B) hκ₂ c₂
  obtain ⟨f₁, z₁, e₁, -, ht₁, rfl⟩ := exists_feynmanState_of_isPushforward (hV A) hΨ₁ hΦ₁
  obtain ⟨f₂, z₂, e₂, -, ht₂, rfl⟩ := exists_feynmanState_of_isPushforward (hV B) hΨ₂ hΦ₂
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor (fun _ b => exists_isRelativeTorsion_of_bases b)
    (ResidualSpace.ofBases c) g ι
  obtain ⟨e, z, hz, rfl⟩ := Supplements.ResidualTorsion.exists_eq_single hκ
  obtain ⟨Φ, hΦ⟩ := exists_isGluedSeries (G := G) (c := c) (c₂ := transportedBases c₁ f₁)
    (c₁ := transportedBases c₂ f₂) (V₂ := (V A).toInteraction) (V₁ := (V B).toInteraction)
    (e₂ := e₁) (e₁ := e₂) hn (ne_zero_of_isTorsionFactor_single ht₁)
    (ne_zero_of_isTorsionFactor_single ht₂)
  obtain ⟨F, Ψ₀, hF, -, ⟨M, κ₀, hI⟩, rfl⟩ := exists_pairing_of_isGluedSeries
    (d₁ := transportedBases c₁ f₁) (d₂ := transportedBases c₂ f₂) hn ht₁ ht₂
    ((isTorsionFactor_ofBases_iff (c := c) ι).1 hκ) hΦ
  obtain ⟨f, hf⟩ := exists_isValueAtOne (hasWeightBound_of_isFibreIntegral
    (hasWeightBound_of_isCompositeSeamPairing G (seamContractible_feynmanState G _ _ _ _)
      (hasWeightBound_feynmanState A.orientation A.boundaryOrientation (h3 A))
      (hasWeightBound_feynmanState B.orientation B.boundaryOrientation (h3 B)) hF) hI)
  exact ⟨_, g₁, g₂, c₁, c₂, R₁, R₂, K₁, K₂, Ψ₁, Ψ₂, _, _, _, hΨ₁, hΦ₁, hΨ₂, hΦ₂,
    isGluedSeries_transported_iff.2 hΦ, hf.monomial_smul z e⟩

end Gluing

end StatementNotions.BVBFV
