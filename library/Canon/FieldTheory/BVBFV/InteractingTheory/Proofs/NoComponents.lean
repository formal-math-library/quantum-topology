/-
The seam clause of gluing without field components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.NoComponents

/-!
# Gluing without field components

Without components the glued state of normalised states is the normalised state, so it is
equivalent to it as soon as a normalised state is equivalent to itself.

## Main results

* `QuantisationTheory.BVBFV.areEquivalentUpToSign_glued_of_isEmpty`
* `QuantisationTheory.BVBFV.isEmpty_monomial_bf`, `isEmpty_monomial_splitChernSimons`
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {A B C : PolarisedManifold n} {ι : Type} [IsEmpty ι] [Fintype ι]
  {V₁ : Interaction n A.M ι} {V₂ : Interaction n B.M ι} {V : Interaction n C.M ι}

/-- **The seam clause without components**: the glued state of normalised states of any gauge
fixings of the pieces is equivalent to the normalised state. -/
theorem areEquivalentUpToSign_glued_of_isEmpty [IsEmpty V₁.Monomial] [IsEmpty V₂.Monomial]
    [IsEmpty V.Monomial] (G : BoundaryGluing A B C) {g₁ g₁' : GaugeFixing A}
    {g₂ g₂' : GaugeFixing B} {g g' : GaugeFixing C} {c₁ : ResidualBases g₁}
    {c₁' : ResidualBases g₁'} {c₂ : ResidualBases g₂} {c₂' : ResidualBases g₂'}
    {c : ResidualBases g} {Z : Set StateRing}
    {Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {Ψ Φ : List (c.gaugeData.variables ι).Point → StateRing}
    (hrefl : AreEquivalentUpToSign c g' V Z Ψ Ψ)
    (h₁ : IsNormalisedFeynmanState V₁ c₁ c₁' Ψ₁) (h₂ : IsNormalisedFeynmanState V₂ c₂ c₂' Ψ₂)
    (h : IsNormalisedFeynmanState V c c Ψ) (hΦ : IsGluedFeynmanState G c₁ c₂ c Ψ₁ Ψ₂ Φ) :
    AreEquivalentUpToSign c g' V Z Ψ Φ := by
  rwa [eq_of_isGluedFeynmanState_of_isEmpty G h₁ h₂ h hΦ]

/-- BF theory without components has no monomials. -/
theorem isEmpty_monomial_bf {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {𝔤 : Type}
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤) :
    IsEmpty (Interaction.bf n M b).Monomial :=
  inferInstanceAs (IsEmpty (ι × ι × ι))

/-- Split Chern–Simons theory without components has no monomials. -/
theorem isEmpty_monomial_splitChernSimons {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] {𝔤 : Type}
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) :
    IsEmpty (Interaction.splitChernSimons M B e).Monomial :=
  inferInstanceAs (IsEmpty ((ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)))

end QuantisationTheory.BVBFV

end
