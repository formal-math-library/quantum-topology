import Canon.Lemmas.Bicategory.PrintedUnitAxiom

/-!
# Monoidal transformations with the printed axioms

The third axiom of a monoidal transformation is stated for right unitors `A ⊗ I ⟶ A`. In the source
it is printed for right unitors `a ⟶ a ⊗ 1`. Both give the same monoidal transformations.

## Main results

* `CategoryTheory.Bicategory.existsUnique_monoidalTransformation_iff`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} {H₁ H₂ : MonoidalHomomorphism MB MB'}

/-- **Monoidal transformations**: a transformation `θ` with the cells `Π` and `M` is a monoidal
transformation if and only if it satisfies the three axioms that the source prints. -/
theorem existsUnique_monoidalTransformation_iff
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData) :
    (∃! τ : MonoidalTransformation H₁ H₂, τ.toMonoidalTransformationData = θ) ↔
      θ.MBTA1 ∧ θ.MBTA2 ∧ ∀ A, θ.mbta3aPrinted A = θ.mbta3bPrinted A := by
  constructor
  · rintro ⟨τ, rfl, -⟩
    exact ⟨τ.mbta1, τ.mbta2, fun A ↦ (τ.toMonoidalTransformationData.mbta3_iff_printed A).1
      (τ.mbta3 A)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨.ofData θ ⟨h₁, h₂, fun A ↦ (θ.mbta3_iff_printed A).2 (h₃ A)⟩, rfl, ?_⟩
    rintro τ rfl
    rfl

end CategoryTheory.Bicategory

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
