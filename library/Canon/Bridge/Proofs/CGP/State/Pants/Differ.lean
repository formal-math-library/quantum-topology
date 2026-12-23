import Canon.Bridge.Proofs.CGP.State.Reflect.Turnable
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SubstitutionBeside

/-!
# Cobordisms that differ in one cube

The laws of pants come from cobordisms that differ in one cube, where they show two sliced diagrams.
The difference, without the values of the diagrams, is what passes to reflected cobordisms; with
the values it makes them act proportionally.

## Main definitions

* `Canon.DecoratedCobordism.DifferInCube`: two cobordisms differ in one cube as two diagrams.

## Main results

* `Canon.DecoratedCobordism.DifferInCube.actsAs`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism
open Skein (ShowsInCube IsPositiveEmbedding SpacePicture IsTurnable closedBox)

variable {r : ℕ} [r.AtLeastTwo]

/-- Two decorated cobordisms differ in one cube as two sliced diagrams: they are diffeomorphic to
two with adapted collars that vary one another in a cube where they show turnable drawings of the
diagrams, one of whose ends is projective. -/
def DecoratedCobordism.DifferInCube {S T : DecoratedSurface r}
    {s t : List (TangleEnd (UnrolledWeightModule r))} (K₀ K₁ : DecoratedCobordism S T)
    (d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t) :
    Prop :=
  ∃ (M₀ M₁ : DecoratedCobordism S T)
    (ψ : M₁.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier)
    (φ : EuclideanSpace ℝ (Fin 3) → M₀.Carrier) (δ : ℝ) (x : Fin s.length → ℝ)
    (x' : Fin t.length → ℝ)
    (P₀ P₁ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))),
    (IsPositiveEmbedding M₀.bordism.orientation φ ∧ M₀.IsVariation M₁ ψ (φ '' closedBox) ∧
      ShowsInCube φ M₀.graph d₀ δ x x' P₀ ∧ ShowsInCube (ψ.symm ∘ φ) M₁.graph d₁ δ x x' P₁) ∧
    (IsTurnable (P₀.restrict closedBox) ∧ IsTurnable (P₁.restrict closedBox)) ∧
    0 < δ ∧ (∃ e ∈ s ++ t, Projective e.1) ∧
    (M₀.HasAdaptedCollar ∧ M₀.HasAdaptedInCollar) ∧
    (M₁.HasAdaptedCollar ∧ M₁.HasAdaptedInCollar) ∧
    K₀.IsDiffeomorphic M₀ ∧ K₁.IsDiffeomorphic M₁

/-- Cobordisms that differ in one cube act as the diagrams evaluate. -/
theorem DecoratedCobordism.DifferInCube.actsAs (hr : ¬ 4 ∣ r) {P : StatePairing r}
    (hP : IsStatePairing P) {S T : DecoratedSurface r} {K₀ K₁ : DecoratedCobordism S T}
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    (h : K₀.DifferInCube K₁ d₀ d₁) {c : ℂ}
    (hd : d₀.eval id (fun _ _ f ↦ f) = c • d₁.eval id (fun _ _ f ↦ f)) :
    ActsAs P c K₀ K₁ := fun _ _ _ _ hX hX' ↦ by
  obtain ⟨M₀, M₁, ψ, φ, δ, x, x', P₀, P₁, ⟨hφ, hvar, h₀, h₁⟩, -, hδ, hp, hM₀, hM₁, hK₀, hK₁⟩ := h
  exact hP.vector_eq_smul_of_showsInCube hr hφ hvar h₀ h₁ hδ hp hd hM₀.1 hM₀.2 hM₁.1 hM₁.2 hK₀
    hK₁ hX hX'

end Canon

end
