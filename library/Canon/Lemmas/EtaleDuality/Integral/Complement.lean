import Canon.Lemmas.EtaleDuality.Engine.DirectSums
import Canon.Lemmas.EtaleDuality.Integral.Constructible
import Canon.Lemmas.EtaleDuality.PushComp

/-!
# Complexes that are known outside a closed subscheme that is finite over the base

Let `f : P ⟶ Y` be a morphism of schemes, and let `i : Z ⟶ P` be a closed subscheme that is finite
over `Y`, with the open complement `j`. The direct image along `f` and the restriction to the
complement together detect whether a complex on `P` is zero, and whether it is constructible.

## Main results

* `EtaleDuality.EtaleComplex.isZero_of_push_of_pull`,
  `EtaleDuality.EtaleComplex.isConstructible_of_push_of_pull`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {P U Y Z : Scheme.{u}} {f : P ⟶ Y} {i : Z ⟶ P}
  [IsClosedImmersion i] [IsFinite (i ≫ f)] {j : U ⟶ P} [IsOpenImmersion j]
  (h : IsCompl (Set.range i) (Set.range j)) {K : EtaleComplex κ P}

include h

/-- A complex is zero if its direct image to the base and its restriction to the complement of a
closed subscheme that is finite over the base are zero. -/
theorem isZero_of_push_of_pull (h₁ : IsZero ((push κ f).obj K)) (h₂ : IsZero ((pull κ j).obj K)) :
    IsZero K := by
  have := (isRecollement κ h).isIso_unit_app h₂
  let e := asIso ((pullPushAdj κ i).unit.app K)
  exact ((push κ i).map_isZero (isZero_of_push (i ≫ f)
    ((h₁.of_iso ((push κ f).mapIso e.symm)).of_iso ((pushComp rfl).symm.app _)))).of_iso e

/-- A complex is constructible if its direct image to the base and its restriction to the complement
of a closed subscheme that is finite over the base are constructible, as long as direct images of
constructible complexes to the base are constructible. -/
theorem isConstructible_of_push_of_pull [Finite κ] [IsLocallyNoetherian P]
    (hf : ∀ L : EtaleComplex κ P, IsConstructible L → IsConstructible ((push κ f).obj L))
    (h₁ : IsConstructible ((push κ f).obj K)) (h₂ : IsConstructible ((pull κ j).obj K)) :
    IsConstructible K := by
  obtain ⟨δ, hT⟩ := exists_triangle_shriek κ h K
  let C (X : Scheme.{u}) : ObjectProperty (EtaleComplex κ X) := IsConstructible
  have h₃ : C P ((shriek κ j).obj ((pull κ j).obj K)) := h₂.shriek j
  have h₄ : C Y ((push κ f).obj ((push κ i).obj ((pull κ i).obj K))) :=
    (C Y).ext_of_isTriangulatedClosed₃ _ ((push κ f).map_distinguished _ hT) (hf _ h₃) h₁
  exact (C P).ext_of_isTriangulatedClosed₂ _ hT h₃ (IsConstructible.push i
    (isConstructible_of_push (i ≫ f) ((C Y).prop_of_iso ((pushComp rfl).app _) h₄)))

end EtaleDuality.EtaleComplex
