/-
Functors that restrict to equivalences of full subcategories.
-/
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Restricted equivalences

A functor that is bijective on the morphisms between the objects of a class restricts to an
equivalence of this class with the class of the objects that it reaches. An adjoint functor is
bijective on the morphisms from an object with invertible counit, or to one with invertible unit.

## Main results

* `CategoryTheory.ObjectProperty.isEquivalence_lift`
* `CategoryTheory.Adjunction.map_bijective_of_isIso_counit`
* `CategoryTheory.Adjunction.map_bijective_of_isIso_unit`
-/

namespace CategoryTheory

namespace Adjunction

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- A right adjoint is bijective on the morphisms from an object with invertible counit. -/
theorem map_bijective_of_isIso_counit (X Y : D) [IsIso (adj.counit.app X)] :
    Function.Bijective (R.map : (X ⟶ Y) → _) := by
  have h : (R.map : (X ⟶ Y) → _) = adj.homEquiv (R.obj X) Y ∘ (adj.counit.app X ≫ ·) := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [h]
  exact (Equiv.bijective _).comp (asIso (adj.counit.app X)).symm.homFromEquiv.bijective

/-- A left adjoint is bijective on the morphisms to an object with invertible unit. -/
theorem map_bijective_of_isIso_unit (X Y : C) [IsIso (adj.unit.app Y)] :
    Function.Bijective (L.map : (X ⟶ Y) → _) := by
  have h : (L.map : (X ⟶ Y) → _) = (adj.homEquiv X (L.obj Y)).symm ∘ (· ≫ adj.unit.app Y) := by
    funext f
    simp [Adjunction.homEquiv_counit]
  rw [h]
  exact (Equiv.bijective _).comp (asIso (adj.unit.app Y)).homToEquiv.bijective

end Adjunction

/-- A functor that is bijective on the morphisms between the objects with `P` and reaches the
objects with `Q` restricts to an equivalence. -/
theorem ObjectProperty.isEquivalence_lift {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {P : ObjectProperty C} {Q : ObjectProperty D}
    (h : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ F).obj X))
    (hF : ∀ X Y, P X → P Y → Function.Bijective (F.map : (X ⟶ Y) → _))
    (hQ : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (F.obj X ≅ Y)) :
    (Q.lift (P.ι ⋙ F) h).IsEquivalence where
  faithful := ⟨fun {X Y} f g hfg ↦ ObjectProperty.hom_ext _
    ((hF X.obj Y.obj X.property Y.property).1 (congrArg (fun φ ↦ φ.hom) hfg))⟩
  full := ⟨fun {X Y} f ↦ by
    obtain ⟨g, hg⟩ := (hF X.obj Y.obj X.property Y.property).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun Y ↦ by
    obtain ⟨X, hX, ⟨e⟩⟩ := hQ Y.obj Y.property
    exact ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end CategoryTheory
