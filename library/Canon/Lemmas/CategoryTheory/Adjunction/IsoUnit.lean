import Canon.Lemmas.CategoryTheory.RestrictedEquivalence
import Mathlib.CategoryTheory.HomCongr

/-!
# Isomorphic units

The unit of an adjunction is an isomorphism at an object, if the left adjoint is bijective on the
maps to this object. So the question may be decided in larger categories.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_of_forall_bijective`
* `CategoryTheory.Adjunction.isIso_unit_app_of_fullyFaithful`
-/

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C}

/-- The unit is an isomorphism at an object, if the left adjoint is bijective on the maps to this
object. -/
theorem isIso_unit_app_of_forall_bijective (h : ∀ Z, Function.Bijective (L.map : (Z ⟶ X) → _)) :
    IsIso (adj.unit.app X) := by
  refine isIso_iff_yoneda_map_bijective _ |>.2 fun Z ↦ ?_
  have e : (· ≫ adj.unit.app X) = adj.homEquiv Z (L.obj X) ∘ L.map :=
    funext fun f ↦ (adj.homEquiv_unit _ _ _).trans (adj.unit.naturality f).symm |>.symm
  exact e ▸ (adj.homEquiv _ _).bijective.comp (h Z)

/-- Let two left adjoints correspond to each other under fully faithful functors. If the unit of the
second adjunction is an isomorphism at the image of an object, then the first one is an isomorphism
at the object. -/
theorem isIso_unit_app_of_fullyFaithful {C' D' : Type*} [Category* C'] [Category* D']
    {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj' : L' ⊣ R') {T : C ⥤ C'} {U : D ⥤ D'} [T.Full] [T.Faithful]
    [U.Full] [U.Faithful] (α : L ⋙ U ≅ T ⋙ L') (h : IsIso (adj'.unit.app (T.obj X))) :
    IsIso (adj.unit.app X) := by
  refine adj.isIso_unit_app_of_forall_bijective fun Z ↦ ?_
  have h₁ : Function.Bijective (T.map : (Z ⟶ X) → _) :=
    (Functor.FullyFaithful.ofFullyFaithful T).map_bijective Z X
  have h₂ : Function.Bijective (U.map : (L.obj Z ⟶ L.obj X) → _) :=
    (Functor.FullyFaithful.ofFullyFaithful U).map_bijective _ _
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  have e : U.map ∘ L.map = ((α.app Z).homCongr (α.app X)).symm ∘ L'.map ∘ T.map :=
    funext fun f : Z ⟶ X ↦ (NatIso.naturality_2 α f).symm
  exact e ▸ (Equiv.bijective _).comp ((adj'.map_bijective_of_isIso_unit _ _).comp h₁)

end CategoryTheory.Adjunction
