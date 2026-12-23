import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting

/-!
# Compact objects along an equivalence

## Main results

* `CategoryTheory.Triangulated.factorsFiniteSums_obj_iff`: equivalences detect compact objects.
-/

universe u

namespace CategoryTheory.Triangulated

open Limits CompactThick

/-- Equivalences detect compact objects. -/
theorem factorsFiniteSums_obj_iff {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasCoproducts.{u} C] (E : C ⥤ D) [E.IsEquivalence] [E.Additive] (X : C) :
    factorsFiniteSums.{u} D (E.obj X) ↔ factorsFiniteSums.{u} C X := by
  have : E.asEquivalence.functor.Additive := ‹_›
  have : E.asEquivalence.symm.inverse.Additive := ‹_›
  have : HasCoproducts.{u} D := fun J => Adjunction.hasColimitsOfShape_of_equivalence E.inv
  exact ⟨fun h => (factorsFiniteSums.{u} _).prop_of_iso (E.asEquivalence.unitIso.app X).symm
    (factorsFiniteSums_obj E.asEquivalence.symm.toAdjunction h),
      factorsFiniteSums_obj E.asEquivalence.toAdjunction⟩

end CategoryTheory.Triangulated
