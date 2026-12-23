import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# When a localised adjunction is an equivalence

The unit of a localised adjunction is an isomorphism when the first localisation inverts the unit
of the adjunction, and likewise for the counit. If both are, the localised functors are
equivalences.
-/

namespace CategoryTheory

open Localization

variable {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F)
  (L₁ : C₁ ⥤ D₁) (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (L₂ : C₂ ⥤ D₂) (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  (G' : D₁ ⥤ D₂) (F' : D₂ ⥤ D₁) [CatCommSq G L₁ L₂ G'] [CatCommSq F L₂ L₁ F']

/-- If the unit is inverted by the localisation, the localised unit is an isomorphism. -/
theorem Adjunction.isIso_localization_unit (h : ∀ X, W₁ (adj.unit.app X)) :
    IsIso (adj.localization L₁ W₁ L₂ W₂ G' F').unit := by
  have := Localization.essSurj L₁ W₁
  have hobj : ∀ X, IsIso ((adj.localization L₁ W₁ L₂ W₂ G' F').unit.app (L₁.obj X)) := fun X => by
    rw [Adjunction.localization_unit_app]
    have := Localization.inverts L₁ W₁ _ (h X)
    infer_instance
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun Y => ?_
  have := hobj (L₁.objPreimage Y)
  exact (NatTrans.isIso_app_iff_of_iso _ (L₁.objObjPreimageIso Y)).1 inferInstance

/-- If the counit is inverted by the localisation, the localised counit is an isomorphism. -/
theorem Adjunction.isIso_localization_counit (h : ∀ X, W₂ (adj.counit.app X)) :
    IsIso (adj.localization L₁ W₁ L₂ W₂ G' F').counit := by
  have := Localization.essSurj L₂ W₂
  have hobj : ∀ X, IsIso ((adj.localization L₁ W₁ L₂ W₂ G' F').counit.app (L₂.obj X)) := fun X => by
    rw [Adjunction.localization_counit_app]
    have := Localization.inverts L₂ W₂ _ (h X)
    infer_instance
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun Y => ?_
  have := hobj (L₂.objPreimage Y)
  exact (NatTrans.isIso_app_iff_of_iso _ (L₂.objObjPreimageIso Y)).1 inferInstance

include adj L₁ W₁ L₂ W₂ in
/-- If both localisations invert the unit and counit, the localised functors are equivalences. -/
theorem Adjunction.isEquivalence_localization (hunit : ∀ X, W₁ (adj.unit.app X))
    (hcounit : ∀ X, W₂ (adj.counit.app X)) : G'.IsEquivalence ∧ F'.IsEquivalence := by
  have := adj.isIso_localization_unit L₁ W₁ L₂ W₂ G' F' hunit
  have := adj.isIso_localization_counit L₁ W₁ L₂ W₂ G' F' hcounit
  let e : D₁ ≌ D₂ := Equivalence.mk G' F' (asIso (adj.localization L₁ W₁ L₂ W₂ G' F').unit)
    (asIso (adj.localization L₁ W₁ L₂ W₂ G' F').counit)
  exact ⟨e.isEquivalence_functor, e.isEquivalence_inverse⟩

end CategoryTheory
