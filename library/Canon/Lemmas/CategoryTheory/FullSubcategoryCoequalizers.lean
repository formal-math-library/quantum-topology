/-
Full subcategories closed under quotients: the inclusion preserves coequalizers.
-/
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Coequalizers in a full subcategory closed under quotients

Let `P` be a property of the objects of a category with coequalizers which passes to quotients:
if `f : X ⟶ Y` is an epimorphism and `X` has the property, so has `Y`.  The coequalizer of two
morphisms between objects with the property is a quotient of their target, so it has the
property: the full subcategory of the objects with the property has coequalizers, computed as in
the ambient category, and its inclusion preserves them.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_walkingParallelPair`: a property
  that passes to quotients is closed under coequalizers.
* `CategoryTheory.ObjectProperty.preservesColimitsOfShape_walkingParallelPair_ι`: the inclusion
  of the full subcategory preserves coequalizers.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

/-- A property of objects that passes to quotients is closed under coequalizers: the colimit of
a parallel pair is a quotient of the target of the pair. -/
theorem isClosedUnderColimitsOfShape_walkingParallelPair {C : Type u} [Category.{v} C]
    (P : ObjectProperty C) (hP : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y) :
    P.IsClosedUnderColimitsOfShape WalkingParallelPair where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have hepi : Epi (p.ι.app WalkingParallelPair.one) := ⟨fun h k hhk => by
      refine p.isColimit.hom_ext fun j => ?_
      cases j
      · have hw := p.ι.naturality WalkingParallelPairHom.left
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hw
        change p.ι.app WalkingParallelPair.zero ≫ h = p.ι.app WalkingParallelPair.zero ≫ k
        rw [← hw, Category.assoc, Category.assoc, hhk]
      · exact hhk⟩
    exact hP (p.ι.app WalkingParallelPair.one) (p.prop_diag_obj _)

/-- The inclusion of the full subcategory of the objects with a property that passes to quotients
preserves coequalizers. -/
theorem preservesColimitsOfShape_walkingParallelPair_ι {C : Type u} [Category.{v} C]
    [HasCoequalizers C] (P : ObjectProperty C)
    (hP : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y) :
    PreservesColimitsOfShape WalkingParallelPair P.ι := by
  have := P.isClosedUnderColimitsOfShape_walkingParallelPair hP
  infer_instance

end CategoryTheory.ObjectProperty
