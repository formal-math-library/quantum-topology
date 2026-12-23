/-
Small categories that are locally presentable are thin.
-/
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Small categories that are locally presentable are thin

Freyd: a category with colimits as large as its set of objects has at most one map between any two
objects.
-/

universe v w

open CategoryTheory Limits

namespace ComplementaryLemmas.BivariantExtension

/-- A category whose objects form a `Type w` and which is locally presentable with respect to the
sets in `Type w` is thin. -/
theorem subsingleton_hom_of_isLocallyPresentable {C : Type w} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (X Y : C) : Subsingleton (X ⟶ Y) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  have e := ShrinkHoms.equivalence.{w} C
  have : HasColimitsOfSize.{w, w} (ShrinkHoms.{w} C) :=
    Adjunction.has_colimits_of_equivalence e.inverse
  have : Quiver.IsThin (ShrinkHoms.{w} C)ᵒᵖ := inferInstance
  exact ⟨fun f g => e.functor.map_injective (Quiver.Hom.op_inj (Subsingleton.elim _ _))⟩

end ComplementaryLemmas.BivariantExtension
