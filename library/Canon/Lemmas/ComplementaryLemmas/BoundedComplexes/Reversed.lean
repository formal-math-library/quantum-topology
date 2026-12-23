/-
The bicategory with the 1-morphisms reversed, on the same objects.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Reversing the 1-morphisms of a bicategory

The 1-morphisms from `a` to `b` become those from `b` to `a`.  Mathlib has this bicategory on the
type of opposite objects; here it has the objects and the 1-morphisms of the given one.
-/

open CategoryTheory Bicategory

universe w v u

namespace ComplementaryLemmas.BoundedComplexes

/-- The bicategory with the 1-morphisms reversed. -/
abbrev reversed (B : Type u) [Bicategory.{w, v} B] : Bicategory.{w, v} B where
  Hom a b := b ⟶ a
  id a := 𝟙 a
  comp f g := g ≫ f
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ η := η ▷ f
  whiskerRight η h := h ◁ η
  associator f g h := (α_ h g f).symm
  leftUnitor f := ρ_ f
  rightUnitor f := λ_ f
  whiskerLeft_id _ _ := id_whiskerRight _ _
  whiskerLeft_comp _ _ _ _ _ _ := comp_whiskerRight _ _ _
  id_whiskerLeft η := whiskerRight_id η
  comp_whiskerLeft _ _ _ _ η := whiskerRight_comp η _ _
  id_whiskerRight _ _ := whiskerLeft_id _ _
  comp_whiskerRight η θ _ := whiskerLeft_comp _ η θ
  whiskerRight_id η := id_whiskerLeft η
  whiskerRight_comp η _ _ := comp_whiskerLeft _ _ η
  whisker_assoc _ _ _ η _ := by simp
  whisker_exchange η θ := (whisker_exchange θ η).symm
  pentagon _ _ _ _ := by simp
  triangle _ _ := by simp

end ComplementaryLemmas.BoundedComplexes
