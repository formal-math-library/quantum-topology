/-
A functor of two variables at a morphism of one variable.
-/
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Uncurried functors at a morphism of one variable

A functor `F` of two variables gives a functor on pairs. At a pair of a morphism and an identity it
takes the value of `F` at the morphism.
-/

namespace CategoryTheory.Functor

open scoped CategoryTheory.Prod

variable {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D ⥤ E)

/-- The functor on pairs at a morphism of the first variable. -/
theorem uncurry_obj_map_fst {x x' : C} (f : x ⟶ x') (y : D) :
    (uncurry.obj F).map (f ×ₘ 𝟙 y) = (F.map f).app y := by
  simp

/-- The functor on pairs at a morphism of the second variable. -/
theorem uncurry_obj_map_snd (x : C) {y y' : D} (g : y ⟶ y') :
    (uncurry.obj F).map (𝟙 x ×ₘ g) = (F.obj x).map g := by
  simp

end CategoryTheory.Functor
