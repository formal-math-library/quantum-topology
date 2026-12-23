/-
The laws of a monoidal category and of its actions, on the nerves.
-/
import Canon.CategoryTheory.Presentable.DGCategory.ActionLaws
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.ActionLaws

/-!
# The laws of tensor products and actions on nerves

The homotopies on the nerve of a monoidal category satisfy the pentagon and the triangle, and so do
those of an action of a monoidal category.

## Main results

* `ComplementaryLemmas.NerveMonoidal.actionLaws_nerve`: the laws of an action.
* `ComplementaryLemmas.NerveMonoidal.actionLaws_nerve_self`: the laws of a monoidal category.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas.NerveMonoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The homotopies of an action of a monoidal category satisfy the laws of an action. -/
instance actionLaws_nerve (M : Type u) [Category.{v} M] [MonoidalLeftAction C M] :
    ActionLaws (nerveAssociator C) (nerveRightUnitor C) (nerveActAssociator C M)
      (nerveActUnitor C M) where
  pentagon a b c m := by
    obtain ⟨u, v, ⟨p, hp, hp', rfl⟩, ⟨q, hq, hq', rfl⟩, r, hr, hr', h⟩ := act_pentagon a b c m
    exact ⟨p, q, r, hp, hp', hq, hq', hr, hr', h⟩
  triangle a m := act_triangle a m

/-- The associator and the unitors of a monoidal category satisfy the laws on its nerve. -/
instance actionLaws_nerve_self :
    ActionLaws (nerveAssociator C) (nerveRightUnitor C) (nerveAssociator C)
      (nerveLeftUnitor C) where
  pentagon a b c d := by
    obtain ⟨u, v, ⟨p, hp, hp', rfl⟩, ⟨q, hq, hq', rfl⟩, r, hr, hr', h⟩ := pentagon a b c d
    exact ⟨p, q, r, hp, hp', hq, hq', hr, hr', h⟩
  triangle a b := triangle a b

end ComplementaryLemmas.NerveMonoidal
