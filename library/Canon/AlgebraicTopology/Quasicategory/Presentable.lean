/-
Definition of a Grothendieck topos, as a category of sheaves of sets on a small site.
-/
import Canon.AlgebraicTopology.Quasicategory.Yoneda
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Categories of sheaves on small sites

This file introduces the predicate saying that a category is a Grothendieck topos: there are a
small category and a Grothendieck topology on it whose sheaves of sets form an equivalent category.

## Contents

* `CategoryTheory.IsGrothendieckTopos`: the predicate itself. It asserts only that a site and an
  equivalence exist, and does not choose them.
-/

universe v u

namespace CategoryTheory

/-- The property that `E`, whose morphisms between two objects form a type in `Type v`, is a
Grothendieck topos: for some `v`-small category with a Grothendieck topology, `E` is equivalent to
the category of sheaves on it valued in `Type v`. -/
def IsGrothendieckTopos (E : Type u) [Category.{v} E] : Prop :=
  ∃ (S : Type v) (_ : SmallCategory S) (τ : GrothendieckTopology S),
    Nonempty (E ≌ Sheaf τ (Type v))

end CategoryTheory
