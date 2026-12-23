import Mathlib.Topology.Category.TopCat.Basic

/-!
# Spaces as `(∞,0)`-categories

By convention an `(∞,0)`-category is a topological space: `CategoryTheory.InftyZeroCategory` is
the category `TopCat` of topological spaces and continuous maps under this name, so that a
functor between `(∞,0)`-categories is a continuous map.
-/

universe u

namespace CategoryTheory

/-- An `(∞,0)`-category is, by definition, a topological space: the `(∞,0)`-categories are the
objects of Mathlib's category `TopCat` of topological spaces, and no distinction is drawn between
the two. A functor between `(∞,0)`-categories is a morphism of `TopCat`, a continuous map.

See more: lurie-classification-tft-cobordism-hypothesis p.16
See more: lurie-classification-tft-cobordism-hypothesis p.17
Convention: only the identification of `(∞,0)`-categories with topological spaces is given here; a space regarded as an `(∞,n)`-category for `n > 0`, so that functors from it to an `(∞,n)`-category can be formed, is `CategoryTheory.InftyNCategory.ofSpaceN`. -/
abbrev InftyZeroCategory : Type (u + 1) :=
  TopCat.{u}

end CategoryTheory
