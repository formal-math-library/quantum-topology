import Mathlib.Logic.IsEmpty.Basic

/-!
# The one-point set `pt`

The set `pt` is the product of the empty family of sets. It has exactly one element and is a
terminal object of the category of sets.
-/

universe u

namespace CategoryTheory.Types

/-- The set `pt`: the product of the empty family of sets, that is, the set of all functions
that assign to each index `i` of the empty index set an element of the `i`-th set of the family.

Original citation: Poonen (2017), Rational points on varieties, p.129.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Example 5.1.9 -/
def pt : Type u :=
  (i : PEmpty.{1}) → (PEmpty.elim i : Type u)

end CategoryTheory.Types
