import Canon.Lemmas.GroupTheory.MagnusExpansion
import Mathlib.Data.List.Shortlex

/-!
# The Magnus ordering of a free group

A power series in non-commuting variables is written with its terms by increasing degree, the
monomials of one degree in lexicographic order of the subscripts, and two series are compared by
the coefficients of the first monomial at which they differ.  The Magnus expansion carries this
order back to the free group.

## Main definitions

* `FreeGroup.MagnusLT u v`: the element `u` precedes `v` in the Magnus ordering.
-/

namespace FreeGroup

/-- The Magnus ordering of the free group on a linearly ordered set `X` of generators: `u < v`
when the Magnus expansions of `u` and `v`, with integer coefficients, differ at some monomial, and
at the first such monomial the coefficient in the expansion of `u` is the smaller one.  Monomials
are ordered by degree, and within one degree lexicographically from the left, a smaller subscript
coming first.

See more: clay-rolfsen-ordered-groups p.35
See more: clay-rolfsen-ordered-groups p.34
Convention: monomials of one degree are compared lexicographically by subscript, the order that the source fixes to be definite; the generators are indexed by any linearly ordered set. -/
def MagnusLT {X : Type*} [LinearOrder X] (u v : FreeGroup X) : Prop :=
  ∃ w : List X,
    (∀ w' : List X, List.Shortlex (· < ·) w' w →
      FreeAlgebra.wordCoeff ℤ w' (magnus ℤ X u).val =
        FreeAlgebra.wordCoeff ℤ w' (magnus ℤ X v).val) ∧
    FreeAlgebra.wordCoeff ℤ w (magnus ℤ X u).val < FreeAlgebra.wordCoeff ℤ w (magnus ℤ X v).val

end FreeGroup
