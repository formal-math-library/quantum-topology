import Canon.HigherCat.Adjoints
import Canon.HigherCat.InftyCategory

/-!
# `(∞, n)`-categories with adjoints

An `(∞, n)`-category has adjoints when its morphisms of every dimension strictly between `0`
and `n` have left and right adjoints. Here the `(∞, n)`-categories are the complete n-fold
Segal spaces, and the adjoints are those of `HigherCat.HasAdjoints`.

## Main definitions

* `HigherCat.IsInftyNCategoryWithAdjoints X`: the n-uple simplicial space `X` is an
  `(∞, n)`-category with adjoints.
-/

universe u

namespace HigherCat

/-- An `(∞, n)`-category with adjoints: an n-uple simplicial space `X` that is an
`(∞, n)`-category and that has adjoints. The first condition is that `X` is a complete n-fold
Segal space. The second asks, for every dimension `k` with `0 < k < n`, that every `k`-morphism
of `X` has a left adjoint and a right adjoint: two `k`-morphisms in opposite directions with a
unit and a counit, which are `(k + 1)`-morphisms taken up to the invertible morphisms of the
next dimension and satisfy the two triangle identities. Nothing is asked of the objects nor of
the `n`-morphisms.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: adjoints as in `HasAdjoints`, for `k`-morphisms of any source and target and not by recursion on mapping categories; for `n ≤ 1`, outside the source's `n ≥ 2`, no dimension is in range and every `(∞, n)`-category qualifies. -/
def IsInftyNCategoryWithAdjoints {n : ℕ} (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsInftyNCategory X ∧ HasAdjoints X

end HigherCat
