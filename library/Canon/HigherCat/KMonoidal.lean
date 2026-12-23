import Canon.HigherCat.Hybrid
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Connected and k-monoidal n-fold Segal spaces

A monoidal category is a bicategory with one object. In the same way a k-monoidal n-category
is an (n+k)-category with a single object, a single 1-morphism, and so on up to a single (k-1)-morphism. For
Segal spaces the phrase "only one j-morphism" becomes a contractibility condition on levels.

## Main definitions

* `HigherCat.IsJConnected j X`: the levels `X_{1, …, 1, 0, •, …, •}` with `j` ones are weakly
  contractible.
* `HigherCat.IsKMonoidal k m X`: `X` is a k-monoidal m-hybrid Segal space, a k-fold delooping.
  With `m = 0` and `X` an (k+n)-uple simplicial space this is the delooped form of a k-monoidal
  complete n-fold Segal space, that is, of a k-monoidal `(∞, n)`-category.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- An n-uple simplicial space `X` is `j`-connected when every level
`X_{1, …, 1, 0, k_{j+1}, …, k_{n-1}}`, with `j` entries `1` followed by a `0` at place `j`, is
weakly contractible: its map to the point is a weak homotopy equivalence. This says that
`X_{1, …, 1, 0, •, …, •}` is weakly equivalent to the point, viewed as a constant diagram
(`HigherCat.isJConnected_iff_eqvGen`). For `j = 0` all levels `X_{0, k_1, …, k_{n-1}}` are weakly
contractible, among them the space of objects; this is connectedness as a property, without a chosen
base point. Levelwise weak homotopy equivalences keep this
(`HigherCat.isJConnected_iff_of_levelwise`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.25
Convention: places are numbered from `0`; weakly equivalent to the constant diagram at the point is read level by level; no base point is part of the notion, the space of choices being contractible; any n-uple simplicial space is allowed; for `j ≥ n` the condition is empty. -/
def IsJConnected (j : ℕ) (X : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ i : Fin n, (i : ℕ) = j → ∀ k : Fin n → SimplexCategory,
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (X.obj (op ((freezeFunctor i fun _ => ⦋1⦌).obj k))))

/-- A k-monoidal m-hybrid Segal space, given as its k-fold delooping: an n-uple simplicial
space `X` that is an (m+k)-hybrid n-fold Segal space and is (k-1)-connected when `k ≥ 1`. So up to
weak equivalence its first `m + k` directions have sets of cells
(`HigherCat.IsKMonoidal.exists_discrete`), and it has a single object, a single 1-morphism, and so
forth, up to a single (k-1)-morphism. A Segal space is (k+1)-monoidal exactly when it is monoidal and its loops are
k-monoidal (`HigherCat.isKMonoidal_succ_iff`).

The first `k` directions of `X` are the delooping directions. The underlying m-hybrid Segal space is
the k-fold looping of `X`, whose levels are weakly equivalent to the levels `X_{1, …, 1, •}` with
`k` ones (`HigherCat.IsKMonoidal.isHybrid_iteratedLooping`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.25
Convention: `n` counts all directions of `X`, the `k` delooping ones included, so a k-monoidal complete n'-fold Segal space is `IsKMonoidal k 0 X` for an (k+n')-uple `X`; no connectivity is asked when `k = 0`, nor when `k > n`, outside the source's range, where there is no place `k - 1`. -/
def IsKMonoidal (k m : ℕ) (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsHybrid (m + k) X ∧ ∀ j : ℕ, j + 1 = k → IsJConnected j X

end HigherCat
