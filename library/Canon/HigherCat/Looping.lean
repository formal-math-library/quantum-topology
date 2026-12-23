import Canon.HigherCat.HomSpace

/-!
# Iterated loopings of n-uple simplicial spaces

The looping of an (n+1)-uple simplicial space at an object `x` is its n-uple simplicial space of
arrows from `x` to `x`. Looping can be iterated at the identity arrows, and a point of an
iterated looping has an underlying cell of the space that was looped.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.iteratedLooping k X x`: the `k`-fold looping of `X` at `x`.
* `HigherCat.NUpleSimplicialSpace.iteratedLooping.toCell k X x K`: the cell of `X` under a point
  of the `k`-fold looping.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The `k`-fold iterated looping of an (n+k)-uple simplicial space `X` at an object `x`: for
`k = 0` it is `X`; for `k + 1` one first takes the space of arrows from `x` to `x`, the looping
of `X` at `x`, and then loops `k` more times at the identity arrow of `x`. The result is an
n-uple simplicial space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: stated for every (n+k)-uple simplicial space, where the source takes an n-fold Segal space; the recursion loops first at `x`, then at its iterated identities, where the source loops the (k-1)-fold looping once more: both take arrow spaces `k` times at the successive identities of `x`. -/
noncomputable def iteratedLooping :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → X.Obj →
      NUpleSimplicialSpace.{u} n
  | 0, _, X, _ => X
  | k + 1, _, X, x => iteratedLooping k (X.homSpace x x) (X.idHom x)

/-- The multi-index `(1, …, 1, K)` of length `n + k` obtained by putting `k` entries `⦋1⦌` in
front of a multi-index `K` of length `n`. -/
def loopIndex : (k : ℕ) → {n : ℕ} → (Fin n → SimplexCategory) → (Fin (n + k) → SimplexCategory)
  | 0, _, K => K
  | k + 1, _, K => (consFunctor _).obj (⦋1⦌, loopIndex k K)

/-- The cell under a point of an iterated looping: the map from the level `K` of the `k`-fold
iterated looping of `X` at `x` to the level `(1, …, 1, K)` of `X`, with `k` entries `1`, that
forgets the paths of the homotopy fibres. For `k = 0` it is the identity; for `k + 1` it is the
map for the `k`-fold looping of the space of arrows from `x` to `x`, followed by the projection
of the homotopy fibre to the level `(1, •)` of `X`. On objects it sends an object of the
`k`-fold looping to the `k`-morphism of `X` from `x` to `x`, between its iterated identities,
that it is.

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.53
Convention: given at every level `K` as a map of simplicial sets, the source's map on objects being the case `K = (0, …, 0)` on vertices; the paths forgotten are those of the path-space model of the homotopy fibres. -/
noncomputable def iteratedLooping.toCell :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (x : X.Obj) →
      (K : Fin n → SimplexCategory) →
      ((iteratedLooping k X x).obj (op K) ⟶ X.obj (op (loopIndex k K)))
  | 0, _, _, _, _ => 𝟙 _
  | k + 1, _, X, x, K =>
      iteratedLooping.toCell k (X.homSpace x x) (X.idHom x) K ≫ hoPullback.fst _ _

end NUpleSimplicialSpace

end HigherCat
