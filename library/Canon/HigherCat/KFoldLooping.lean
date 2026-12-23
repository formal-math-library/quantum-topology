import Canon.HigherCat.LoopingAt

/-!
# The k-fold iterated looping of an n-uple simplicial space

Looping an (n+k)-uple simplicial space `k` times, each time at the identity arrow of the object
looped at before, leaves an n-uple simplicial space `Ω^k_x(X)`. For an (n+k)-fold Segal space
it is an n-fold Segal space: its objects are the `k`-morphisms from `x` to `x` between the
iterated identities of `x`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.kFoldLooping k X x`: the `k`-fold iterated looping
  `Ω^k_x(X)` of `X` at `x`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The `k`-fold iterated looping `Ω^k_x(X)` of an (n+k)-uple simplicial space `X` at an object
`x`, by recursion on `k`: for `k = 0` it is `X`, and the `(k + 1)`-fold looping is the `k`-fold
looping of the looping of `X` at `x`, at the identity arrow of `x`, which is the degenerate
image of `x` in `X_{1, 0, …, 0}` with constant paths at its end points. The result is an n-uple
simplicial space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
Convention: stated for every (n+k)-uple simplicial space, where the source takes an (n+k)-fold Segal space; the recursion loops first at `x` and then `k` times at the identity arrow, where the source loops the `k`-fold looping once more at its base object: both take the looping `k + 1` times, at `x` and then at the successive identities. -/
noncomputable def kFoldLooping :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → X.Obj →
      NUpleSimplicialSpace.{u} n
  | 0, _, X, _ => X
  | k + 1, _, X, x => kFoldLooping k (X.looping x) (X.idHom x)

end NUpleSimplicialSpace

end HigherCat
