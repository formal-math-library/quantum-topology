import Canon.HigherCat.HomSpace

/-!
# The looping of an n-uple simplicial space at an object

The looping of an (n+1)-uple simplicial space `X` at an object `x` is the n-uple simplicial
space of arrows from `x` to `x`. For an (n+1)-fold Segal space it is an n-fold Segal space, the
endomorphisms of `x`; the identity arrow `X.idHom x` is an object of it.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.looping X x`: the looping `Ω_x(X)` of `X` at `x`.
-/

universe u

open CategoryTheory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The looping `Ω_x(X)` of an (n+1)-uple simplicial space `X` at an object `x`: the n-uple
simplicial space of arrows of `X` with source `x` and target `x`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: stated for every (n+1)-uple simplicial space, where the source takes an (n+1)-fold Segal space, for which the looping is an n-fold Segal space; the homotopy fibre products are those of `homSpace`, taken level by level in the path-space model. -/
noncomputable def looping (x : X.Obj) : NUpleSimplicialSpace.{u} n :=
  X.homSpace x x

end NUpleSimplicialSpace

end HigherCat
