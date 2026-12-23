import Canon.HigherCat.DwyerKan

/-!
# The completion of an n-fold Segal space

An n-fold Segal space `X` need not be complete: it may have invertible morphisms that its spaces
of lower morphisms do not see. Its completion `X̂` is a complete n-fold Segal space with a map
`X ⟶ X̂`, the completion map, which does not change the higher category that `X` presents.

## Main definitions

* `HigherCat.IsCompletionMap c`: the map `c : X ⟶ X̂` is a completion map of the n-fold Segal
  space `X`, so that `X̂` is its n-fold completion.
-/

universe u

namespace HigherCat

/-- A map `c : X ⟶ X̂` of n-uple simplicial spaces is a completion map, exhibiting `X̂` as the
n-fold completion of `X`: the source `X` is an n-fold Segal space, the target `X̂` is a complete
n-fold Segal space, and `c` is a Dwyer–Kan equivalence, which is a weak equivalence of the model
structure whose fibrant objects are the complete n-fold Segal spaces.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: calaque-scheimbauer-infinity-n-cobordisms p.16
Convention: the completion is taken up to levelwise weak equivalence, as any fibrant replacement: a Dwyer–Kan equivalence from `X` to a complete n-fold Segal space; the source's completion functor, applied in every direction, gives one such map; with no direction, outside the source's `n ≥ 1`, it is a weak homotopy equivalence to a Kan complex. -/
def IsCompletionMap {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (c : X ⟶ Y) : Prop :=
  IsCompletion c

end HigherCat
