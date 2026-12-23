import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.IdentityInvertible

/-!
# Complete Segal spaces

The identity arrows of a simplicial space are invertible, so the degeneracy map from level `0`
to level `1` takes its values in the space of invertible arrows. A Segal space is complete when
the resulting map from its space of objects to its space of invertible arrows is a weak homotopy
equivalence: the arrows that are invertible up to homotopy are then, up to weak equivalence,
only the identities.

## Main definitions

* `HigherCat.toInvSpace X`: the map from `X_0` to the space of invertible arrows that sends an
  object to its identity arrow.
* `HigherCat.IsCompleteSegalSpace X`: completeness.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable (X : SimplicialObject SSet.{u})

/-- The map `X_0 ⟶ X_1^{inv}` from the space of objects of a simplicial space to its space of
invertible arrows that sends an object to its identity arrow: the degeneracy map `X_0 ⟶ X_1`,
which takes its values in the space of invertible arrows because identity arrows are
invertible (`range_σ_zero_le_invSpace`). -/
def toInvSpace : X _⦋0⦌ ⟶ (invSpace X : SSet.{u}) :=
  SSet.Subcomplex.lift (X.σ 0) (range_σ_zero_le_invSpace X)

/-- A simplicial space is a complete Segal space when it is a Segal space and the map
`X_0 ⟶ X_1^{inv}` that sends an object to its identity arrow is a weak homotopy equivalence from
`X_0` to the space of invertible arrows.

See more: calaque-scheimbauer-infinity-n-cobordisms p.7 -/
def IsCompleteSegalSpace : Prop :=
  IsSegalSpace X ∧ IsWeakEquivalence (toInvSpace X)

end HigherCat
