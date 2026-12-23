/-
The signed count of the points of a closed oriented manifold of dimension zero is a bordism
invariant.
-/
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.SignedCountInvariant

/-!
# The signed count is a bordism invariant

The two ends of a bordism between closed oriented manifolds of dimension zero have the same
signed count `BordismB.signedCount`, the number of positive points minus the number of negative
points.  The proof, through fundamental cycles, is in
`Canon/Lemmas/Bordism/SignedCountInvariant.lean`.
-/

open scoped Manifold ContDiff

namespace BordismB

/-- The signed count is a bordism invariant: the two ends of a bordism between closed oriented
manifolds of dimension zero have the same signed count. -/
theorem signedCount_eq_of_bordism {M N : ClosedOrientedManifold 0} (W : BordismB M N) :
    signedCount M = signedCount N :=
  finsum_sign_eq_of_bordism W

end BordismB
