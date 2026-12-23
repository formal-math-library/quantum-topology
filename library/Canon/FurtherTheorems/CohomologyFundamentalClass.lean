/-
The fundamental class of a closed oriented manifold in cohomology.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Bordism.FundamentalClass

/-!
# The cohomology fundamental class

A connected closed oriented manifold `Y` of dimension `m` has a fundamental class `[Y]` in
`H_m(Y; ℤ)`.  The dual class `[Y]^*` in `H^m(Y; ℤ)` takes the value one on it.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsCohomologyFundamentalClass Y a`: the class `a` is `[Y]^*`.
-/

namespace BordismB

open AlgebraicTopology

variable {m : ℕ}

/-- The integral cohomology class `a` of top degree is the **cohomology fundamental class** `[Y]^*`
of the connected closed oriented manifold `Y`, the class dual to the fundamental class `[Y]`: its
Kronecker pairing with `[Y]` is one. In positive dimension every `Y` has exactly one such class, and
it generates the cohomology of top degree
(`BordismB.ClosedOrientedManifold.existsUnique_isCohomologyFundamentalClass`,
`BordismB.ClosedOrientedManifold.IsCohomologyFundamentalClass.existsUnique_eq_zsmul`).

See more: standard textbooks -/
def ClosedOrientedManifold.IsCohomologyFundamentalClass (Y : ClosedOrientedManifold m)
    [ConnectedSpace Y.carrier] (a : singularCohomologyB ℤ Y.carrier ℤ m) : Prop :=
  singularCohomologyB.kronecker ℤ Y.carrier ℤ m a Y.fundamentalClass = 1

end BordismB
