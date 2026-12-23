/-
The symmetry of propagators under the exchange of the two points.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing

/-!
# T-symmetry of propagators

The exchange `T` of the two points turns the propagator of a metric into the one for the opposite
boundary conditions, up to the sign `(-1) ^ d`.

## Main definitions

* `BVBFV.AreTSymmetric η η'`: the exchange of the two points turns `η` into `(-1) ^ d η'`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- Two forms `η` and `η'` of degree `d - 1` on the pairs of points of `M`, `d = n + 1`, have the
**T-symmetry** of a propagator and the one with the opposite boundary conditions:
`T*η = (-1) ^ d η'` off the diagonal, where `T` exchanges the two points.  On a closed manifold
there are no boundary conditions, and the law for one propagator is `T*η = (-1) ^ d η`.

See more: cmr-perturbative-quantum-gauge p.40
Convention: a relation between two forms, as propagators need not come from a metric; the values on the diagonal play no part. -/
def AreTSymmetric (η η' : P.PairForm n) : Prop :=
  ∀ x : P.M × P.M, x.1 ≠ x.2 → ∀ w,
    η x.swap (fun i => ((w i).2, (w i).1)) = (-1) ^ (n + 1) * η' x w

end BVBFV
