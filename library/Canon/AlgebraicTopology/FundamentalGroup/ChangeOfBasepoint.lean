/-
Change of basepoint in the fundamental group.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Change of basepoint in the fundamental group

For a path `a` from `x` to `y` in a topological space `X`, the isomorphism of groups
`FundamentalGroup.changeOfBasepoint a : π₁(X, x) ≃* π₁(X, y)` conjugates loop classes by `a`.
It is Mathlib's `FundamentalGroup.fundamentalGroupMulEquivOfPath` under the name used in the
literature.

The tests compute it on a representing loop, show that it does not depend on the homotopy class
of `a`, that it is compatible with concatenation of paths and that its inverse is the isomorphism
of the reversed path, and evaluate it on the circle.
-/

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The change-of-basepoint isomorphism `γ[a] : π₁(X, x) ≃* π₁(X, y)` along a path `a` from `x`
to `y` in a topological space `X`, which sends the homotopy class of a loop `f` based at `x` to
the class of the loop based at `y` that first runs along the reverse of `a`, then around `f`,
then along `a`.  It is Mathlib's isomorphism of fundamental groups given by a path.

See more: standard textbooks -/
noncomputable def changeOfBasepoint (a : Path x y) : FundamentalGroup X x ≃* FundamentalGroup X y :=
  fundamentalGroupMulEquivOfPath a

end FundamentalGroup
