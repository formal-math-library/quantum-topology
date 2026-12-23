import Canon.Bordism.TwoDim.CircleAlgebra

/-!
# The vacuum state of a two-dimensional topological quantum field theory

A surface with a single boundary circle, which is outgoing, is sent by a two-dimensional theory
`Z` to a linear map from the ground ring to the state space `Z(S¹)` of the circle, and so singles
out a vector of `Z(S¹)`, the image of `1`. The vacuum state is the vector that the disc singles
out.
-/

universe u

noncomputable section

namespace BordismB

namespace TQFT

/-- The *vacuum state* `|0⟩` of a two-dimensional topological quantum field theory `Z` with
values in `k`-modules: the vector of the state space `Z(S¹)` of the circle that the disc singles
out. The disc, whose boundary circle is outgoing, is sent by `Z` to the linear map
`BordismB.TQFT.circleUnit Z` from `k` to `Z(S¹)`, and `|0⟩` is the image of `1` under this map.

See more: standard textbooks
Convention: the ground ring `k` is any commutative ring, the source's case being `k = ℂ`; the state space is not required to be finite-dimensional. -/
def vacuumState {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) : Z.obj circle :=
  Z.circleUnit 1

end TQFT

end BordismB
