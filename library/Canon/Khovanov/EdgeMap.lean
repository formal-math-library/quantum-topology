/-
The maps along the edges of the cube of smoothings that change one crossing.
-/
import Canon.Khovanov.Homology

/-!
# The edge maps of the Khovanov cube

The Khovanov differential of a diagram is a sum, with signs, of maps along the edges of the cube
of smoothings.  An edge changes one crossing from the 0-smoothing to the 1-smoothing; its map
merges two circles by the multiplication of the algebra `A`, or splits one circle by the
comultiplication, and keeps the labels of the other circles.  In the proofs that Khovanov
homology is invariant under the Reidemeister moves one needs these maps by themselves, without
the signs, for the edges that change a given crossing.

## Main definitions

* `KhovanovB.edgeMap R D c`: the maps of the edges of the cube that change the crossing `c`,
  without signs, as one linear map on the chains of `D`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The maps `d_ξ` of the edges `ξ` of the cube of smoothings of `D` that change the crossing `c`,
without their signs, as one linear map on the chains of `D`.  The basis vector of an enhanced
state with the 0-smoothing at `c` is sent to its image under the map of the edge that starts at
its state and changes `c` to the 1-smoothing: the labels of the circles that do not pass through
`c` are kept; if two circles pass through `c`, they merge and their labels are multiplied by
`m`; if one circle passes through `c`, it splits and its label is sent to its coproduct under
`Δ`.  The basis vector of an enhanced state with the 1-smoothing at `c` is sent to zero.  The
Khovanov differential of a basis vector is the sum over the crossings `c` of these images, each
with the sign of its edge.

See more: bar-natan-khovanov-2002 p.7
Convention: the maps of all the edges that change `c` are taken together, each on the chains over its tail, and carry no sign; an edge that neither merges two circles nor splits one gets the zero map, a case that does not occur in a link diagram. -/
def edgeMap (R : Type u) [CommRing R] (D : PD) (c : D.Crossing) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y => (edgeIncidence mulCoeff comulCoeff D c x y : R))

end KhovanovB
