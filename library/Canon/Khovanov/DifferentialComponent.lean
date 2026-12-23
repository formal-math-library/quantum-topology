/-
The component of the Khovanov differential at a crossing.
-/
import Canon.Khovanov.Homology

/-!
# The component of the Khovanov differential at a crossing

A crossing `c` of a diagram cuts the chains of the diagram into two parts: the chains over the
states with the 0-smoothing at `c`, and the chains over the states with the 1-smoothing at `c`.
The Khovanov differential maps the second part into itself and the first part into the sum of
the two.  Its component from the first part to the second is the sum of the maps of the edges of
the cube that change `c`, with their signs.  Lee's proof that Khovanov homology does not change
under the second Reidemeister move is written with such a component, `d'_{01→11}`.

## Main definitions

* `KhovanovB.differentialComponent R D c`: the component of the differential of `D` from the
  chains over the states with the 0-smoothing at `c` to the chains over the states with the
  1-smoothing at `c`, as one linear map on the chains of `D`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The component of the Khovanov differential of `D` from the part of the chains in which the
crossing `c` has the 0-smoothing to the part in which it has the 1-smoothing, as one linear map
on the chains of `D`.  Its matrix is the matrix of the differential between the enhanced states
with the 0-smoothing at `c` and those with the 1-smoothing at `c`, and is zero elsewhere.  So
the basis vector of an enhanced state with the 0-smoothing at `c` is sent to the part of its
differential that lies over the states with the 1-smoothing at `c`, which is its image under the
map of the edge of the cube that changes `c`, with the sign of that edge; the basis vector of an
enhanced state with the 1-smoothing at `c` is sent to zero.  The differential is the sum of
these components over the crossings.

See more: Lee, An endomorphism of the Khovanov invariant (2005), §2.2.2
Convention: the differential is the sum, over the crossings with the 0-smoothing, of the signed maps of the edges of the cube; this is the summand of the one crossing `c`, for all states at once: the maps of the edges that change `c`, with the signs of the differential, and zero on the chains over the states with the 1-smoothing at `c`. -/
def differentialComponent (R : Type u) [CommRing R] (D : PD) (c : D.Crossing) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    if x.state c = false ∧ y.state c = true then (differentialCoeff D y x : R) else 0)

end KhovanovB
