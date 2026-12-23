/-
The chain map of a fusion move, the saddle between the two smoothings of a crossing.
-/
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.Resolution

/-!
# The saddle map in the Khovanov complex

A link cobordism is presented by a list of diagrams in which consecutive diagrams differ by a
Reidemeister move, by the birth or the death of a circle, or by a fusion move: the two diagrams
agree outside a disc without crossings, in which the first has two arcs and the second has the
two arcs that join the same four end points in the other way.  This is the passage through a
saddle point of the surface.  The two diagrams of a fusion move are the two smoothings of a
crossing put into the disc, and the map which Khovanov's construction gives to the saddle is the
map along the edges of the cube of smoothings that change this crossing: it multiplies the labels
of two circles that the saddle merges, and applies the comultiplication to the label of a circle
that it splits.

## Main definitions

* `KhovanovB.resolvePart R D c e`: the part of a chain of `D` over the enhanced states with the
  smoothing `e` at the crossing `c`, as a chain of the smoothed diagram.
* `KhovanovB.saddleMap R D c`: the map from the chains of `D.resolve c false` to the chains of
  `D.resolve c true`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The part of a chain of `D` over the enhanced states with the smoothing `e` at the crossing
`c`, as a chain of the diagram smoothed at `c`: its value at an enhanced state `x` of the smoothed
diagram is the value of the chain at the enhanced state of `D` with the smoothing `e` at `c` that
restricts to `x`.  There is exactly one such enhanced state, and the value is written as a sum
over all of them. -/
def resolvePart (R : Type u) [CommRing R] (D : PD) (c : D.Crossing) (e : Bool) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState (D.resolve c e) → R) where
  toFun f := fun x => ∑ T : EnhancedState D, if T.state c = e ∧ T.restrict c e = x then f T else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T.state c = e ∧ T.restrict c e = x
    · simp only [if_pos h]
    · simp only [if_neg h, add_zero]
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T.state c = e ∧ T.restrict c e = x
    · simp only [if_pos h]
    · simp only [if_neg h, mul_zero]

/-- The chain map of a fusion move, the passage through a saddle point.  The move is given by a
crossing `c` of a diagram `D`: it goes from the `0`-smoothing `D.resolve c false` of `c` to its
`1`-smoothing `D.resolve c true`.  These two diagrams agree outside a disc around `c`, and in the
disc each has two arcs without crossings, which join the four ends at `c` in the two possible
ways.  The map sends a chain of the first diagram to a chain of the second: it takes the chain
as a chain of `D` (`KhovanovB.resolveIncl`), applies the maps of the edges of the cube of
smoothings of `D` that change `c`, without signs (`KhovanovB.edgeMap`), and reads the result as a
chain of the second diagram.  So where the saddle merges two circles their labels are multiplied
by `m`, where it splits a circle its label is sent to its coproduct under `Δ`, and the labels of
the other circles are kept.

See more: standard textbooks
Convention: a fusion move is given by a code with a crossing in the disc of the move, whose two smoothings are the two diagrams; the complex is taken before the shifts by the numbers of positive and negative crossings, equal for both diagrams when their directions agree at the four ends: no directions enter.
-/
def saddleMap (R : Type u) [CommRing R] (D : PD) (c : D.Crossing) :
    (EnhancedState (D.resolve c false) → R) →ₗ[R] (EnhancedState (D.resolve c true) → R) :=
  resolvePart R D c true ∘ₗ edgeMap R D c ∘ₗ resolveIncl R D c false

end KhovanovB
