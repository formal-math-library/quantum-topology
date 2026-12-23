/-
The topological concordance group of knots in the 3-sphere.
-/
import Canon.Knot.SphereConnectedSum
import Canon.TopManifold.SliceKnot

/-!
# The topological knot concordance group

In the topological category a concordance of knots is a locally flat annulus, and a slice disc is
a locally flat disc in the 4-ball.  The classes of knots under topological concordance form an
abelian group under the connected sum, and the knots in the zero class are the topologically slice
ones.  The group is described here together with the map that sends a knot to its class.

## Main definitions

* `Knot.IsTopologicalConcordanceGroup G c`: the abelian group `G` is the topological concordance
  group, and the map `c` sends a knot of the 3-sphere to its class.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The abelian group `G`, with the map `c` from the knots of the 3-sphere to `G`, is the
**topological knot concordance group**, and `c K` is the class of the knot `K` up to topological,
locally flat concordance:

* every element of `G` is the class of a knot;
* the class of every connected sum of two knots is the sum of their classes;
* the identity element is the class of the topologically slice knots: `c K = 0` exactly when `K`
  bounds a locally flat disc in the 4-ball.

So two knots have the same class exactly when a connected sum of one with the reversed mirror image
of the other is topologically slice.  A locally flat annulus then joins the two knots
(`Knot.IsTopologicalConcordanceGroup.topologicallyConcordant`), and the group of the classes of
knots joined by such annuli, with the sum that the connected sum induces, is this group
(`Knot.IsTopologicalConcordanceGroup.of_topologicallyConcordant`).

See more: cot-knot-concordance-whitney p.3 ; livingston-survey-knot-concordance p.4
Convention: equality of classes is that the sum of one knot with the reversed mirror image of the other is slice, the usual equivalent of an annulus between the two; slice discs are locally flat, as on the first page. Knots are smooth parametrized knots: every tame knot is isotopic to one. -/
structure IsTopologicalConcordanceGroup (G : Type*) [AddCommGroup G]
    (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G) : Prop where
  /-- Every element of the group is the class of a knot. -/
  surjective : Function.Surjective c
  /-- The class of a knot is zero exactly when the knot is topologically slice. -/
  map_eq_zero_iff : ∀ K, c K = 0 ↔ TopManifold.IsTopologicallySliceKnot K.carrier
  /-- The class of a connected sum of two knots is the sum of their classes. -/
  map_connectedSum : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → c K = c K₁ + c K₂

end Knot
