/-
The concordance group of knots in the 3-sphere.
-/
import Canon.Knot.Concordance
import Canon.Knot.SphereConnectedSum

/-!
# The knot concordance group

Concordance is an equivalence relation on the knots of the 3-sphere.  The connected sum of
knots induces an operation on the set of concordance classes, and with it this set is an
abelian group, the knot concordance group.  The group is described here together with the map
that sends a knot to its class.

## Main definitions

* `Knot.IsConcordanceGroup G c`: the abelian group `G` is the knot concordance group, and the
  map `c` sends a knot of the 3-sphere to its concordance class.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The abelian group `G`, with the map `c` from the knots of the 3-sphere to `G`, is the *knot
concordance group* `Conc(S³)`, and `c K` is the concordance class of the knot `K`:

* every element of `G` is the class of a knot, and two knots have the same class exactly when
  they are concordant, so that `c` identifies `G` with the set of concordance classes of knots;
* the class of every connected sum of two knots is the sum of their classes, so that the
  operation of `G` is the one that the connected sum induces on the classes.

Knots are parametrized knots, which orients them.

See more: standard textbooks
Convention: the group is described with its class map, as an abelian group that this map identifies with the set of concordance classes and whose sum is induced by the connected sum; the unit and the inverses are not part of the description. -/
structure IsConcordanceGroup (G : Type*) [AddCommGroup G]
    (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G) : Prop where
  /-- Every element of the group is the class of a knot. -/
  surjective : Function.Surjective c
  /-- Two knots have the same class exactly when they are concordant. -/
  eq_iff_concordant : ∀ K K', c K = c K' ↔ Concordant K K'
  /-- The class of a connected sum of two knots is the sum of their classes. -/
  map_connectedSum : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → c K = c K₁ + c K₂

end Knot
