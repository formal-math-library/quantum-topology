/-
Exteriors of knots in the 3-sphere: complements of open tubular neighbourhoods.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Knot exteriors

The `3`-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`, and a knot is identified here
with its image, a subset `K` of the sphere.  An open tubular neighbourhood of `K` is the open unit
disc bundle `ν (S¹ × {‖w‖ < 1})` of an open embedding `ν` of `S¹ × ℂ` into the sphere that maps
the core circle `S¹ × {0}` onto `K`.  An exterior of `K` is the complement of such a
neighbourhood.  It contains the boundary torus `ν (S¹ × {‖w‖ = 1})`, and it is a compact
`3`-manifold with that torus as its boundary.

## Main definitions

* `Knot.IsExterior K E`: the subset `E` of the `3`-sphere is an exterior of `K`.
-/

namespace Knot

/-- A subset `E` of the `3`-sphere is an *exterior* of the subset `K` (a knot) if `E = S³ ∖ U`
for an open tubular neighbourhood `U` of `K`: there is an open embedding `ν` of `S¹ × ℂ` into the
sphere that maps the core circle `S¹ × {0}` onto `K`, and `E` is the complement of the image `U`
of the open solid torus `S¹ × {w | ‖w‖ < 1}`.

Here `S¹` is the unit circle and the `3`-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.
The neighbourhood `U` is the interior of the embedded solid torus `ν (S¹ × {w | ‖w‖ ≤ 1})` with
core `K`, and the exterior contains the boundary torus of this solid torus.  Only a subset `K`
that is the core of such an embedding has an exterior.  The exterior depends on the neighbourhood
that is removed, so this is a relation between `K` and `E`.

See more: standard textbooks
See more: purcell-hyperbolic-knot-theory p.14
Convention: an open tubular (regular) neighbourhood of K is the open unit disc bundle of an open topological embedding of S¹ × ℂ into the 3-sphere with core K, so its closure is a solid torus S¹ × D² with a collar; K is a subset, not a parametrised circle, and no smoothness is asked.
-/
def IsExterior (K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ ν : Circle × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Topology.IsOpenEmbedding ν ∧ ν '' {p | p.2 = 0} = K ∧ E = (ν '' {p | ‖p.2‖ < 1})ᶜ

end Knot
