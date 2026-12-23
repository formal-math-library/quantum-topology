/-
Meridian circles of a component of a link in a 3-manifold, as subsets.
-/
import Canon.InstantonFloer.Meridian

/-!
# Meridian circles

A meridian circle of a component of a link is the boundary of a disc that the component crosses
once and the rest of the link misses.

## Main definition

* `Knot.Link.IsMeridianCircle L i c`: the subset `c` is a meridian circle of the `i`-th component
  of the link `L`.
-/

open scoped Manifold

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The subset `c` of a 3-manifold is a meridian circle of the `i`-th component of the link `L`: it
is the boundary circle of an embedded disc which that component crosses transversely at one point,
the centre, and which the link does not meet elsewhere.

Only the circle is recorded.  In an oriented 3-manifold one of its two directions has linking
number `1` with the component; `SingularInstanton.MeridianDisk.orientedArcLink` is the link with
the circle added in that direction.

See more: purcell-hyperbolic-knot-theory p.121
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.363.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §8.10, Proposition 8.50; Purcell, Hyperbolic
Knot Theory, arXiv:2002.12652, Definition 11.4
Convention: the circle is a subset, without parametrisation or orientation; the disc it bounds is a meridian disk over any point of the component, of any size (in `ℝ³` these circles are the boundaries of the fibre discs of the smooth tubes of the whole link); any number of components, any 3-manifold. -/
def Link.IsMeridianCircle (L : Link (𝓡 3) M n) (i : Fin n) (c : Set M) : Prop :=
  ∃ (t : ℝ) (v : TangentSpace (𝓡 3) (L i t)) (D : SingularInstanton.MeridianDisk L i t v),
    c = D '' Metric.sphere 0 1

end Knot
