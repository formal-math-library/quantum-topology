/-
Graph knots.
-/
import Canon.Knot.Sphere
import Canon.Knot.Tube
import Canon.Manifold3.GraphManifold

/-!
# Graph knots

A graph knot is a knot in the 3-sphere whose exterior is a graph manifold: it falls into Seifert
fibred pieces when it is cut along a family of tori.  The torus knots are graph knots, with no
torus at all, and so are their cables and connected sums; hyperbolic knots are not.

## Main definition

* `FurtherTheorems.IsGraphKnot K`: the knot `K` is a graph knot.
-/

open scoped Manifold

namespace FurtherTheorems

/-- The knot `K` in the 3-sphere is a **graph knot**: its exterior, which is the sphere without an
open tubular neighbourhood of `K`, is a graph manifold.  So there are finitely many disjoint tori
in the exterior, possibly none, that cut it into Seifert fibred pieces.  Any two tubular
neighbourhoods of `K` have homeomorphic exteriors, so it does not matter which one is taken.

That the graph knots are the knots with Gromov volume zero is a theorem and is not part of the
notion.

See more: motegi-takata-slope-graph-knots p.2
Convention: the knot is smooth; the tori are the JSJ tori of the exterior, as in `Manifold3.IsGraphManifold`. -/
def IsGraphKnot (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ T : Knot.Tube K, Manifold3.IsGraphManifold ↥T.exterior

end FurtherTheorems
