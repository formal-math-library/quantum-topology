/-
Tame knots of the 3-sphere: the subsets with a regular tubular neighbourhood.
-/
import Canon.Knot.Peripheral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tame knots

A knot of the `3`-sphere is often identified with its image, a subset of the sphere.  Such a
subset is *tame* when it has a regular tubular neighbourhood: a solid torus around it of which it
is the core.

* `Knot.IsTame K`: the subset `K` of the `3`-sphere has a tube (`Knot.IsTube`).

For a knot in another `3`-dimensional space, such as the solid torus that holds a pattern, the
existence of a tube is written out with `Knot.IsTube`, which makes sense in every space.
-/

namespace Knot

/-- A subset `K` of the `3`-sphere is a *tame knot* if it has a regular tubular neighbourhood:
some tube `ν` of `K` exists, that is a topological embedding of the solid torus `S¹ × D²` into
the sphere that maps the core circle `S¹ × {0}` onto `K` and whose image is a neighbourhood of
`K`.  By invariance of domain the last condition follows from the other two.

See more: purcell-hyperbolic-knot-theory p.14
Convention: the 3-sphere is the unit sphere of ℝ⁴ about the origin; tame is taken in its tube form, the regular tubular neighbourhood of the cited page, with a topological tube; for a knot of the 3-sphere this is equivalent to being ambient isotopic to a polygon (Bing, Moise). -/
def IsTame (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    IsTube K ν

end Knot
