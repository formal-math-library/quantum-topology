/-
Crossing number of a link in Euclidean 3-space.
-/
import Canon.Diagram.Projection

/-!
# Crossing number

The crossing number of a knot, or of a link, in `ℝ³` is the least number of crossings that a plane
diagram of it can have.

## Main definitions

* `Knot.crossingNumber L`: the crossing number of the link `L`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The crossing number of a link `L` in `ℝ³`: the least number of crossings of a plane diagram of
`L`, the minimum being taken over all plane diagrams of `L`, that is over the vertical projections
of all parametrized links isotopic to `L`.  For a knot (one component) this is the crossing number
of the knot.

See more: cdm-vassiliev-book p.41
See more: cdm-vassiliev-book p.41
See more: tuzun-sikora-jones-unknot p.8
See more: purcell-hyperbolic-knot-theory p.17
Convention: links with any number of components are allowed, the sources treating knots; the infimum of an empty set of natural numbers is `0`, which would be the value for a link without plane diagrams, and there is no such link. -/
noncomputable def crossingNumber {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : ℕ :=
  sInf {c : ℕ | ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L ∧ D.crossingNumber = c}

end Knot
