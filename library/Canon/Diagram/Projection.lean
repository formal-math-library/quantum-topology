/-
Plane diagrams as vertical projections of links in Euclidean 3-space.
-/
import Canon.Knot.Basic
import Canon.Diagram.Plane

/-!
# Diagrams of links

A plane diagram is thought of as the picture of a link in `ℝ³` seen from above: the curves are the
projection of the link along the vertical direction, and at each crossing the chosen branch is the
one that lies higher.

## Main definitions

* `Diagram.PlaneDiagram.IsProjectionOf D L`: the diagram `D` is the vertical projection of the
  parametrized link `L` itself.
* `Diagram.PlaneDiagram.IsDiagramOf D L`: the diagram `D` is the vertical projection of some link
  isotopic to `L`.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The vertical projection of Euclidean `3`-space onto the plane: a point `(x, y, z)` goes to
`(x, y)`. -/
def vertProj (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[p 0, p 1]

namespace PlaneDiagram

variable {n : ℕ}

/-- The plane diagram `D` is the projection of the parametrized link `L` in `ℝ³` along the vertical
direction: the `i`-th curve of `D` is the projection `(x, y, z) ↦ (x, y)` of the `i`-th component of
`L`, with the same parameter, and at every crossing of `D` the overcrossing is the branch whose
point on `L` is higher, that is, has the larger coordinate `z`.

See more: cdm-vassiliev-book p.21
Convention: the vertical direction is the third coordinate axis and the diagram is seen from above, so that the plane of the first two coordinates carries its standard orientation. -/
def IsProjectionOf (D : PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (∀ i t, D i t = vertProj (L i t)) ∧
    ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (D.IsOver i s ↔ L j t 2 < L i s 2)

/-- The plane diagram `D` is a diagram of the link `L` in `ℝ³`: it is the vertical projection of a
parametrized link isotopic to `L`.  The components of `D` and of `L` correspond in their numbering
and in their directions.

See more: cdm-vassiliev-book p.21
Convention: the link is read as its isotopy class, as the book announces on this page: D is the vertical projection of some link isotopic to L (of L itself: IsProjectionOf); L is parametrized, with numbered and directed components, and D follows this numbering and these directions. -/
def IsDiagramOf (D : PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    L.IsotopicB L' ∧ D.IsProjectionOf L'

end PlaneDiagram

end Diagram
