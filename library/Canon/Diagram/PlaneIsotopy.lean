/-
Isotopy of plane diagrams.
-/
import Canon.Knot.SmoothAmbient
import Canon.Diagram.Plane

/-!
# Plane isotopy of diagrams

Two plane diagrams are regarded as the same picture when an ambient isotopy of the plane carries
the curves of one onto the curves of the other, with their overcrossings.  A plane diagram is given
as a family of numbered, directed curves.  The numbering is not part of the picture, so the isotopy
may carry the curves in any order.  The directions are part of the picture for diagrams of oriented
links and are disregarded for diagrams of unoriented links.

## Main definitions

* `Diagram.PlaneDiagram.PlaneIsotopic D D'`: an ambient isotopy of the plane carries the curves of
  `D` onto the curves of `D'`, with their directions and their overcrossings.
* `Diagram.PlaneDiagram.UnorientedPlaneIsotopic D D'`: the same, without regard to the directions
  of the curves.
* `Diagram.PlaneDiagram.NumberedIsotopic D D'`: the isotopy carries the `i`-th curve of `D` onto
  the `i`-th curve of `D'` for every `i`; the two relations above are stated through this one.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The map `φ` of the parameter line is the lift of an orientation preserving diffeomorphism of
the circle `ℝ / 2πℤ`: it is smooth, commutes with the shift by `2π`, and its derivative is
positive. -/
def IsCircleReparam (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, 0 < deriv φ t

namespace PlaneDiagram

variable {n : ℕ}

/-- An ambient isotopy of the plane carries the diagram `D` to the diagram `D'` curve by curve:
there are a smooth family of diffeomorphisms `ψ t` of the plane with `ψ 0` the identity and, for
each component, an orientation preserving change of parameter `φ i` of the circle, such that
`ψ 1 (D i (φ i t)) = D' i t` for all `i` and `t`, and such that the overcrossings of `D'` are the
images of the overcrossings of `D`.  The `i`-th curve of `D` goes to the `i`-th curve of `D'`, with
its direction. -/
def NumberedIsotopic (D D' : PlaneDiagram n) : Prop :=
  ∃ φ : Fin n → ℝ → ℝ, (∀ i, IsCircleReparam (φ i)) ∧
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) (fun x : Fin n × ℝ => D' x.1 x.2) ∧
    ∀ i t, D'.IsOver i t ↔ D.IsOver i (φ i t)

/-- Two plane diagrams are plane isotopic if an ambient isotopy of the plane carries the curves of
the first onto the curves of the second, with their directions and their overcrossings: for some
bijection `σ` between the components there are a smooth family of diffeomorphisms `ψ t` of the
plane with `ψ 0` the identity and orientation preserving changes of parameter `φ i` of the circles
such that `ψ 1 (D (σ i) (φ i t)) = D' i t` for all `i` and `t`, and the overcrossings of `D'` are
the images of the overcrossings of `D`.  The directions of the curves are kept; the numbering need
not be.

See more: coward-lackenby-upper-bound p.1
See more: cdm-vassiliev-book p.21
Convention: the curves are directed and the isotopy keeps the directions, as for diagrams of oriented links; the numbering of the curves is not part of a diagram, so the isotopy may carry them in any order; `UnorientedPlaneIsotopic` disregards the directions. -/
def PlaneIsotopic (D D' : PlaneDiagram n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (D.reindex σ).NumberedIsotopic D'

/-- Two plane diagrams are plane isotopic as diagrams without directions if the first, with the
directions of some of its curves reversed, is plane isotopic to the second: an ambient isotopy of
the plane carries the curves of the first onto the curves of the second, in some order and each in
one of its two directions, with their overcrossings.

See more: coward-lackenby-upper-bound p.1
Convention: a diagram without directions is given by the same curves with any choice of directions; two of them are the same when the relation holds for one choice, and then it holds for every choice. -/
def UnorientedPlaneIsotopic (D D' : PlaneDiagram n) : Prop :=
  ∃ ε : Fin n → Bool, (D.reorient ε).PlaneIsotopic D'

end PlaneDiagram

end Diagram
