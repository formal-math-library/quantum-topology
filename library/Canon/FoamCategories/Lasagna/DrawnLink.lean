/-
Smooth links of Euclidean space with drawn diagrams placed on their projections.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Diagram.Projection

/-!
# Drawn links

A drawn diagram, made of segments, is placed on the projection of a smooth link by an
orientation-preserving homeomorphism of the plane.

## Main definitions

* `FoamCat.CrossingsApart D`: of two consecutive segments one is in no crossing.
* `FoamCat.Draws D L h`: under `h` the diagram `D` is the diagram of the link `L`.
* `FoamCat.DrawnLink`: a smooth link with a drawn diagram on its projection.
-/

open GlFoam
open scoped Manifold ContDiff

namespace FoamCat

/-- The vertical projection `(x, y, z) ↦ (x, y)`. -/
def planeProj (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (x 0, x 1)

/-- The points of a drawn diagram. -/
def diagramSupport (D : DrawnDiagram) : Set (ℝ × ℝ) :=
  ⋃ e, segment ℝ (D.tail e) (D.head e)

/-- The crossings are drawn apart: of two segments that follow each other one takes part in no
crossing, so no two crossings share a corner. -/
def CrossingsApart (D : DrawnDiagram) : Prop :=
  ∀ e e', D.tail e' = D.head e → D.IsPlain e ∨ D.IsPlain e'

/-- The homeomorphism `h`, isotopic to the identity, carries the drawn diagram `D` onto the regular
projection of the link `L`: each segment runs forwards along a piece of a component, consecutive
segments along consecutive pieces, every point of the link is met, and at each crossing the over
segment is the higher branch. -/
def Draws (D : DrawnDiagram) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x) ∧
  (∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) ∧
  ∃ (comp : Fin D.numEdges → Fin n) (u : Fin D.numEdges → ℝ → ℝ),
    (∀ e, ContinuousOn (u e) (Set.Icc 0 1) ∧ StrictMonoOn (u e) (Set.Icc 0 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        planeProj (L (comp e) (u e s)) = h (AffineMap.lineMap (D.tail e) (D.head e) s)) ∧
    (∀ e e', D.tail e' = D.head e → L (comp e') (u e' 0) = L (comp e) (u e 1)) ∧
    (∀ i θ, ∃ e, ∃ s ∈ Set.Icc (0 : ℝ) 1, L i θ = L (comp e) (u e s)) ∧
    ∀ c, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
        AffineMap.lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' →
      L (comp (D.underEdge c)) (u (D.underEdge c) s') 2 <
        L (comp (D.overEdge c)) (u (D.overEdge c) s) 2

/-- A link of `ℝ³` whose projection is a link diagram, with an uncoloured drawn diagram placed on
that projection; the crossings are in the order of their numbers.

See more: mww-invariants-4-manifolds p.11
Convention: the framing is the blackboard one, which the projection determines, so it is no separate datum; a diagram of segments, crossings apart as one can always draw, stands for the smooth one that an orientation-preserving homeomorphism of the plane carries it to, and is part of the object. -/
structure DrawnLink where
  /-- The diagram. -/
  diagram : DrawnDiagram
  /-- All colours are one. -/
  uncoloured : diagram.IsUncoloured
  /-- A plain segment lies between any two crossings. -/
  apart : CrossingsApart diagram
  /-- The number of components. -/
  numComponents : ℕ
  /-- The link. -/
  link : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) numComponents
  /-- The homeomorphism of the plane that places the diagram. -/
  chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  /-- The diagram is drawn on the projection. -/
  draws : Draws diagram link chart

end FoamCat
