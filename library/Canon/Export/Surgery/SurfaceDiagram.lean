/-
Multi-pointed Heegaard diagrams on oriented surfaces, without a three-manifold.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Heegaard diagrams on surfaces

A multi-pointed Heegaard diagram taken by itself: two families of attaching circles and basepoints
on a closed oriented surface.  No three-manifold and no handlebodies are part of the data; the
diagram determines them.

## Main definition

* `Export.IsSurfaceDiagram o g k α β w`: the circles and basepoints form such a diagram.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace Export

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The circles `α`, `β` and the points `w` form a *multi-pointed Heegaard diagram* on the surface
`S` with the orientation `o`: the surface is closed of genus `g`; each family consists of
`g + k - 1` disjoint smoothly embedded circles; at a common point of the families some positive
chart onto the plane has the first family as the horizontal and the second as the vertical axis;
and the `k ≥ 1` basepoints avoid all circles, one in each piece that either family cuts out.

See more: sarkar-wang-algorithm-heegaard-floer p.2
Convention: the diagram is abstract, the three-manifold it presents being no part of the data; a smooth surface with parametrised circles, of which only the images matter. -/
structure IsSurfaceDiagram (o : Manifold.Orientation (𝓡 2) S) (g k : ℕ)
    (α β : Fin (g + k - 1) → Circle → S) (w : Fin k → S) : Prop where
  /-- The surface is closed, of genus `g`. -/
  isOfType : Surface.IsOfType S g 0 0
  /-- There is a basepoint. -/
  basepoint_pos : 0 < k
  /-- The circles of the first family are smoothly embedded. -/
  alpha_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i)
  /-- The circles of the second family are smoothly embedded. -/
  beta_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i)
  /-- The circles of the first family are disjoint. -/
  alpha_disjoint : Pairwise fun i j => Disjoint (range (α i)) (range (α j))
  /-- The circles of the second family are disjoint. -/
  beta_disjoint : Pairwise fun i j => Disjoint (range (β i)) (range (β j))
  /-- The two families are transverse. -/
  transverse : ∀ p ∈ circleSet α ∩ circleSet β,
    ∃ c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S ∧
      (∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 2) c x) ∧
      c.target = univ ∧ p ∈ c.source ∧ c p = 0 ∧
      (∀ x ∈ c.source, x ∈ circleSet α ↔ c x 1 = 0) ∧
      ∀ x ∈ c.source, x ∈ circleSet β ↔ c x 0 = 0
  /-- The basepoints avoid the circles. -/
  basepoint_notMem : ∀ i, w i ∉ circleSet α ∪ circleSet β
  /-- Each component off the first family has exactly one basepoint. -/
  alpha_component : ∀ x ∈ (circleSet α)ᶜ,
    ∃! i, w i ∈ connectedComponentIn (circleSet α)ᶜ x
  /-- Each component off the second family has exactly one basepoint. -/
  beta_component : ∀ x ∈ (circleSet β)ᶜ,
    ∃! i, w i ∈ connectedComponentIn (circleSet β)ᶜ x

end Export
