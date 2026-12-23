import Canon.Jacobi.Diagram
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Jacobi diagrams based on a skeleton

A Jacobi diagram based on a compact oriented 1-manifold and a finite set of labels is a
vertex-oriented uni-trivalent graph each of whose legs carries a label or is attached to an interior
point of the 1-manifold.  Components of the graph without legs are allowed.

## Main definitions

* `Jacobi.SkeletonDiagram`: the Jacobi diagrams based on a skeleton and a set of labels.
* `Jacobi.SkeletonDiagram.degree`: the degree of a diagram.
-/

open scoped Manifold ContDiff

namespace Jacobi

/-- A Jacobi diagram based on `X ∪ Y`, with internal vertices `V` and legs `L`. Here `X`, the
skeleton, is a compact 1-manifold that may have a boundary, with an orientation `o`, and `Y` is a
finite set of labels. The diagram consists of a vertex-oriented uni-trivalent graph `Γ`
(`Jacobi.Diagram`), which the source calls an open Jacobi diagram, and, for each leg of `Γ`, either
a label in `Y` or an interior point of `X` to which the leg is attached; the legs without label are
attached at different points. One label may be carried by several legs, a label need not be used,
and a component of `Γ` may have no leg, such as a theta graph beside the skeleton. The degree of the
diagram is the degree of `Γ` (`Jacobi.SkeletonDiagram.degree`).

See more: standard textbooks
See more: bar-natan-le-thurston-wheels p.7
Convention: the skeleton is a compact Hausdorff smooth 1-manifold with boundary, with charts in the closed half-line, and `o` is an orientation of it (`Manifold.Orientation`): a datum of the skeleton, which the conditions on a diagram do not involve. An open Jacobi diagram is any vertex-oriented uni-trivalent graph, as on p.7; that each component has a leg, as in `Jacobi.OpenDiagram`, is not asked. -/
structure SkeletonDiagram (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 1) X) (Y : Type*) [Finite Y] (V L : Type*)
    extends Diagram V L where
  /-- The label of a leg, or the point of the skeleton to which a leg without label is
  attached. -/
  place : L → X ⊕ Y
  /-- The legs without label are attached to interior points of the skeleton. -/
  isInteriorPoint_of_place : ∀ (l : L) (x : X), place l = Sum.inl x → (𝓡∂ 1).IsInteriorPoint x
  /-- Different legs without label are attached at different points. -/
  eq_of_place : ∀ (l l' : L) (x : X), place l = Sum.inl x → place l' = Sum.inl x → l = l'

/-- The degree of a Jacobi diagram based on `X ∪ Y`: one half of the number of the vertices of its
graph `Γ`, the internal vertices and the legs. Both are finite in number, and their number is
even. -/
noncomputable def SkeletonDiagram.degree {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 1) X} {Y : Type*} [Finite Y] {V L : Type*}
    (_D : SkeletonDiagram X o Y V L) : ℕ :=
  (Nat.card V + Nat.card L) / 2

end Jacobi
