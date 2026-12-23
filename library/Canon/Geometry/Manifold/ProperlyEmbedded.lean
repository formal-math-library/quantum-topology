import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Properly embedded submanifolds

A smooth submanifold `A` of a smooth manifold `M`, both possibly with boundary, is properly
embedded when `A ∩ ∂M = ∂A`: the boundary of `A` lies in the boundary of `M` and `A` meets the
boundary of `M` nowhere else. The submanifold is given by its inclusion, a smooth embedding
`f : A → M`, so that the condition reads `f ⁻¹' ∂M = ∂A`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {A M : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace M] [ChartedSpace H' M]

/-- Let `M` and `A` be smooth manifolds, possibly with boundary, and let `f : A → M` be a smooth
embedding, so that `A` is a smooth submanifold of `M`. The submanifold is properly embedded in
`M` when the points of `A` lying on the boundary of `M` are exactly the boundary points of `A`,
that is `f ⁻¹' ∂M = ∂A`: the boundary of `A` sits inside the boundary of `M`, and the interior
of `A` is disjoint from the boundary of `M`. Neither `M` nor `A` is required to be compact, and
`A` is not required to be connected.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.314.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §1.6.3; Cohen, Bundles,
Manifolds, and Homotopy, Definition 3.11 -/
structure IsProperlyEmbedded [IsManifold I ∞ A] [IsManifold J ∞ M] (f : A → M) : Prop where
  /-- The inclusion of the submanifold is a smooth embedding. -/
  isSmoothEmbedding : IsSmoothEmbedding I J ∞ f
  /-- The submanifold meets the boundary of the ambient manifold exactly in its own boundary. -/
  preimage_boundary : f ⁻¹' J.boundary M = I.boundary A

end Manifold
