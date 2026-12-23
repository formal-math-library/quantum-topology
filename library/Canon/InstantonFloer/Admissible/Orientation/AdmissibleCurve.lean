/-
The closed curves that the bundles of instanton homology of a closed 3-manifold are dual to.
-/
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Manifold.Orientation

/-!
# Admissible curves

A hermitian line bundle on a closed oriented 3-manifold is given by the closed curve `w` of zeros of
a section.  Its degree on a closed oriented surface is the number of points in which `w` crosses the
surface, counted with signs.  Instanton homology with `SO(3)` bundles asks for a surface on which
this degree is odd, so that no flat connection is reducible.

Every integral class of dimension two of a closed oriented 3-manifold is that of a regular fibre of
a smooth map to the circle, and this is how the surface is given.

## Main definitions

* `InstantonFloer.Admissible.IsAdmissibleCurve o w`: the curve `w` has a surface of odd degree.
-/

open scoped Manifold ContDiff
open Set Topology

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The set `w` is an admissible curve in the closed oriented smooth 3-manifold `M`: it is the union
of finitely many disjoint smoothly embedded circles, and in every component of `M` it crosses some
closed oriented surface transversely in an odd number of points.  The surface is the fibre over the
regular value `1` of a smooth map `θ` to the circle.

See more: kronheimer-mrowka-knots-sutures-excision p.39 ; kronheimer-mrowka-unknot-detector p.29
Convention: each closed oriented surface is a regular fibre of a map to the circle; the line bundle, and the class `w₂` of the `SO(3)` bundle, are given by the curve dual to them; on several components, each has such a surface; the link of the second source is empty; the orientation of the manifold orients the surface, and the parity does not depend on it -/
@[nolint unusedArguments]
def IsAdmissibleCurve [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
    (_o : Manifold.Orientation I M) (w : Set M) : Prop :=
  ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; I, M⟯),
    (∀ k, IsEmbedding (c k) ∧ ∀ z, mfderiv (𝓡 1) I (c k) z ≠ 0) ∧
    (Pairwise fun k l => Disjoint (range (c k)) (range (c l))) ∧ w = ⋃ k, range (c k) ∧
    ∀ y : M, ∃ θ : C^∞⟮I, M; 𝓡 1, Circle⟯, (∀ x, θ x = 1 → mfderiv I (𝓡 1) θ x ≠ 0) ∧
      (∀ k z, θ (c k z) = 1 → mfderiv (𝓡 1) (𝓡 1) (θ ∘ c k) z ≠ 0) ∧
      Odd {x ∈ w | θ x = 1 ∧ x ∈ connectedComponent y}.ncard

end InstantonFloer.Admissible
