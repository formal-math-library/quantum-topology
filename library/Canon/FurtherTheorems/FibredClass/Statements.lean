/-
The real fibred classes of a 3-manifold fill the open cones over faces of the Thurston norm ball:
statements.
-/
import Canon.Analysis.Convex.SeminormFace
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ThurstonSeminorm
import Canon.Manifold3.ToroidalBoundary
import Canon.FurtherTheorems.FibredClass
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Real fibred classes and the Thurston norm ball: statements

* `FurtherTheorems.FibredClass.setOf_isFibred_eq_iUnion`: the classes of `H¹(N; ℝ)` represented by
  non-degenerate closed one-forms fill the open cones over finitely many top-dimensional faces of
  the Thurston norm ball.
* `FurtherTheorems.FibredClass.setOf_isFibred_eq_iUnion_of_isIrreducible`: the same for irreducible
  manifolds with empty or toroidal boundary.
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

/-- **The real fibred classes fill the open fibred cones** (Thurston).  Let `N` be a compact,
connected, orientable 3-manifold whose Thurston norm is not identically zero.  There are finitely
many top-dimensional faces `F₁, …, F_k` of the Thurston norm ball, possibly none, such that a class
in `H¹(N; ℝ)` is represented by a non-degenerate closed one-form if and only if it lies in the
open cone over one of them.

Catalogue: qt-thm-w-part-thurston-norm-fibred-faces-5 -/
theorem setOf_isFibred_eq_iUnion
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (p ≠ 0 → ∃ 𝓕 : Set (Set (RealFirstCohomology N x₀)), 𝓕.Finite ∧
        (∀ F ∈ 𝓕, p.IsTopDimensionalFace F) ∧
        {v | IsFibred v} = ⋃ F ∈ 𝓕, Seminorm.openConeOver F) := sorry

/-- **The real fibred classes fill the open fibred cones**, for irreducible manifolds (Thurston).
Let `M` be a compact, connected, orientable, irreducible 3-manifold with empty or toroidal boundary
whose Thurston norm is not identically zero.  There are finitely many top-dimensional faces
`F₁, …, F_k` of the Thurston norm ball, possibly none, such that the set of the fibred classes in
`H¹(M; ℝ)`, those represented by closed one-forms without zeros, also when restricted to the
boundary, is the union of the open cones over them.

Catalogue: qt-thm-w-part-thurston-norm-fibred-faces-2 -/
theorem setOf_isFibred_eq_iUnion_of_isIrreducible
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hM : IsIrreducible M) (hb : HasToroidalBoundary M)
    (x₀ : M) :
    ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
      (p ≠ 0 → ∃ 𝓕 : Set (Set (RealFirstCohomology M x₀)), 𝓕.Finite ∧
        (∀ F ∈ 𝓕, p.IsTopDimensionalFace F) ∧
        {v | IsFibred v} = ⋃ F ∈ 𝓕, Seminorm.openConeOver F) := sorry

end FurtherTheorems.FibredClass
