/-
Statement: the correction term of the boundary of a negative definite four-manifold is bounded
below by the characteristic classes of its `Spin^c` structures.
-/
import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.AlgebraicTopology.SingularCohomology
import Canon.FloerAnalysis.DefiniteForm
import Canon.FloerAnalysis.SpinCFour
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Manifold.OrientedBoundary
import Canon.Manifold3.Brieskorn
import Canon.Manifold3.RationalHomologySphere
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Negative definite fillings

For a negative definite filling `X` of a rational homology sphere, `c₁(s)² + b₂(X)` is at most
four times the correction term, and this normalisation gives the Poincaré sphere the value `2`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

namespace FloerAnalysis

/-- The bound and the value below hold both for the correction term over the integers and for
the one over the field with two elements.

* Let `(Y, o)` be an oriented rational homology sphere with a `Spin^c` structure `t`, let
  `(X, oX)` be a compact connected negative definite four-manifold whose oriented boundary is
  `(Y, o)`, and let `s` be a `Spin^c` structure of `X` restricting to `t`.  Then
  `H²(X, Y; ℚ) → H²(X; ℚ)` is bijective, `(Y, t)` has exactly one correction term `d` over each
  of the coefficients, the number `c₁(s)²` is defined and unique, and `c₁(s)² + b₂(X) ≤ 4 d`,
  with `b₂(X)` the rank of `H²(X; ℤ)`.
* For the Brieskorn sphere `Σ(2, 3, 5)`, which as oriented link of its singularity bounds the
  negative definite `E₈` plumbing, either correction term is `2` and nothing else.

Catalogue: qt-thm-w-negative-definite-fillings-bound-the-ozsvathszab
Convention: the Poincaré sphere with the orientation of the `E₈` boundary is taken as `Σ(2, 3, 5)` with the orientation of the link; negative definiteness is read on the rational classes that lift relative to the boundary, the same as on `H²(X; ℤ)` modulo torsion here.
First proved or stated (we believe): Ozsváth, Szabó (2003), Absolutely graded Floer homologies and intersection forms for four-manifolds with boundary. -/
theorem correctionTerm_bound_of_isNegativeDefinite :
    (∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y) (t : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
        (oX : Manifold.Orientation (𝓡∂ 4) X) (j : Y → X),
        ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j → o.IsBoundary j oX →
        FurtherTheory.HasNegativeDefiniteForm oX →
        ∀ s : SpinCStructure oX, RestrictsTo o j s t →
          Function.Bijective
            (FurtherTheory.relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) ∧
          (∃! d, IsCorrectionTerm o t d) ∧ (∃! d, IsCorrectionTermModTwo o t d) ∧
          (∃! q, IsChernSquare oX s q) ∧
            ∀ d q, IsCorrectionTerm o t d ∨ IsCorrectionTermModTwo o t d →
              IsChernSquare oX s q →
                q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d) ∧
    ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P),
      Manifold3.IsBrieskornManifold ![2, 3, 5] P o →
        ∀ d, (IsCorrectionTerm o t d ↔ d = 2) ∧ (IsCorrectionTermModTwo o t d ↔ d = 2) :=
  sorry

end FloerAnalysis
