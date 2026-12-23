/-
Statement: the correction term over the field with two elements of the boundary of a negative
definite four-manifold bounds the squares of Chern classes of `Spin^c` structures on it.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.FloerAnalysis.SpinCFour
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Manifold.OrientedBoundary
import Canon.Manifold3.RationalHomologySphere
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Negative definite fillings over the field with two elements

## Main statement

* `FloerAnalysis.chernSquare_add_le_correctionTermModTwo`: `c₁(s)² + b₂(X) ≤ 4 d(Y, t)` for a
  negative definite filling `X` of a rational homology sphere `Y`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

namespace FloerAnalysis

/-- **Negative definite fillings.**  Let `(Y, o)` be an oriented rational homology three-sphere
with a `Spin^c` structure `t`, and `(X, oX)` a compact smooth negative definite four-manifold,
connected or not, whose oriented boundary is `(Y, o)` by `j`.  For every `Spin^c` structure `s` of
`X` restricting to `t`, the correction term `d` of `(Y, t)` over the field with two elements and
the number `q = c₁(s)²` exist and are unique, and `q + b₂(X) ≤ 4 d`.

Catalogue: qt-thm-w-step-negative-definite-fillings
Convention: negative definiteness is read on rational classes relative to the boundary, which for a rational homology sphere is the form on `H²(X; ℤ)` modulo torsion; `b₂` is the rank of `H²(X; ℤ)`; that both numbers are defined is part of the claim. -/
theorem chernSquare_add_le_correctionTermModTwo
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (oX : Manifold.Orientation (𝓡∂ 4) X) (j : Y → X) (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hbdry : o.IsBoundary j oX) (hX : IsNegativeDefinite oX)
    (s : SpinCStructure oX) (hs : RestrictsTo o j s t) :
    (∃! d, IsCorrectionTermModTwo o t d) ∧ (∃! q, IsChernSquare oX s q) ∧
      ∀ d q, IsCorrectionTermModTwo o t d → IsChernSquare oX s q →
        q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d :=
  sorry

end FloerAnalysis
