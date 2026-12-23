/-
Isometries of hyperbolic space preserve its volume.
-/
import Canon.Geometry.Hyperbolic.RegularSimplex
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Invariance of hyperbolic volume

The statement that the isometries of the upper half-space model of hyperbolic space preserve the
measure `dx dy dz / z³`.
-/

namespace Export.Manifold

open MeasureTheory

/-- A bijection `φ` of the upper half-space `H³` which preserves the hyperbolic distance preserves
the hyperbolic volume `μ`: it is measure preserving, that is, `μ (φ⁻¹ A) = μ A` for every Borel
set `A`, and the image measure of `μ` under `φ` is `μ`.

Catalogue: qt-thm-w-export-measurepreserving-isometryequiv -/
theorem measurePreserving_isometryEquiv (φ : UpperHalfSpace ≃ UpperHalfSpace)
    (hφ : ∀ p q, UpperHalfSpace.hyperbolicDist (φ p) (φ q) =
      UpperHalfSpace.hyperbolicDist p q) :
    MeasurePreserving φ UpperHalfSpace.hyperbolicMeasure UpperHalfSpace.hyperbolicMeasure ∧
      (∀ A : Set UpperHalfSpace, MeasurableSet A →
        UpperHalfSpace.hyperbolicMeasure (φ ⁻¹' A) = UpperHalfSpace.hyperbolicMeasure A) ∧
      Measure.map φ UpperHalfSpace.hyperbolicMeasure = UpperHalfSpace.hyperbolicMeasure := sorry

end Export.Manifold
