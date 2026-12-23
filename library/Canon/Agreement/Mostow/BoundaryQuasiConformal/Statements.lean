import Canon.Agreement.Mostow.QuasiConformal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The boundary map of a quasi-conformal map of a ball
-/

open MeasureTheory

namespace RefAgreement.Mostow

/-- The map that a `K`-quasi-conformal homeomorphism of an `n`-ball induces on the boundary sphere
is quasi-conformal, and `K'`-quasi-conformal for a `K'` that depends on `n` and `K` alone.

Catalogue: qt-thm-w-ref-add-boundaryquasiconformal -/
theorem boundaryQuasiConformal (n : ℕ) (hn : 2 ≤ n) (K : ℝ) :
    ∃ K' : ℝ, ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (φ : Metric.ball c r ≃ₜ Metric.ball c r)
        (Φ : Metric.closedBall c r ≃ₜ Metric.closedBall c r)
        (ψ : Metric.sphere c r ≃ₜ Metric.sphere c r),
        IsKQuasiConformal
            (Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin n)))) K φ →
        (∀ x : Metric.ball c r,
          (Φ ⟨x, Metric.ball_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = φ x) →
        (∀ x : Metric.sphere c r,
          (Φ ⟨x, Metric.sphere_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = ψ x) →
        IsQuasiConformal ψ ∧
          IsKQuasiConformal (Measure.hausdorffMeasure ((n : ℝ) - 1)) K' ψ := sorry

end RefAgreement.Mostow
