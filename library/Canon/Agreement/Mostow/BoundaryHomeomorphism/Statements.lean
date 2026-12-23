import Canon.Agreement.Mostow.QuasiConformal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extension of a quasi-conformal map of a ball to the closed ball
-/

namespace RefAgreement.Mostow

/-- A quasi-conformal homeomorphism of a Euclidean open ball onto itself extends to a
homeomorphism of the closed ball onto itself.

Catalogue: qt-thm-w-ref-add-boundaryhomeomorphism -/
theorem boundaryHomeomorphism (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (φ : Metric.ball c r ≃ₜ Metric.ball c r) (hφ : IsQuasiConformal φ) :
    ∃ Φ : Metric.closedBall c r ≃ₜ Metric.closedBall c r, ∀ x : Metric.ball c r,
      (Φ ⟨x, Metric.ball_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = φ x := sorry

end RefAgreement.Mostow
