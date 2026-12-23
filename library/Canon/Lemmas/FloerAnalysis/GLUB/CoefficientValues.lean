/-
Coefficients of a quasilinear expression that have the same values at a point.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap

/-!
# Coefficients with the same values

The derivatives in the value, which coefficients of a quasilinear expression carry along, are
determined by the coefficients themselves.

## Main results

* `FloerAnalysis.GLUB.Coefficients.ae_deriv_eq`: coefficients that agree at a point have the same
  derivatives there.
* `FloerAnalysis.GLUB.Coefficients.norm_sub_self_le`: coefficients are close to themselves.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace FloerAnalysis.GLUB.Coefficients

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Where two coefficients on balls of one radius agree, so do their derivatives. -/
theorem ae_deriv_eq (c c' : Coefficients μ p V) (h : c.radius = c'.radius) :
    ∀ᵐ ω ∂μ, (∀ u, c.a ω u = c'.a ω u) → (∀ u, c.b ω u = c'.b ω u) →
      ∀ z ∈ closedBall (0 : V) c.radius, c.Da ω z = c'.Da ω z ∧ c.Db ω z = c'.Db ω z := by
  filter_upwards [c.ae_hasFDeriv_a, c.ae_hasFDeriv_b, c'.ae_hasFDeriv_a, c'.ae_hasFDeriv_b]
    with ω da db da' db' ha hb z hz
  rw [← h] at da' db'
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : V) c.radius) z :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ((nonempty_ball.2 c.radius_pos).mono ball_subset_interior_closedBall) z hz
  exact ⟨hu.eq (da z hz) ((da' z hz).congr (fun u _ => ha u) (ha z)),
    hu.eq (db z hz) ((db' z hz).congr (fun u _ => hb u) (hb z))⟩

/-- Coefficients are within every distance of themselves. -/
theorem norm_sub_self_le (c : Coefficients μ p V) (ω : Ω) (z : V) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) : ‖c.a ω z - c.a ω z‖ ≤ δ ∧ ‖c.Da ω z - c.Da ω z‖ ≤ δ ∧
      ‖c.Db ω z - c.Db ω z‖ ≤ δ ∧ ‖c.b ω z - c.b ω z‖ ≤ ε := by
  have h : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : V →L[ℝ] G),
      ‖T - T‖ ≤ δ := fun T => by rwa [sub_self, norm_zero]
  exact ⟨h _, h _, h _, by rwa [sub_self, norm_zero]⟩

end FloerAnalysis.GLUB.Coefficients
