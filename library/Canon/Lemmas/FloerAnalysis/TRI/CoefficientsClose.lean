/-
Coefficients on a punctured strip that are close to those of a piece.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients

/-!
# Close coefficients on a punctured strip

Coefficients of a quasilinear expression are close to others when they are so with their
derivatives in the value, and the terms of order zero relative to the value off the core.  They
are close to themselves, and as the derivatives depend on the values alone, coefficients that are
close to `K` are close to all that have the values of `K`.

## Main definitions and results

* `FloerAnalysis.Punctured.AreClose`: coefficients within `δ` of others.
* `FloerAnalysis.Punctured.AreClose.refl`: coefficients are close to themselves.
* `FloerAnalysis.Punctured.AreClose.of_eq`: the second ones may be replaced by equal ones.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Coefficients)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} {C : Finset ℝ}
  {K K' c : Coefficients (puncturedMeasure C) p V} {R₀ r δ : ℝ}

/-- On the ball of radius `r` the coefficients `K` are within `δ` of `c`, relative to the value for
the terms of order zero off the core. -/
def AreClose (K c : Coefficients (puncturedMeasure C) p V) (R₀ r δ : ℝ) : Prop :=
  ∀ᵐ x ∂puncturedMeasure C, ∀ z ∈ closedBall (0 : V) r,
    ‖K.a x z - c.a x z‖ ≤ δ ∧ ‖K.Da x z - c.Da x z‖ ≤ δ ∧ ‖K.Db x z - c.Db x z‖ ≤ δ ∧
      ‖K.b x z - c.b x z‖ ≤ δ * (‖z‖ + (core C R₀).indicator 1 x)

/-- Coefficients are within every bound of themselves. -/
theorem AreClose.refl (c : Coefficients (puncturedMeasure C) p V) (hδ : 0 ≤ δ) :
    AreClose c c R₀ r δ := Eventually.of_forall fun x z _ => by
  simp only [sub_self]
  exact ⟨norm_zero.trans_le hδ, (norm_zero (E := V →L[ℝ] V →L[ℝ] V)).trans_le hδ,
    norm_zero.trans_le hδ, norm_zero.trans_le (mul_nonneg hδ (add_nonneg (norm_nonneg z)
      (indicator_nonneg (fun _ _ => zero_le_one) _)))⟩

/-- Coefficients close to `K'` are close to those with the values of `K'`. -/
theorem AreClose.of_eq (h : AreClose K K' R₀ r δ) (hr : 0 < r) (hK : K'.radius = r)
    (hc : c.radius = r) (heq : ∀ᵐ x ∂puncturedMeasure C, (∀ u, c.a x u = K'.a x u) ∧
      ∀ u, c.b x u = K'.b x u) : AreClose K c R₀ r δ := by
  filter_upwards [h, heq, c.ae_hasFDeriv_a, c.ae_hasFDeriv_b, K'.ae_hasFDeriv_a,
    K'.ae_hasFDeriv_b] with x hx ⟨ea, eb⟩ da db da' db' z hz
  rw [hc] at da db
  rw [hK] at da' db'
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : V) r) z :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ((nonempty_ball.2 hr).mono ball_subset_interior_closedBall) z hz
  rw [ea, eb, hu.eq (da z hz) ((da' z hz).congr (fun u _ => ea u) (ea z)),
    hu.eq (db z hz) ((db' z hz).congr (fun u _ => eb u) (eb z))]
  exact hx z hz

end FloerAnalysis.Punctured
