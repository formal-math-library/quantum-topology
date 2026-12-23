/-
An annulus of the plane onto the annulus as a surface.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Rotation
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarModel
import Canon.Lemmas.Surface.AnnulusModel
import Canon.Lemmas.Surface.WajnrybExamples

/-!
# Charts of the annulus

The annulus `1 ≤ ‖z‖ ≤ 2` is a surface with two boundary circles.  Every round annulus about the
origin is carried onto it by a homeomorphism which preserves the orientation inside.

## Main results

* `AdditionalLemmas.Lego.isOfType_annulus`: the type of the annulus.
* `AdditionalLemmas.Lego.exists_annulusChart`: the homeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface BordismPresentation BordismPresentation.Twist

noncomputable section

namespace AdditionalLemmas.Lego

/-- The annulus has two boundary circles. -/
theorem isOfType_annulus : IsOfType AnnulusModel.Annulus 0 2 0 := by
  have h := WajnrybExamples.isOfType_round_annulus one_pos one_lt_two
  have e : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} = AnnulusModel.annulus.carrier :=
    ext fun z => AnnulusModel.mem_carrier.symm
  rwa [e] at h

/-- **Every round annulus about the origin** is carried onto the annulus `1 ≤ ‖z‖ ≤ 2`, with the
orientation. -/
theorem exists_annulusChart {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ κ : ℂ → AnnulusModel.Annulus, ContinuousOn κ (annulus 0 a b) ∧
      BijOn κ (annulus 0 a b) univ ∧
      (∀ z ∈ annulus 0 a b, κ z ∈ (𝓡∂ 2).boundary AnnulusModel.Annulus ↔
        ¬ (a < ‖z - 0‖ ∧ ‖z - 0‖ < b)) ∧
      ∀ z, a < ‖z - 0‖ → ‖z - 0‖ < b →
        PreservesOrientationAt AnnulusModel.eSurface.orientation κ z := by
  have h2 : 0 < 2 * a := by positivity
  obtain ⟨ψ, hc, hb, hbd, -, -, ho⟩ := exists_planarModel AnnulusModel.eSurface (R := b / (2 * a))
    (a := {0}) (div_pos (ha.trans hab) h2) (by simpa [lt_div_iff₀ h2] using hab) (by simp) (by simp)
    isOfType_annulus
  have hn (z : ℂ) : ‖z / (2 * a : ℝ)‖ = ‖z‖ / (2 * a) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le]
  have hm (z : ℂ) : z / (2 * a : ℝ) ∈ Planar.holedDisc (b / (2 * a)) {0} ↔ z ∈ annulus 0 a b := by
    simp only [Planar.holedDisc, annulus, mem_sdiff, mem_closedBall_zero_iff, mem_iUnion,
      Finset.mem_singleton, exists_prop, exists_eq_left, mem_ball_zero_iff, not_lt, hn, sub_zero,
      div_le_div_iff_of_pos_right h2, mem_ofPred_eq, le_div_iff₀ h2, and_comm (a := ‖z‖ ≤ b)]
    rw [one_div, inv_mul_cancel_left₀ two_ne_zero]
  have hm' (z : ℂ) : z / (2 * a : ℝ) ∈ Planar.openHoledDisc (b / (2 * a)) {0} ↔
      a < ‖z - 0‖ ∧ ‖z - 0‖ < b := by
    simp only [Planar.openHoledDisc, mem_sdiff, mem_ball_zero_iff, mem_iUnion,
      Finset.mem_singleton, exists_prop, exists_eq_left, mem_closedBall_zero_iff, not_le, hn,
      sub_zero, div_lt_div_iff_of_pos_right h2, lt_div_iff₀ h2, and_comm (a := ‖z‖ < b)]
    rw [one_div, inv_mul_cancel_left₀ two_ne_zero]
  have h0 : ((2 * a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  have hs : BijOn (fun z : ℂ => z / (2 * a : ℝ)) (annulus 0 a b)
      (Planar.holedDisc (b / (2 * a)) {0}) :=
    ⟨fun z hz => (hm z).2 hz, fun z _ w _ e => (div_left_inj' h0).1 e, fun w hw =>
      ⟨w * (2 * a : ℝ), (hm _).1 (by rwa [mul_div_cancel_right₀ _ h0]), mul_div_cancel_right₀ _ h0⟩⟩
  refine ⟨fun z => ψ (z / (2 * a : ℝ)), hc.comp (by fun_prop) hs.mapsTo, hb.comp hs,
    fun z hz => (hbd _ ((hm z).2 hz)).trans (not_congr (hm' z)), fun z h₁ h₂ => ?_⟩
  exact (ho _ ((hm' z).2 ⟨h₁, h₂⟩)).comp_right (g := fun z : ℂ => z / (2 * a : ℝ))
    (Complex.isOrientationPreservingAt_of_hasDerivAt ((hasDerivAt_id z).div_const _)
      (one_div_ne_zero h0) (.of_forall fun w => by fun_prop))

end AdditionalLemmas.Lego
