/-
Vortex sections with a small mass have no zeros.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.SeibergWitten.MovingPath.ChartIntegral

/-!
# Small masses have no zeros

The zeros of a vortex section are a thick curve, and its mass in a ball about one of its points is
at least a multiple of the square of the radius. The mass is bounded by the defect of the section.

## Main result

* `EmbeddedContact.exists_le_norm_sq_of_integral_le`: where the defect is small the section is long.
-/

open MeasureTheory Metric Set

namespace EmbeddedContact

/-- **Small masses have no zeros**: if the mass of a vortex section in a ball is small against the
square of the radius, the section is not small at the centre. -/
theorem exists_le_norm_sq_of_integral_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ J r U w A, C ≤ r → IsOpen U →
    IsNearlyStandard J K U → IsVortexSection J K r U w A → ∀ p s, C / √r ≤ s → s ≤ C⁻¹ →
      closedBall p s ⊆ U → C * ∫ x in ball p s, r * |1 - ‖w x‖ ^ 2| ≤ s ^ 2 →
        3 / 4 ≤ ‖w p‖ ^ 2 := by
  obtain ⟨K₁, hK₁⟩ := exists_isThickCurve_of_isVortexSection K
  obtain ⟨C, hC, h⟩ := exists_sq_le_integral_norm (max K K₁)
  set D := 4 * (32 * K ^ 2 + |K|)
  have hD : 0 ≤ D := by positivity
  refine ⟨C + |K₁| + C * D + 1, by positivity, fun J r U w A hr hU hJ hw p s hs hsC hB hm => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  by_contra! hp
  have hCD := mul_nonneg hC.le hD
  have hT := hK₁ J r U w A (by linarith [le_abs_self K₁]) hU hJ hw
  have h1 := h J (1 / √r) U _ _ (by positivity) (hJ.of_le (le_max_left _ _))
    (hT.of_le (by positivity) (le_max_right _ _)) p hp s (by
      rw [mul_one_div]
      refine le_trans ?_ hs
      gcongr
      linarith [abs_nonneg K₁]) (hsC.trans (inv_anti₀ hC (by linarith [abs_nonneg K₁]))) hB
  have h2 : IntegrableOn (fun x => r * |1 - ‖w x‖ ^ 2|) (ball p s) :=
    (((continuousOn_const.sub ((hw.contDiffOn.continuousOn.mono hB).norm.pow 2)).abs.const_smul
      r).integrableOn_compact (isCompact_closedBall p s)).mono_set ball_subset_closedBall
  have h3 : ∫ x in ball p s, ‖windingForm w A x‖ ≤ D * ∫ x in ball p s, r * |1 - ‖w x‖ ^ 2| := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (h2.const_mul D)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
    refine (hw.norm_windingForm_le_mul hU hr0 (hB (ball_subset_closedBall hx))).trans ?_
    dsimp only [D]
    gcongr
    exact le_abs_self K
  have h4 : 0 ≤ ∫ x in ball p s, r * |1 - ‖w x‖ ^ 2| := integral_nonneg fun x => by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hC.le, mul_nonneg hC.le h4, mul_nonneg (abs_nonneg K₁) h4,
    pow_pos hs0 2]

end EmbeddedContact
