/-
A neighbourhood of the support of a thick curve.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Volume

/-!
# Neighbourhoods of thick curves

The points at a distance less than the width from a thick curve have small volume.

* `EmbeddedContact.exists_neighbourhood`
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace EmbeddedContact

/-- The volume of a neighbourhood of the support of a thick curve. -/
theorem exists_neighbourhood (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ J ε U Z τ, 0 < ε → IsOpen U →
    IsThickCurve J K ε U Z τ → IntegrableOn τ U → ∫ p in U, ‖τ p‖ ≤ K →
      ∃ W, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal (C * ε ^ 2) ∧
        ∀ p ∈ Z, closedBall p (K * ε) ⊆ U → ball p ε ⊆ W := by
  set V := volume.real (ball (0 : ℂ × ℂ) 1)
  refine ⟨|K| ^ 2 * (|K| + 1) ^ 4 * V, by positivity, fun J ε U Z τ hε hU h hi hK => ?_⟩
  rcases le_or_gt K 0 with hK₀ | hK₀
  · refine ⟨∅, .empty, by simp, fun p hp hpU => ?_⟩
    have h₁ := h.le_integral p hp hpU
    have h₂ : 0 ≤ ∫ q in ball p (K * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
    nlinarith [sq_pos_of_pos hε]
  rw [abs_of_pos hK₀]
  have hf : Measurable (U.indicator fun q => ‖τ q‖ₑ) := by
    classical
    rw [← piecewise_eq_indicator]
    exact h.contDiffOn.continuousOn.enorm.measurable_piecewise continuousOn_const hU.measurableSet
  have hm : Measurable fun x => ∫⁻ q in ball x ((K + 1) * ε), U.indicator (fun q => ‖τ q‖ₑ) q := by
    have hm : Measurable fun z : (ℂ × ℂ) × ℂ × ℂ =>
        (ball z.1 ((K + 1) * ε)).indicator (U.indicator fun q => ‖τ q‖ₑ) z.2 :=
      (hf.comp measurable_snd).indicator (s := {z : (ℂ × ℂ) × ℂ × ℂ | dist z.2 z.1 < (K + 1) * ε})
        (measurableSet_lt (by fun_prop) measurable_const)
    simp only [← lintegral_indicator measurableSet_ball]
    exact hm.lintegral_prod_right'
  refine ⟨{x | ENNReal.ofReal (ε ^ 2 / K) ≤
    ∫⁻ q in ball x ((K + 1) * ε), U.indicator (fun q => ‖τ q‖ₑ) q}, measurableSet_le
      measurable_const hm, ?_, fun p hp hpU x hx => ?_⟩
  · have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have h₁ := mul_measure_le_lintegral volume hf ((K + 1) * ε) (ENNReal.ofReal (ε ^ 2 / K))
    rw [lintegral_indicator hU.measurableSet, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      Measure.addHaar_ball volume 0 (by positivity)] at h₁
    have h₂ : volume (ball (0 : ℂ × ℂ) 1) = ENNReal.ofReal V := by
      rw [ofReal_measureReal (by finiteness)]
    rw [h₂, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h₁
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (ε ^ 2 / K))
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 (h₁.trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Module.finrank_prod, Complex.finrank_real_complex]
    calc _ ≤ ((K + 1) * ε) ^ (2 + 2) * V * K := by gcongr
      _ = _ := by
        field_simp
        ring
  · have hsub : ball p (K * ε) ⊆ ball x ((K + 1) * ε) :=
      ball_subset_ball' (by linarith [mem_ball'.1 hx])
    have hpU' : ball p (K * ε) ⊆ U := ball_subset_closedBall.trans hpU
    calc ENNReal.ofReal (ε ^ 2 / K) ≤ ENNReal.ofReal (∫ q in ball p (K * ε), ‖τ q‖) :=
          ENNReal.ofReal_le_ofReal ((div_le_iff₀' hK₀).2 (h.le_integral p hp hpU))
      _ = ∫⁻ q in ball p (K * ε), ‖τ q‖ₑ :=
          ofReal_integral_norm_eq_lintegral_enorm (hi.mono_set hpU')
      _ = ∫⁻ q in ball p (K * ε), U.indicator (fun q => ‖τ q‖ₑ) q :=
          setLIntegral_congr_fun measurableSet_ball fun q hq =>
            (indicator_of_mem (hpU' hq) fun q => ‖τ q‖ₑ).symm
      _ ≤ _ := lintegral_mono_set hsub

end EmbeddedContact
