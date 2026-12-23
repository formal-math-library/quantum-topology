/-
The volume of the support of a thick curve.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume of thick curves

The points whose balls of a fixed radius carry at least a given mass have small volume, because the
masses of all these balls add up to the total mass times the volume of one ball.  For a thick curve
of width `ε` this bounds the volume of its support by `ε ^ 2` times its mass.

## Main results

* `EmbeddedContact.mul_measure_le_lintegral`: points whose balls carry a given mass.
* `EmbeddedContact.exists_volume_le`: the volume of the support of a thick curve.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace EmbeddedContact

/-- The points whose balls of radius `r` carry at least the mass `c` have small measure. -/
theorem mul_measure_le_lintegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) (r : ℝ) (c : ℝ≥0∞) :
    c * μ {x | c ≤ ∫⁻ q in ball x r, f q ∂μ} ≤ μ (ball 0 r) * ∫⁻ q, f q ∂μ := by
  have hm : Measurable fun z : E × E => (ball z.1 r).indicator f z.2 :=
    (hf.comp measurable_snd).indicator
      (s := {z : E × E | dist z.2 z.1 < r}) (measurableSet_lt (by fun_prop) measurable_const)
  have hb (x : E) : ∫⁻ q in ball x r, f q ∂μ = ∫⁻ q, (ball x r).indicator f q ∂μ :=
    (lintegral_indicator measurableSet_ball f).symm
  simp only [hb]
  refine (mul_meas_ge_le_lintegral hm.lintegral_prod_right' c).trans_eq ?_
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hf]
  refine lintegral_congr fun q => ?_
  have h (x : E) : (ball x r).indicator f q = (ball q r).indicator (fun _ => f q) x := by
    simp only [indicator, mem_ball, dist_comm]
  simp only [h]
  rw [lintegral_indicator measurableSet_ball, setLIntegral_const, mul_comm,
    Measure.addHaar_ball_center]

/-- **The volume** of the set `Z` is bounded by the mass. -/
theorem exists_volume_le (K : ℝ) : ∃ C, ∀ J ε U Z τ, 0 < ε → IsThickCurve J K ε U Z τ →
    ∀ p s, 0 ≤ s → closedBall p (s + C * ε) ⊆ U →
      volume.real (Z ∩ ball p s) ≤ C * ε ^ 2 * ∫ q in ball p (s + C * ε), ‖τ q‖ := by
  set V := volume.real (ball (0 : ℂ × ℂ) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨|K| + |K| ^ 5 * V, fun J ε U Z τ hε h p s hs hU => ?_⟩
  set C := |K| + |K| ^ 5 * V
  have hC : |K| ≤ C := le_add_of_nonneg_right (by positivity)
  have hI : 0 ≤ ∫ q in ball p (s + C * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
  have hr : K * ε ≤ C * ε := by gcongr; exact (le_abs_self K).trans hC
  have hmass (x) (hx : x ∈ Z ∩ ball p s) : ε ^ 2 ≤ K * ∫ q in ball x (K * ε), ‖τ q‖ :=
    h.le_integral x hx.1 ((closedBall_subset_closedBall' (by linarith [mem_ball.1 hx.2])).trans hU)
  rcases (Z ∩ ball p s).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0, measureReal_empty]
    have := (abs_nonneg K).trans hC
    positivity
  have hK : 0 < K := by
    by_contra hK
    have h1 := hmass x₀ hx₀
    have h2 : 0 ≤ ∫ q in ball x₀ (K * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
    nlinarith [sq_pos_of_pos hε]
  have hτ : ContinuousOn τ (closedBall p (s + C * ε)) := h.contDiffOn.continuousOn.mono hU
  have hint : IntegrableOn τ (ball p (s + C * ε)) :=
    (hτ.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hf : Measurable ((ball p (s + C * ε)).indicator fun q => ‖τ q‖ₑ) := by
    classical
    rw [← piecewise_eq_indicator]
    exact (hτ.mono ball_subset_closedBall).enorm.measurable_piecewise continuousOn_const
      measurableSet_ball
  have hsub : Z ∩ ball p s ⊆ {x | ENNReal.ofReal (ε ^ 2 / K) ≤
      ∫⁻ q in ball x (K * ε), (ball p (s + C * ε)).indicator (fun q => ‖τ q‖ₑ) q} := fun x hx => by
    have hb : ball x (K * ε) ⊆ ball p (s + C * ε) :=
      ball_subset_ball' (by linarith [mem_ball.1 hx.2])
    have e : ∫⁻ q in ball x (K * ε), (ball p (s + C * ε)).indicator (fun q => ‖τ q‖ₑ) q =
        ∫⁻ q in ball x (K * ε), ‖τ q‖ₑ :=
      setLIntegral_congr_fun measurableSet_ball fun q hq => indicator_of_mem (hb hq) _
    rw [mem_ofPred_eq, e, ← ofReal_integral_norm_eq_lintegral_enorm (hint.mono_set hb)]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' hK).2 (hmass x hx))
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have key := (mul_le_mul_right (measure_mono hsub) _).trans
    (mul_measure_le_lintegral volume hf (K * ε) (ENNReal.ofReal (ε ^ 2 / K)))
  rw [lintegral_indicator measurableSet_ball, ← ofReal_integral_norm_eq_lintegral_enorm hint,
    Measure.addHaar_ball volume 0 (by positivity)] at key
  have key' := ENNReal.toReal_mono (by finiteness) key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI, Module.finrank_prod,
    Complex.finrank_real_complex] at key'
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at key'
  change ε ^ 2 / K * volume.real (Z ∩ ball p s) ≤ (K * ε) ^ 4 * V * _ at key'
  rw [div_mul_eq_mul_div, div_le_iff₀ hK] at key'
  have hC' : K ^ 5 * V ≤ C := by
    rw [← abs_of_pos hK]
    exact le_add_of_nonneg_left (abs_nonneg _)
  refine le_of_mul_le_mul_left (key'.trans ?_) (pow_pos hε 2)
  calc _ = ε ^ 2 * (K ^ 5 * V * ε ^ 2 * ∫ q in ball p (s + C * ε), ‖τ q‖) := by ring
    _ ≤ _ := by gcongr

end EmbeddedContact
