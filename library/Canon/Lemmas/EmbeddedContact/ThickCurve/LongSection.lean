/-
Points where a vortex section is long.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone

/-!
# Points where a section is long

Where a vortex section is short the two-form of its zeros is large. But if the mass of the zeros is
bounded, it grows at most like the square of the radius. So the section cannot be short on a ball
that is large in lengths `1 / √r`.

## Main result

* `EmbeddedContact.exists_lt_norm_sq`: each such ball contains points where the section is long.
-/

open Complex MeasureTheory Metric Set

namespace EmbeddedContact

/-- **A vortex section is long** somewhere near each point, if the mass of its zeros is bounded. -/
theorem exists_lt_norm_sq (K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ ρ K', 0 < ρ ∧ ∀ J r U w A p, K' ≤ r →
    IsOpen U → IsNearlyStandard J K U → IsVortexSection J K r U w A → ball p t ⊆ U →
      ∫ q in ball p t, ‖windingForm w A q‖ ≤ K → ∃ q ∈ ball p (ρ / √r), 5 / 8 < ‖w q‖ ^ 2 := by
  obtain ⟨K₁, hK₁⟩ := exists_isThickCurve_of_isVortexSection K
  obtain ⟨C, hC, h⟩ := exists_integral_norm_le (max K K₁)
  set V := volume.real (ball (0 : ℂ × ℂ) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨s, hs, hst, hsC⟩ : ∃ s > 0, 2 * s < t ∧ s ≤ C⁻¹ :=
    ⟨min (t / 4) C⁻¹, by positivity, by linarith [min_le_left (t / 4) C⁻¹], min_le_right _ _⟩
  set D := 60 * C * K ^ 2 / (V * s ^ 2)
  have hD : 0 ≤ D := by positivity
  set ρ := C + D + 1
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, |K₁| + 64 * K ^ 4 + (ρ / s) ^ 2 + 1, hρ, fun J r U w A p hr hU hJ hw hp hm => ?_⟩
  have hr1 : 1 ≤ r := by
    have : 0 ≤ |K₁| + 64 * K ^ 4 + (ρ / s) ^ 2 := by positivity
    linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hr' : 0 < √r := Real.sqrt_pos.2 hr0
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hK := hw.nonneg hr0 (hp (mem_ball_self ht))
  have hρs : ρ / √r ≤ s := by
    rw [div_le_iff₀ hr', ← div_le_iff₀' hs]
    exact Real.le_sqrt_of_sq_le (by linarith [abs_nonneg K₁])
  have hT := hK₁ J r U w A (by linarith [le_abs_self K₁, sq_nonneg (ρ / s)]) hU hJ hw
  have hB : ball p (ρ / √r) ⊆ ball p t := ball_subset_ball (by linarith)
  have hi : IntegrableOn (fun q => ‖windingForm w A q‖) (ball p t) :=
    Integrable.norm <| IntegrableOn.of_bound measure_ball_lt_top
      ((hT.contDiffOn.continuousOn.mono hp).aestronglyMeasurable measurableSet_ball) _
      (ae_restrict_of_forall_mem measurableSet_ball fun q hq => hT.norm_le q (hp hq))
  by_contra! hq
  have h1 (q) (h : q ∈ ball p (ρ / √r)) : r / 4 ≤ 15 * K * ‖windingForm w A q‖ := by
    have h2 := hw.le_norm_windingForm hJ hU hr0 (hp (hB h)) (hq q h)
    have h3 : 8 * K ^ 2 ≤ √r :=
      Real.le_sqrt_of_sq_le (by linarith [abs_nonneg K₁, sq_nonneg (ρ / s)])
    have h4 := mul_le_mul_of_nonneg_right h3 hr'.le
    rw [Real.mul_self_sqrt hr0.le] at h4
    linarith
  have h2 := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne h1
    ((hi.mono_set hB).const_mul (15 * K))
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h3 : volume.real (ball p (ρ / √r)) = (ρ / √r) ^ 4 * V := by
    rw [Measure.real, Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Module.finrank_prod, finrank_real_complex]
    rfl
  rw [integral_const_mul, h3] at h2
  have h4 := h J (1 / √r) U _ _ (by positivity) (hJ.of_le (le_max_left _ _))
    (hT.of_le (by positivity) (le_max_right _ _)) p (ρ / √r) s (by
      rw [mul_one_div]
      gcongr
      linarith) hρs hsC ((closedBall_subset_ball hst).trans hp)
  rw [div_le_iff₀ (by positivity)] at h4
  have h5 := (setIntegral_mono_set hi (.of_forall fun _ => norm_nonneg _)
    (ball_subset_ball hst.le).eventuallyLE).trans hm
  have h6 : r / 4 * ((ρ / √r) ^ 4 * V) ≤ 15 * K * (C * K / s ^ 2 * (ρ / √r) ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_left (h4.trans (by gcongr)) (by positivity))
  have h7 : (ρ / √r) ^ 2 * r = ρ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hr0.le, div_mul_cancel₀ _ hr0.ne']
  have h8 : ρ ^ 2 ≤ D := by
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := (ρ / √r) ^ 2 / (4 * s ^ 2)) ?_ (by positivity)
    calc
      _ = r / 4 * ((ρ / √r) ^ 4 * V) := by
        rw [← h7]
        field_simp
      _ ≤ _ := h6
      _ = _ := by
        field_simp
        ring
  nlinarith

end EmbeddedContact
