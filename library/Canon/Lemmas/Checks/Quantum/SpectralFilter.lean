/-
The filter function of the spectral flow: monotone, bounded by one half, and its integral.
-/
import Canon.Lemmas.Quantum.Lattice.Weights

/-!
# The filter function of a weight

For an even weight `w ≥ 0` of the spectral flow the function `W` of tail integrals is continuous and
decreasing on `[0, ∞)`, and its absolute value is largest at `0`, where it is `1 / 2`.  The integral
of `|W|` is the first absolute moment of `w`.

* `Checks.Quantum.continuousOn_filter`, `Checks.Quantum.antitoneOn_filter`: the half-line.
* `Checks.Quantum.abs_filter_le`: the bound.
* `Checks.Quantum.integral_abs_filter`: the integral.
-/

open MeasureTheory Set Quantum.SpectralFlow

namespace Checks.Quantum

variable {γ : ℝ} {w : ℝ → ℝ}

/-- The tail integral of an integrable function is continuous. -/
theorem continuous_tail (hw : Integrable w) : Continuous fun T => ∫ u in Ioi T, w u := by
  have h : (fun T => ∫ u in Ioi T, w u) =
      fun T => (∫ u in Ioi 0, w u) - ∫ u in (0 : ℝ)..T, w u := funext fun T => by
    rw [← intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := T) hw.integrableOn
      hw.integrableOn, add_sub_cancel_left]
  rw [h]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun a b => hw.intervalIntegrable) 0)

/-- **The filter function is continuous on the half-line.** -/
theorem continuousOn_filter (hw : IsWeight γ w) : ContinuousOn (filter w) (Ici 0) :=
  (continuous_tail hw.integrable).continuousOn.congr fun _ ht => if_pos ht

/-- The absolute value of the filter function is the tail integral from `|t|`. -/
theorem abs_filter_eq (heven : ∀ t, w (-t) = w t) (hnn : ∀ t, 0 ≤ w t) (t : ℝ) :
    |filter w t| = ∫ u in Ioi |t|, w u := by
  have h : ∀ s, 0 ≤ ∫ u in Ioi s, w u := fun s =>
    setIntegral_nonneg measurableSet_Ioi fun u _ => hnn u
  rcases le_or_gt 0 t with ht | ht
  · rw [filter, if_pos ht, abs_of_nonneg (h t), abs_of_nonneg ht]
  · have h1 : ∫ u in Iic t, w u = ∫ u in Ioi (-t), w u := by
      simpa [heven] using integral_comp_neg_Iic t w
    rw [filter, if_neg ht.not_ge, h1, abs_neg, abs_of_nonneg (h _), abs_of_neg ht]

/-- **The filter function of a non-negative weight decreases on the half-line.** -/
theorem antitoneOn_filter (hw : IsWeight γ w) (hnn : ∀ t, 0 ≤ w t) :
    AntitoneOn (filter w) (Ici 0) := fun s hs t ht hst => by
  rw [filter, if_pos (mem_Ici.1 ht), filter, if_pos (mem_Ici.1 hs)]
  exact setIntegral_mono_set hw.integrable.integrableOn (.of_forall hnn)
    (Ioi_subset_Ioi hst).eventuallyLE

/-- **The filter function is largest at the origin.** For a non-negative even weight its absolute
value is at most its value `1 / 2` at `0`. -/
theorem abs_filter_le (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t) (hnn : ∀ t, 0 ≤ w t) :
    filter w 0 = 1 / 2 ∧ ∀ t, |filter w t| ≤ filter w 0 := by
  have h0 : ∫ u in Iic 0, w u = ∫ u in Ioi 0, w u := by
    simpa [heven] using integral_comp_neg_Iic (0 : ℝ) w
  have h1 := hw.integral_eq_one
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hw.integrable.integrableOn
    hw.integrable.integrableOn, h0] at h1
  refine ⟨by rw [filter, if_pos le_rfl]; linarith, fun t => ?_⟩
  rw [abs_filter_eq heven hnn, filter, if_pos le_rfl]
  exact setIntegral_mono_set hw.integrable.integrableOn (.of_forall hnn)
    (Ioi_subset_Ioi (abs_nonneg t)).eventuallyLE

/-- **The integral of the filter function.** For a non-negative even weight with a first absolute
moment the filter function is integrable, and the integral of its absolute value is this moment. -/
theorem integral_abs_filter (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t) (hnn : ∀ t, 0 ≤ w t)
    (hmom : Integrable fun u => |u| * w u) :
    Integrable (filter w) ∧ ∫ t, |filter w t| = ∫ u, |u| * w u := by
  let F : ℝ → ℝ → ℝ := fun t u => {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p => w p.2) (t, u)
  have hset : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
    measurableSet_lt measurable_fst.norm measurable_snd
  have hF0 : ∀ t u, 0 ≤ F t u := fun t u => indicator_nonneg (fun _ _ => hnn _) _
  have hF : ∀ u, (fun t => F t u) = (Ioo (-u) u).indicator fun _ => w u := fun u =>
    funext fun t => by
      by_cases h : |t| < u
      · rw [indicator_of_mem (show t ∈ Ioo (-u) u from abs_lt.1 h)]
        exact indicator_of_mem (s := {p : ℝ × ℝ | |p.1| < p.2}) h _
      · rw [indicator_of_notMem (show t ∉ Ioo (-u) u from fun h' => h (abs_lt.2 h'))]
        exact indicator_of_notMem (s := {p : ℝ × ℝ | |p.1| < p.2}) h _
  have hFt : ∀ t, ∫ u, F t u = |filter w t| := fun t => by
    rw [abs_filter_eq heven hnn, ← integral_indicator measurableSet_Ioi]
    rfl
  have hFu : ∀ u, ∫ t, F t u = (Ioi 0).indicator (fun u => 2 * (u * w u)) u := fun u => by
    rw [hF, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
      smul_eq_mul]
    rcases le_or_gt u 0 with h | h
    · rw [indicator_of_notMem (by simpa using h), max_eq_right (by linarith), zero_mul]
    · rw [indicator_of_mem (mem_Ioi.2 h), max_eq_left (by linarith)]
      ring
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    hw.integrable.aestronglyMeasurable.comp_snd.indicator hset
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff' hmeas).2 ⟨.of_forall fun u => ?_, ?_⟩
    · show Integrable fun t => F t u
      rw [hF]
      exact (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
    · have h : (fun u => ∫ t, ‖Function.uncurry F (t, u)‖) =
          (Ioi 0).indicator fun u => 2 * (u * w u) := funext fun u => by
        rw [← hFu]
        exact integral_congr_ae (.of_forall fun t => Real.norm_of_nonneg (hF0 t u))
      rw [h]
      refine IntegrableOn.integrable_indicator (Integrable.const_mul ?_ 2) measurableSet_Ioi
      exact hmom.integrableOn.congr_fun (fun u hu => by simp only [abs_of_pos (mem_Ioi.1 hu)])
        measurableSet_Ioi
  constructor
  · have h := hint.integral_prod_left
    simp only [Function.uncurry_apply_pair, hFt] at h
    exact (integrable_norm_iff ((aestronglyMeasurable_weightPrimitive hw.integrable).congr
      ((Measure.ae_ne volume 0).mono fun t ht => (filter_eq_sign_mul heven ht).symm))).1 h
  · calc ∫ t, |filter w t| = ∫ t, ∫ u, F t u := by simp only [hFt]
      _ = ∫ u, ∫ t, F t u := integral_integral_swap hint
      _ = 2 * ∫ u in Ioi 0, u * w u := by
        simp only [hFu]
        rw [integral_indicator measurableSet_Ioi, integral_const_mul]
      _ = ∫ u, |u| * w |u| := (integral_comp_abs (f := fun u => u * w u)).symm
      _ = ∫ u, |u| * w u := integral_congr_ae (.of_forall fun u => by
        rcases abs_choice u with h | h <;> simp only [h, heven])

end Checks.Quantum
