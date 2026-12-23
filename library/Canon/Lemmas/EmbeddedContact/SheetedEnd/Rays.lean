/-
Integrals on rays from a singular point.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Separation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rays from a point

Two values of a function with several values that come together at a point have a fixed amount of
energy on each ray from the point, by the inequality of Cauchy and Schwarz.  By polar coordinates
this gives a lower bound for the energy near the point.

## Main results

* `EmbeddedContact.Ends.exists_norm_sub_le_rpow`: limits along a ray.
* `EmbeddedContact.Ends.exists_pos_le_integral`: the energy on a ray.
* `EmbeddedContact.Ends.le_integral_ball_of_polarCoord`: the energy near the point.
-/

open Complex Filter Topology Function Set MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

namespace EmbeddedContact.Ends

/-- A function on an interval whose derivative grows slowly towards an end has a limit there. -/
theorem exists_norm_sub_le_rpow {φ φ' : ℝ → ℂ} {r C a : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (ha : 0 < a)
    (hφ : ∀ t ∈ Ioo 0 r, HasDerivAt φ (φ' t) t ∧ ‖φ' t‖ ≤ C * t ^ (a - 1)) :
    ∃ L, ∀ t ∈ Ioo 0 r, ‖φ t - L‖ ≤ C / a * t ^ a := by
  have hB (s t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => C / a * (t ^ a - s ^ a)) (C * t ^ (a - 1)) t :=
    (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).sub_const _).const_mul (C / a)).congr_deriv
      (by field_simp)
  have h1 (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t < r) : ‖φ t - φ s‖ ≤ C / a * t ^ a := by
    have h2 : ‖φ t - φ s‖ ≤ C / a * (t ^ a - s ^ a) :=
      image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => φ t - φ s) (f' := φ')
        (a := s) (fun u hu => ((hφ u ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩).1.continuousAt.sub
          continuousAt_const).continuousWithinAt)
        (fun u hu => ((hφ u ⟨hs.trans_le hu.1, hu.2.trans ht⟩).1.sub_const _).hasDerivWithinAt)
        (by simp) (fun u hu => (hB s u (hs.trans_le hu.1)).continuousAt.continuousWithinAt)
        (fun u hu => (hB s u (hs.trans_le hu.1)).hasDerivWithinAt)
        (fun u hu => (hφ u ⟨hs.trans_le hu.1, hu.2.trans ht⟩).2) ⟨hst, le_rfl⟩
    refine h2.trans ?_
    gcongr
    exact sub_le_self _ (Real.rpow_nonneg hs.le a)
  have hs0 (k : ℕ) : 0 < r / (k + 2) := by positivity
  have hs1 (k : ℕ) : r / (k + 2) < r := div_lt_self hr
      (lt_add_of_nonneg_of_lt (Nat.cast_nonneg _) one_lt_two)
  have hs2 : Antitone fun k : ℕ => r / (k + 2) := fun k l hkl => by dsimp only; gcongr
  have hs3 : Tendsto (fun k : ℕ => r / (k + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h3 : CauchySeq fun k : ℕ => φ (r / (k + 2)) := by
    refine cauchySeq_of_le_tendsto_0' (fun k => C / a * (r / (k + 2)) ^ a) (fun k l hkl => ?_) ?_
    · rw [dist_eq_norm]
      exact h1 _ _ (hs0 l) (hs2 hkl) (hs1 k)
    · simpa [Real.zero_rpow ha.ne'] using (hs3.rpow_const (Or.inr ha.le)).const_mul (C / a)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h3
  refine ⟨L, fun t ht => le_of_tendsto (tendsto_const_nhds.sub hL).norm ?_⟩
  filter_upwards [hs3.eventually_le_const ht.1] with k hk
  exact h1 _ _ (hs0 k) hk ht.2

/-- The derivative of the logarithm of the norm. -/
theorem hasDerivAt_log_norm {δ : ℝ → ℂ} {δ' : ℂ} {t : ℝ} (h : HasDerivAt δ δ' t) (h0 : δ t ≠ 0) :
    HasDerivAt (fun t => Real.log ‖δ t‖) (⟪δ t, δ'⟫ / ‖δ t‖ ^ 2) t := by
  have h1 := (h.norm_sq.log (by simpa using h0)).div_const 2
  refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [Real.log_pow]

/-- **The energy on a ray** along which two values come together. -/
theorem exists_pos_le_integral {a : ℝ} (ha : 0 < a) : ∃ c > 0, ∀ A r R d : ℝ, 0 < A → 0 < r →
    0 < d → ∀ᶠ T in atTop, ∃ t₀ ∈ Ioo 0 r, ∀ (δ δ' : ℝ → ℂ) (φ : ℝ → ℝ),
      (∀ t ∈ Icc t₀ r, HasDerivAt δ (δ' t) t ∧ ‖δ t‖ ≤ A * t ^ a ∧ δ t ≠ 0) → d ≤ ‖δ r‖ →
      ContinuousOn φ (Icc t₀ r) → (∀ t ∈ Icc t₀ r, t * (T⁻¹ *
        deriv Real.smoothTransition (1 + (Real.log ‖δ t‖ + R) / T) * (‖δ' t‖ / ‖δ t‖) ^ 2) ≤ φ t) →
      c ≤ ∫ t in t₀..r, φ t := by
  obtain ⟨B, hB, hκ⟩ := exists_deriv_smoothTransition_le
  refine ⟨a / (8 * B), by positivity, fun A r R d hA hr hd => ?_⟩
  have h1 : ∀ᶠ T : ℝ in atTop, 1 / 2 < Real.smoothTransition (1 + (Real.log d + R) / T) := by
    have : Tendsto (fun T : ℝ => Real.smoothTransition (1 + (Real.log d + R) / T)) atTop (𝓝 1) := by
      refine (Real.smoothTransition.continuous.tendsto' 1 1 Real.smoothTransition.one).comp ?_
      have h : Tendsto (fun T : ℝ => (Real.log d + R) / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using h.const_add 1
    exact this.eventually_const_lt (by norm_num)
  have h2 : ∀ᶠ T : ℝ in atTop, Real.exp (-(R + T + Real.log A) / a) < r := by
    refine (Real.tendsto_exp_atBot.comp (Tendsto.atBot_div_const ha ?_)).eventually_lt_const hr
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_id))
  have h3 : ∀ᶠ T : ℝ in atTop, (Real.log r + (R + Real.log A) / a) / T ≤ 1 / a :=
    (Tendsto.div_atTop tendsto_const_nhds tendsto_id).eventually_le_const (by positivity)
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with T h1 h2 h3 hT
  refine ⟨_, ⟨Real.exp_pos _, h2⟩, fun δ δ' φ hδ hdr hφc hφ => ?_⟩
  set t₀ := Real.exp (-(R + T + Real.log A) / a) with ht₀
  have ht₀0 : 0 < t₀ := Real.exp_pos _
  have hlog : Real.log t₀ = -(R + T + Real.log A) / a := Real.log_exp _
  let G (t : ℝ) : ℝ := a / (2 * B) * (Real.smoothTransition (1 + (Real.log ‖δ t‖ + R) / T) -
    a / (8 * T) * Real.log t)
  have hG (t : ℝ) (ht : t ∈ Icc t₀ r) : HasDerivAt G (a / (2 * B) *
      (deriv Real.smoothTransition (1 + (Real.log ‖δ t‖ + R) / T) *
        (⟪δ t, δ' t⟫ / ‖δ t‖ ^ 2 / T) - a / (8 * T) * t⁻¹)) t :=
    ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      ((((hasDerivAt_log_norm (hδ t ht).1 (hδ t ht).2.2).add_const R).div_const T).const_add 1)).sub
        ((Real.hasDerivAt_log (ht₀0.trans_le ht.1).ne').const_mul _)).const_mul _
  have hG1 : G r - G t₀ ≤ ∫ t in t₀..r, φ t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le h2.le
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) hφc.integrableOn_Icc
      fun t ht => le_trans ?_ (hφ t (Ioo_subset_Icc_self ht))
    have ht0 : 0 < t := ht₀0.trans ht.1
    have hδ0 : 0 < ‖δ t‖ := norm_pos_iff.2 (hδ t (Ioo_subset_Icc_self ht)).2.2
    have h4 : ⟪δ t, δ' t⟫ / ‖δ t‖ ^ 2 ≤ ‖δ' t‖ / ‖δ t‖ := by
      rw [div_le_div_iff₀ (by positivity) hδ0]
      nlinarith [real_inner_le_norm (δ t) (δ' t), norm_nonneg (δ' t)]
    set κ' := deriv Real.smoothTransition (1 + (Real.log ‖δ t‖ + R) / T)
    have hκ0 : 0 ≤ κ' := deriv_smoothTransition_nonneg _
    have hκB : κ' / B ≤ 1 := (div_le_one hB).2 (hκ _)
    set q := ‖δ' t‖ / ‖δ t‖
    calc _ ≤ a / (2 * B) * (κ' * (q / T) - a / (8 * T) * t⁻¹) := by gcongr
      _ ≤ a / (2 * B) * (κ' * (q / T) - κ' / B * (a / (8 * T) * t⁻¹)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_of_le_one_left (by positivity) hκB) _)
            (by positivity)
      _ ≤ a / (2 * B) * (κ' * (q / T) - κ' / B * (a / (8 * T) * t⁻¹)) +
          κ' / (T * t) * (t * q - a / (4 * B)) ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = _ := by field_simp; ring
  have h5 : Real.smoothTransition (1 + (Real.log ‖δ t₀‖ + R) / T) = 0 := by
    obtain ⟨-, h6, h7⟩ := hδ t₀ ⟨le_rfl, h2.le⟩
    have h8 := Real.log_le_log (norm_pos_iff.2 h7) h6
    rw [Real.log_mul hA.ne' (by positivity), Real.log_rpow ht₀0, hlog,
      mul_div_cancel₀ _ ha.ne'] at h8
    have : (Real.log ‖δ t₀‖ + R) / T ≤ -1 := by
      rw [div_le_iff₀ hT]
      linarith
    exact Real.smoothTransition.zero_of_nonpos (le_sub_iff_add_le'.1 (this.trans (by norm_num)))
  have h6 : 1 / 2 ≤ Real.smoothTransition (1 + (Real.log ‖δ r‖ + R) / T) :=
    h1.le.trans (Real.smoothTransition.monotone (by gcongr))
  have h7 : a / (8 * T) * (Real.log r - Real.log t₀) ≤ 1 / 4 := by
    rw [div_le_iff₀ hT] at h3
    have : Real.log r - Real.log t₀ ≤ 2 * T / a := by
      rw [hlog]
      calc _ = (Real.log r + (R + Real.log A) / a) + T / a := by ring
        _ ≤ 1 / a * T + T / a := by gcongr
        _ = _ := by ring
    calc _ ≤ a / (8 * T) * (2 * T / a) := by gcongr
      _ = _ := by field_simp; norm_num
  refine le_trans ?_ hG1
  calc a / (8 * B) = a / (2 * B) * (1 / 2 - 0 - 1 / 4) := by ring
    _ ≤ a / (2 * B) * (Real.smoothTransition (1 + (Real.log ‖δ r‖ + R) / T) -
        Real.smoothTransition (1 + (Real.log ‖δ t₀‖ + R) / T) -
          a / (8 * T) * (Real.log r - Real.log t₀)) := by
        gcongr
        exact h5.le
    _ = G r - G t₀ := by ring

/-- Points in polar coordinates. -/
theorem add_polarCoord_symm_mem {x : ℝ × ℝ} {r t θ : ℝ} (ht : t ∈ Ioo 0 r) :
    x + polarCoord.symm (t, θ) ∈ ball x r ∧ x + polarCoord.symm (t, θ) ≠ x := by
  constructor
  · rw [mem_ball, dist_self_add_left, polarCoord_symm_apply, Prod.norm_def, norm_mul, norm_mul,
      Real.norm_of_nonneg ht.1.le]
    exact (max_le (mul_le_of_le_one_right ht.1.le (Real.abs_cos_le_one θ))
      (mul_le_of_le_one_right ht.1.le (Real.abs_sin_le_one θ))).trans_lt ht.2
  · intro h
    have h1 : t * Real.cos θ = 0 := by simpa using congr_arg Prod.fst h
    have h2 : t * Real.sin θ = 0 := by simpa using congr_arg Prod.snd h
    nlinarith [Real.cos_sq_add_sin_sq θ, mul_pos ht.1 ht.1]

/-- **Polar coordinates**: a lower bound for the integral on each ray gives one for the integral. -/
theorem le_integral_ball_of_polarCoord {E : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {r s c : ℝ} (hE : ∀ x, 0 ≤ E x)
    (hi : IntegrableOn E (ball x r)) (hc : ∀ x' ∈ ball x r, x' ≠ x → ContinuousAt E x')
    (hs : s < r) (h : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ∃ t₀ ∈ Ioo 0 s,
      c ≤ ∫ t in t₀..s, t * E (x + polarCoord.symm (t, θ))) :
    2 * Real.pi * c ≤ ∫ x' in ball x r, E x' := by
  have hS : MeasurableSet (ball x r \ {x}) := measurableSet_ball.diff (measurableSet_singleton x)
  let g : ℝ × ℝ → ENNReal := (ball x r \ {x}).indicator fun x => ENNReal.ofReal (E x)
  have hg : Measurable g := by
    classical
    have : ContinuousOn (fun x => ENNReal.ofReal (E x)) (ball x r \ {x}) := fun x' hx' =>
      (ENNReal.continuous_ofReal.continuousAt.comp (hc x' hx'.1 hx'.2)).continuousWithinAt
    have h1 : g = (ball x r \ {x}).piecewise (fun x => ENNReal.ofReal (E x)) 0 :=
      piecewise_eq_indicator.symm
    exact h1 ▸ this.measurable_piecewise continuousOn_const hS
  have h1 : ∫⁻ x' in ball x r, ENNReal.ofReal (E x') = ∫⁻ z, g (x + z) := by
    rw [lintegral_add_left_eq_self g x, lintegral_indicator hS]
    exact (setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton x))).symm
  have h2 (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      ENNReal.ofReal c ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal t * g (x + polarCoord.symm (t, θ)) := by
    obtain ⟨t₀, ht₀, hct⟩ := h θ hθ
    have h3 (t : ℝ) (ht : t ∈ Icc t₀ s) := add_polarCoord_symm_mem (x := x) (θ := θ)
      (show t ∈ Ioo 0 r from ⟨ht₀.1.trans_le ht.1, ht.2.trans_lt hs⟩)
    have h4 : IntegrableOn (fun t => t * E (x + polarCoord.symm (t, θ))) (Icc t₀ s) := by
      refine ContinuousOn.integrableOn_Icc fun t ht => (continuousAt_id.mul ?_).continuousWithinAt
      exact ContinuousAt.comp (g := E) (f := fun t => x + polarCoord.symm (t, θ))
        (hc _ (h3 t ht).1 (h3 t ht).2) (continuous_const.add
          (continuous_polarCoord_symm.comp (by fun_prop))).continuousAt
    refine (ENNReal.ofReal_le_ofReal hct).trans ?_
    rw [intervalIntegral.integral_of_le ht₀.2.le, ofReal_integral_eq_lintegral_ofReal
      (h4.mono_set Ioc_subset_Icc_self) ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht => mul_nonneg (ht₀.1.trans ht.1).le (hE _)))]
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans
      (lintegral_mono_set fun t ht => ht₀.1.trans ht.1)
    have h5 : g (x + polarCoord.symm (t, θ)) = ENNReal.ofReal (E (x + polarCoord.symm (t, θ))) :=
      indicator_of_mem (show _ ∈ ball x r \ {x} from h3 t (Ioc_subset_Icc_self ht)) _
    rw [ENNReal.ofReal_mul (ht₀.1.trans ht.1).le, h5]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hE),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hE), h1,
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm]
  · refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioo h2)
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul']
    · ring_nf
    · exact sub_nonneg.2 (neg_le_self Real.pi_pos.le)
  · exact (Measurable.mul (by fun_prop) (hg.comp (measurable_const.add
      continuous_polarCoord_symm.measurable))).aemeasurable

end EmbeddedContact.Ends
