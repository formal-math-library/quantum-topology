/-
Continuous weak limits of thick curves are many-valued functions.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Basic
import Canon.Lemmas.EmbeddedContact.ManyValued.EnergyDecay

/-!
# Weak curves as many-valued functions

A weak limit of thick curves over a disc of radius two with continuous values is a many-valued
function over the unit disc. Its almost complex structure is extended to all of `ℂ × ℂ` by a
retraction to a disc, and the decay of its energy gives the bound over all discs.

## Main results

* `EmbeddedContact.IsNearlyStandard.exists_isFibred`: the extension of the structure.
* `EmbeddedContact.IsWeakCurve.exists_isManyValued`: the many-valued function.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate Real

namespace EmbeddedContact

/-- The disc of radius one is a retract. -/
theorem exists_retraction : ∃ ρ : ℂ → ℂ, (∀ z, ‖ρ z‖ ≤ 1) ∧ (∀ z, ‖z‖ ≤ 1 → ρ z = z) ∧
    ∀ z w, ‖ρ z - ρ w‖ ≤ 2 * ‖z - w‖ := by
  refine ⟨fun z => z / (max 1 ‖z‖ : ℝ), fun z => ?_, fun z hz => ?_, fun z w => ?_⟩
  · rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
  · simp [max_eq_left hz]
  · have ha : 0 < max 1 ‖z‖ := by positivity
    have hb : 0 < max 1 ‖w‖ := by positivity
    have hac : ((max 1 ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hbc : ((max 1 ‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have h1 : z / (max 1 ‖z‖ : ℝ) - w / (max 1 ‖w‖ : ℝ) = (z - w) / (max 1 ‖z‖ : ℝ) +
        w / (max 1 ‖w‖ : ℝ) * (((max 1 ‖w‖ - max 1 ‖z‖ : ℝ) : ℂ) / (max 1 ‖z‖ : ℝ)) := by
      push_cast at hac hbc ⊢
      field_simp
      ring
    have h2 : |max 1 ‖w‖ - max 1 ‖z‖| ≤ ‖z - w‖ := by
      rw [norm_sub_rev, max_comm, max_comm 1]
      exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le w z)
    beta_reduce
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_div, norm_div, norm_div, norm_real, norm_real, norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, Real.norm_eq_abs, two_mul]
    have h3 : ‖w‖ / max 1 ‖w‖ ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) hb.le
    refine add_le_add (div_le_self (norm_nonneg _) (le_max_left _ _)) ?_
    exact (mul_le_of_le_one_left (by positivity) h3).trans
      ((div_le_self (abs_nonneg _) (le_max_left _ _)).trans h2)

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- An almost complex structure on a polydisc for which the planes `{x} × ℂ` are complex, on the
whole strip. -/
theorem IsNearlyStandard.exists_isFibred (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) :
    ∃ a c : ℂ → ℂ → ℂ →L[ℝ] ℂ, (∀ x z v, ‖x‖ < 1 → ‖z‖ ≤ 1 → J (x, z) (v, 0) = (a x z v, c x z v)) ∧
      ∀ K' g, 2 + 2 * |K| ≤ K' → (∀ x, 2 * |K| ≤ g x) → IsFibred K' g a c := by
  classical
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_retraction
  set a : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun x z => if ‖x‖ < 1 then
    ContinuousLinearMap.fst ℝ ℂ ℂ ∘L J (x, ρ z) ∘L ContinuousLinearMap.inl ℝ ℂ ℂ else
      I • ContinuousLinearMap.id ℝ ℂ with ha
  set c : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun x z => if ‖x‖ < 1 then
    ContinuousLinearMap.snd ℝ ℂ ℂ ∘L J (x, ρ z) ∘L ContinuousLinearMap.inl ℝ ℂ ℂ else 0 with hc
  have hac (x z v : ℂ) (hx : ‖x‖ < 1) : J (x, ρ z) (v, 0) = (a x z v, c x z v) := by
    simp [ha, hc, hx]
  have hU (x z : ℂ) (hx : ‖x‖ < 1) : (x, ρ z) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R :=
    ⟨mem_ball_zero_iff.2 (hx.trans one_lt_two), mem_ball_zero_iff.2 ((hρ1 z).trans_lt hR)⟩
  have hJ (z v : ℂ) : ContinuousOn (fun x => J (x, ρ z) (v, 0)) (ball 0 1) := by
    have h1 : LipschitzOnWith |K|.toNNReal J (ball 0 2 ×ˢ ball 0 R) :=
      .of_dist_le_mul fun p hp q hq => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg K)]
        exact (hK.norm_sub_le p q hp hq).trans (by gcongr; exact le_abs_self K)
    exact (h1.continuousOn.comp (f := fun x : ℂ => (x, ρ z)) (by fun_prop)
      fun x hx => hU x z (mem_ball_zero_iff.1 hx)).clm_apply continuousOn_const
  have hsub (x z w : ℂ) (hx : ‖x‖ < 1) : ‖J (x, ρ z) - J (x, ρ w)‖ ≤ |K| * (2 * ‖z - w‖) := by
    refine (hK.norm_sub_le _ _ (hU x z hx) (hU x w hx)).trans ?_
    refine mul_le_mul (le_abs_self K) ?_ (norm_nonneg _) (abs_nonneg K)
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact hρ3 z w
  have hsub' (x z w v : ℂ) (hx : ‖x‖ < 1) :
      ‖(a x z v, c x z v) - (a x w v, c x w v)‖ ≤ 2 * |K| * ‖z - w‖ * ‖v‖ := by
    rw [← hac x z v hx, ← hac x w v hx, ← _root_.sub_apply]
    refine ((J (x, ρ z) - J (x, ρ w)).le_opNorm _).trans ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (hsub x z w hx) (norm_nonneg v)).trans_eq (by ring)
  have haI (x z v : ℂ) : ‖a x z v - I * v‖ ≤ ‖v‖ / 8 := by
    by_cases hx : ‖x‖ < 1
    · have h1 := hK.norm_sub_smul_le _ (hU x z hx) (v, 0)
      rw [hac x z v hx] at h1
      refine le_trans ?_ (h1.trans_eq (by simp [Prod.norm_def]))
      exact norm_fst_le ((a x z v, c x z v) - I • (v, 0))
    · simp [ha, hx]
      positivity
  refine ⟨a, c, fun x z v hx hz => by rw [← hac x z v hx, hρ2 z hz], fun K' g hK' hg =>
    ⟨fun z v => ?_, fun z v => ?_, fun x z v => ?_, fun x z v hv => ?_, fun x z => ?_,
      fun x z w => ?_, fun x z w => ?_⟩⟩
  · have h1 : (fun x => a x z v) = (ball 0 1).piecewise (fun x => (J (x, ρ z) (v, 0)).1)
        fun _ => I * v := by
      funext x
      by_cases hx : ‖x‖ < 1
      · rw [piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hx), hac x z v hx]
      · rw [piecewise_eq_of_notMem _ _ _ fun h => hx (mem_ball_zero_iff.1 h)]
        simp [ha, hx]
    rw [h1]
    exact (continuous_fst.comp_continuousOn (hJ z v)).measurable_piecewise continuousOn_const
      measurableSet_ball
  · have h1 : (fun x => c x z v) = (ball 0 1).piecewise (fun x => (J (x, ρ z) (v, 0)).2)
        fun _ => 0 := by
      funext x
      by_cases hx : ‖x‖ < 1
      · rw [piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hx), hac x z v hx]
      · rw [piecewise_eq_of_notMem _ _ _ fun h => hx (mem_ball_zero_iff.1 h)]
        simp [hc, hx]
    rw [h1]
    exact (continuous_snd.comp_continuousOn (hJ z v)).measurable_piecewise continuousOn_const
      measurableSet_ball
  · by_cases hx : ‖x‖ < 1
    · have h1 := hK.apply_apply _ (hU x z hx) (v, 0)
      have h2 : (a x z v, c x z v) = (a x z v, 0) + (0, c x z v) := by simp
      rw [hac x z v hx, h2, map_add, hac x z _ hx, hv _ (hU x z hx)] at h1
      simpa using congrArg Prod.fst h1
    · simp [ha, hx, ← mul_assoc]
  · have h1 : (conj v * a x z v).im = ‖v‖ ^ 2 + (conj v * (a x z v - I * v)).im := by
      have h2 : conj v * a x z v = (‖v‖ ^ 2 : ℝ) * I + conj v * (a x z v - I * v) := by
        rw [← normSq_eq_norm_sq, ← mul_conj]
        ring
      rw [h2, add_im, im_ofReal_mul, I_im, mul_one]
    have h2 := (abs_im_le_norm _).trans_eq (norm_mul (conj v) (a x z v - I * v))
    rw [norm_conj] at h2
    have h3 := neg_abs_le (conj v * (a x z v - I * v)).im
    have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith [haI x z v]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [abs_nonneg K]) fun v => ?_
    have h1 := norm_add_le (a x z v - I * v) (I * v)
    rw [sub_add_cancel, norm_mul, norm_I, one_mul] at h1
    nlinarith [haI x z v, abs_nonneg K, norm_nonneg v]
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by linarith [abs_nonneg K]) (norm_nonneg _)) fun v => ?_
    by_cases hx : ‖x‖ < 1
    · refine (norm_fst_le ((a x z v, c x z v) - (a x w v, c x w v))).trans
        ((hsub' x z w v hx).trans ?_)
      gcongr
      linarith
    · simp only [ha, hx, if_false, sub_self, _root_.zero_apply, norm_zero]
      have : 0 ≤ K' := by linarith [abs_nonneg K]
      positivity
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg ((by positivity : 0 ≤ 2 * |K|).trans (hg x)) (norm_nonneg _)) fun v => ?_
    by_cases hx : ‖x‖ < 1
    · refine (norm_snd_le ((a x z v, c x z v) - (a x w v, c x w v))).trans
        ((hsub' x z w v hx).trans ?_)
      gcongr
      exact hg x
    · simp only [hc, hx, if_false, sub_self, _root_.zero_apply, norm_zero]
      have : 0 ≤ g x := (by positivity : 0 ≤ 2 * |K|).trans (hg x)
      positivity

/-- Decay of integrals over small discs about points of the unit disc gives decay over all discs. -/
theorem setIntegral_inter_ball_le {F : ℂ → ℝ} (h0 : ∀ x, 0 ≤ F x) (hF : IntegrableOn F (ball 0 2))
    {C δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : ∀ x s, ‖x‖ < 1 → 0 < s → s < 1 → ∫ w in ball x s, F w ≤ C * s ^ δ) {x : ℂ} {s : ℝ}
    (hs : 0 < s) : ∫ w in ball 0 1 ∩ ball x s, F w ≤ 2 * (|C| + ∫ w in ball 0 2, F w) * s ^ δ := by
  have hE : 0 ≤ ∫ w in ball 0 2, F w := integral_nonneg h0
  have h2 : (2 * s) ^ δ ≤ 2 * s ^ δ := by
    rw [Real.mul_rpow zero_le_two hs.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hδ1).trans_eq (Real.rpow_one 2)
  have h3 : 0 < s ^ δ := Real.rpow_pos_of_pos hs δ
  rcases (ball (0 : ℂ) 1 ∩ ball x s).eq_empty_or_nonempty with h | ⟨w, hw, hwx⟩
  · rw [h, setIntegral_empty]
    positivity
  rcases lt_or_ge (2 * s) 1 with h1 | h1
  · have h4 : ball 0 1 ∩ ball x s ⊆ ball w (2 * s) := fun u hu => by
      have h5 := dist_triangle_right u w x
      have h6 := mem_ball.1 hu.2
      have h7 := mem_ball.1 hwx
      rw [mem_ball]
      linarith
    have h5 : ball w (2 * s) ⊆ ball 0 2 := ball_subset_ball' (by
      rw [dist_zero_right]
      linarith [mem_ball_zero_iff.1 hw])
    calc _ ≤ ∫ u in ball w (2 * s), F u :=
          setIntegral_mono_set (hF.mono_set h5) (.of_forall h0) h4.eventuallyLE
      _ ≤ C * (2 * s) ^ δ := hC w _ (mem_ball_zero_iff.1 hw) (by positivity) h1
      _ ≤ |C| * (2 * s ^ δ) := mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg C)
      _ ≤ _ := by nlinarith
  · have h4 : ball 0 1 ∩ ball x s ⊆ ball (0 : ℂ) 2 :=
      inter_subset_left.trans (ball_subset_ball one_le_two)
    have h5 : 1 ≤ (2 * s) ^ δ := Real.one_le_rpow h1 hδ0.le
    calc _ ≤ ∫ u in ball 0 2, F u :=
          setIntegral_mono_set hF (.of_forall h0) h4.eventuallyLE
      _ ≤ (∫ u in ball 0 2, F u) * (2 * s ^ δ) := le_mul_of_one_le_right hE (h5.trans h2)
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg C) h3.le]

/-- **Weak curves that are continuous** are many-valued functions. -/
theorem IsWeakCurve.exists_isManyValued (h : IsWeakCurve J R y y') (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z))
    (hc : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2)) :
    ∃ (K' : ℝ) (g : ℂ → ℝ) (a c : ℂ → ℂ → ℂ →L[ℝ] ℂ), IsManyValued K' (ball 0 1) g a c y y' ∧
      ∀ x z v, ‖x‖ < 1 → ‖z‖ ≤ 1 → J (x, z) (v, 0) = (a x z v, c x z v) := by
  have h12 : ball (0 : ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  obtain ⟨a, c, hac, hf⟩ := hK.exists_isFibred hR hv
  obtain ⟨C, δ, hδ, hC⟩ := h.exists_integral_le hR hK hv
  have hm : IntegrableOn (fun x => ∑ i, ‖y' x i‖) (ball 0 2) :=
    h.integrableOn_sum (g := fun _ A => ‖A‖) (C := 1) (by fun_prop) fun z A _ => by
      rw [abs_norm]
      nlinarith [sq_nonneg (‖A‖ - 1)]
  set g : ℂ → ℝ := fun x => 2 * |K| + |hm.aestronglyMeasurable.mk _ x| with hg
  have hga : ∀ᵐ x, x ∈ ball 0 2 → g x = 2 * |K| + ∑ i, ‖y' x i‖ := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hm.aestronglyMeasurable.ae_eq_mk]
      with x hx hx2
    rw [hg]
    beta_reduce
    rw [← hx hx2, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  set F : ℂ → ℝ := fun x => 8 * |K| ^ 2 + 2 * N * ∑ i, ‖y' x i‖ ^ 2 with hF
  have hgF : ∀ᵐ x, x ∈ ball 0 2 → g x ^ 2 ≤ F x := by
    filter_upwards [hga] with x hx hx2
    rw [hx hx2]
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖y' x i‖)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    simp only [hF]
    nlinarith [sq_nonneg (2 * |K| - ∑ i, ‖y' x i‖)]
  have hFi : IntegrableOn F (ball 0 2) :=
    (integrableOn_const measure_ball_lt_top.ne).add (h.integrableOn.const_mul _)
  have hF0 (x : ℂ) : 0 ≤ F x := by positivity
  set C₁ : ℝ := 8 * |K| ^ 2 * π + 2 * N * |C| with hC₁
  have hFC (x : ℂ) (s : ℝ) (hx : ‖x‖ < 1) (hs : 0 < s) (hs1 : s < 1) :
      ∫ w in ball x s, F w ≤ C₁ * s ^ min δ 1 := by
    have h1 : ball x s ⊆ ball 0 2 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have h2 : volume.real (ball x s) = s ^ 2 * π := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le]
      rfl
    have h3 : IntegrableOn (fun _ => 8 * |K| ^ 2) (ball x s) :=
      integrableOn_const measure_ball_lt_top.ne
    rw [hF, integral_add h3 ((h.integrableOn.mono_set h1).const_mul _), setIntegral_const,
      integral_const_mul, h2, smul_eq_mul]
    have h6 : s ^ 2 ≤ s ^ min δ 1 := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hs hs1.le ((min_le_right _ _).trans ?_)
      norm_num
    have h4 : s ^ δ ≤ s ^ min δ 1 := Real.rpow_le_rpow_of_exponent_ge hs hs1.le (min_le_left _ _)
    have h5 : ∫ w in ball x s, ∑ i, ‖y' w i‖ ^ 2 ≤ |C| * s ^ min δ 1 :=
      (hC x s hx hs hs1).trans (mul_le_mul (le_abs_self C) h4 (by positivity) (abs_nonneg C))
    calc s ^ 2 * π * (8 * |K| ^ 2) + 2 * N * ∫ w in ball x s, ∑ i, ‖y' w i‖ ^ 2
        ≤ s ^ min δ 1 * π * (8 * |K| ^ 2) + 2 * N * (|C| * s ^ min δ 1) := by gcongr
      _ = _ := by ring
  set K₁ : ℝ := 2 * (|C₁| + ∫ w in ball 0 2, F w) with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have : 0 ≤ ∫ w in ball 0 2, F w := integral_nonneg hF0
    positivity
  refine ⟨2 + 2 * |K| + K₁, g, a, c, ⟨hf _ _ (by linarith) fun x => ?_, fun f hf => ?_,
    fun f hf => ?_, fun f hf hfc hf1 v => ?_, ?_, ?_, ?_, ?_⟩, hac⟩
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact (hc f hf).mono h12
  · exact (h.measurable f hf).mono_measure (Measure.restrict_mono h12 le_rfl)
  · refine Eq.trans ?_ (h.integral_eq_zero f hf hfc (hf1.trans (prod_mono h12 subset_rfl)) v)
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball h12 fun x hx => ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [fderiv_of_notMem_tsupport ℝ fun h => hx.2 (hf1 h).1]
    rfl
  · filter_upwards [h.apply_eq] with x hx hx1 i v
    have h1 := hx (h12 hx1) i v
    have h2 : (v, y' x i v) = (v, 0) + (0, y' x i v) := by simp
    have h3 := h.norm_le_one x i
    rw [h2, map_add, hac x _ v (mem_ball_zero_iff.1 hx1) h3, hv (x, y x i)
      ⟨h12 hx1, mem_ball_zero_iff.2 (h3.trans_lt hR)⟩, Prod.mk_add_mk, add_zero] at h1
    rw [← h1, add_comm]
  · filter_upwards [hga] with x hx hx1 i
    rw [hx (h12 hx1)]
    have h1 := Finset.single_le_sum (f := fun i => ‖y' x i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith [abs_nonneg K]
  · exact (hm.aestronglyMeasurable.stronglyMeasurable_mk.norm.measurable).const_add _
  · refine ⟨min δ 1, by positivity, fun x s hs => ?_⟩
    have h1 : ball 0 1 ∩ ball x s ⊆ ball (0 : ℂ) 2 := inter_subset_left.trans h12
    have h2 := setIntegral_inter_ball_le hF0 hFi (by positivity) (min_le_right δ 1) hFC (x := x) hs
    calc ∫⁻ w in ball 0 1 ∩ ball x s, ENNReal.ofReal (g w ^ 2)
        ≤ ∫⁻ w in ball 0 1 ∩ ball x s, ENNReal.ofReal (F w) := by
          refine setLIntegral_mono_ae' (measurableSet_ball.inter measurableSet_ball) ?_
          filter_upwards [hgF] with w hw hw1
          exact ENNReal.ofReal_le_ofReal (hw (h1 hw1))
      _ = ENNReal.ofReal (∫ w in ball 0 1 ∩ ball x s, F w) :=
          (ofReal_integral_eq_lintegral_ofReal (hFi.mono_set h1) (.of_forall hF0)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
          gcongr
          linarith [abs_nonneg K]

end EmbeddedContact
