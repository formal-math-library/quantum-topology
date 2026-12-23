import Mathlib

/-!
# Derivative estimates for Lipschitz maps and on the half plane

An `L^p` bound of the derivative by a linear expression in the derivative, assumed for smooth maps
with compact support, passes to Lipschitz maps with compact support by mollification. For the
Cauchy–Riemann expression `∂ₛ + J ∂ₜ` it then passes to the half plane `0 ≤ s`, for maps whose
values on the edge are fixed by a real structure, by reflection.
-/

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal Convolution

noncomputable section

namespace FloerAnalysis.LP

section Mollification

variable {G F H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure G} [μ.IsAddHaarMeasure]

/-- The convolution of a smooth bump function with a Lipschitz map is differentiable, with
derivative the convolution of the bump function with the almost everywhere derivative. -/
lemma hasFDerivAt_normed_convolution_of_lipschitz (φ : ContDiffBump (0 : G)) {u : G → F}
    {K : ℝ≥0} (hu : LipschitzWith K u) (x : G) :
    HasFDerivAt (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u)
      ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ u) x) x := by
  have hρ : Continuous (φ.normed μ) := φ.continuous_normed
  have hρi : Integrable (φ.normed μ) μ := φ.integrable_normed
  have hdiff : ∀ᵐ t ∂μ, DifferentiableAt ℝ u (x - t) :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae hu.ae_differentiableAt
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun y t => φ.normed μ t • u (y - t))
    (F' := fun t => φ.normed μ t • fderiv ℝ u (x - t))
    (bound := fun t => φ.normed μ t * K) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y =>
      (hρ.smul (hu.continuous.comp (by fun_prop))).aestronglyMeasurable
  · exact (hρ.smul (hu.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  · exact (hρ.aestronglyMeasurable).smul
      (((measurable_fderiv ℝ u).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  · refine Eventually.of_forall fun t => LipschitzWith.lipschitzOnWith ?_
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_smul₀, Real.norm_eq_abs, Real.coe_nnabs, abs_mul, NNReal.abs_eq, mul_assoc]
    gcongr
    simpa [dist_sub_right] using hu.dist_le_mul (y - t) (z - t)
  · exact hρi.mul_const _
  · filter_upwards [hdiff] with t ht
    exact ((hasFDerivAt_comp_sub t).2 ht.hasFDerivAt).const_smul (φ.normed μ t)

/-- Extension to Lipschitz maps with compact support of an estimate of the `L^p` size of the
derivative by that of a linear image of it, known for smooth maps with compact support. -/
theorem lintegral_fderiv_le_of_lipschitz (L : (G →L[ℝ] F) →L[ℝ] H) {p : ℝ} (hp : 0 < p)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ v : G → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v →
      ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ p ∂μ ≤ C * ∫⁻ x, ‖L (fderiv ℝ v x)‖ₑ ^ p ∂μ)
    {u : G → F} {K : ℝ≥0} (hu : LipschitzWith K u) (hus : HasCompactSupport u) :
    ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p ∂μ ≤ C * ∫⁻ x, ‖L (fderiv ℝ u x)‖ₑ ^ p ∂μ := by
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (2 * (n + 1)) := fun n => by positivity
  let φ : ℕ → ContDiffBump (0 : G) := fun n =>
    ⟨1 / (2 * (n + 1)), 1 / (n + 1), hr n, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  let v : ℕ → G → F := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have hφ0 : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ1 : ∀ n, (φ n).rOut ≤ 1 := fun n => by
    show (1 : ℝ) / (n + 1) ≤ 1
    rw [div_le_one (by positivity)]
    simp
  have hdv : ∀ n x, fderiv ℝ (v n) x
      = ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ u) x :=
    fun n x => (hasFDerivAt_normed_convolution_of_lipschitz (φ n) hu x).fderiv
  have hli : LocallyIntegrable u μ := hu.continuous.locallyIntegrable
  have hv : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hli
  have hvs : ∀ n, HasCompactSupport (v n) := fun n =>
    (φ n).hasCompactSupport_normed.convolution _ hus
  set S : Set G := cthickening 1 (tsupport u) with hS
  have hSc : IsCompact S := IsCompact.cthickening hus
  have hvS : ∀ n x, x ∉ S → fderiv ℝ (v n) x = 0 := by
    intro n x hx
    rw [hdv, convolution_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Metric.ball (0 : G) (φ n).rOut
    · suffices fderiv ℝ u (x - t) = 0 by simp [this]
      by_contra hne
      refine hx (mem_cthickening_of_dist_le x (x - t) 1 _
        (support_fderiv_subset ℝ (Function.mem_support.2 hne)) ?_)
      rw [dist_self_sub_right]
      exact (mem_ball_zero_iff.1 ht).le.trans (hφ1 n)
    · have : (φ n).normed μ t = 0 := by
        rwa [← Function.notMem_support, (φ n).support_normed_eq]
      simp [this]
  have hvb : ∀ n x, ‖fderiv ℝ (v n) x‖ ≤ K := by
    intro n x
    rw [hdv, convolution_def]
    refine (norm_integral_le_of_norm_le ((φ n).integrable_normed.mul_const (K : ℝ))
      (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hu) ((φ n).nonneg_normed t)
    · rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hlid : LocallyIntegrable (fderiv ℝ u) μ :=
    (locallyIntegrable_const (K : ℝ)).mono (measurable_fderiv ℝ u).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using norm_fderiv_le_of_lipschitz ℝ hu)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (v n) x) atTop (𝓝 (fderiv ℝ u x)) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hφ0
      (Eventually.of_forall fun n => le_of_eq (by simp only [φ]; field_simp)) hlid] with x hx
    simpa only [hdv] using hx
  have key : ∀ (N : (G →L[ℝ] F) → ℝ≥0∞) (c : ℝ≥0∞), c ≠ ∞ → Continuous N →
      (∀ A, N A ≤ c * ‖A‖ₑ) →
      Tendsto (fun n => ∫⁻ x, N (fderiv ℝ (v n) x) ^ p ∂μ) atTop
        (𝓝 (∫⁻ x, N (fderiv ℝ u x) ^ p ∂μ)) := by
    intro N c hc hN hNc
    refine tendsto_lintegral_of_dominated_convergence
      (S.indicator fun _ => (c * K) ^ p) (fun n => ?_) (fun n => Eventually.of_forall fun x => ?_)
      ?_ ?_
    · exact (hN.comp ((hv n).continuous_fderiv (by simp))).measurable.pow_const _
    · by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ((hNc _).trans (mul_le_mul_right ?_ _)) hp.le
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hvb n x)
      · have : N 0 = 0 := le_zero_iff.1 ((hNc 0).trans_eq
          (by rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero, mul_zero]))
        simp [hvS n x hx, hp, this]
    · rw [lintegral_indicator hSc.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le
        (ENNReal.mul_ne_top hc ENNReal.coe_ne_top)) hSc.measure_lt_top.ne
    · filter_upwards [hlim] with x hx
      exact (ENNReal.continuous_rpow_const.tendsto _).comp ((hN.tendsto _).comp hx)
  exact le_of_tendsto_of_tendsto'
    (key (fun A => ‖A‖ₑ) 1 ENNReal.one_ne_top continuous_enorm fun A => (one_mul _).ge)
    (ENNReal.Tendsto.const_mul
      (key (fun A => ‖L A‖ₑ) ‖L‖ₑ enorm_ne_top L.continuous.enorm fun A => L.le_opENorm A)
      (Or.inr hC))
    fun n => h _ (hv n) (hvs n)

/-- The norm form of `lintegral_fderiv_le_of_lipschitz`. -/
theorem eLpNorm_fderiv_le_of_lipschitz (L : (G →L[ℝ] F) →L[ℝ] H) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ⊤) {C : ℝ≥0}
    (h : ∀ v : G → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p μ ≤ C * eLpNorm (fun x => L (fderiv ℝ v x)) p μ)
    {u : G → F} {K : ℝ≥0} (hu : LipschitzWith K u) (hus : HasCompactSupport u) :
    eLpNorm (fderiv ℝ u) p μ ≤ C * eLpNorm (fun x => L (fderiv ℝ u x)) p μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have key : ∀ v : G → F, eLpNorm (fderiv ℝ v) p μ ≤ C * eLpNorm (fun x => L (fderiv ℝ v x)) p μ ↔
      ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ p.toReal ∂μ
        ≤ (C : ℝ≥0∞) ^ p.toReal * ∫⁻ x, ‖L (fderiv ℝ v x)‖ₑ ^ p.toReal ∂μ := by
    intro v
    have e : (C : ℝ≥0∞) = ((C : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
      rw [one_div, ENNReal.rpow_rpow_inv hq.ne']
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
    conv_lhs => rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal)]
    rw [ENNReal.rpow_le_rpow_iff (by positivity)]
  exact (key u).2 (lintegral_fderiv_le_of_lipschitz L hq
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top)
    (fun v hv hvs => (key v).1 (h v hv hvs)) hu hus)

end Mollification

section Reflect

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map of the plane equal to `u` on the half plane `0 ≤ s` and to `σ (u (-s, t))` on the
other one. -/
def reflectEdge (σ : V →L[ℝ] V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  if 0 ≤ z.1 then u z else σ (u (-z.1, z.2))

/-- A map continuous on the half plane with edge values fixed by `σ` reflects to a continuous
map. -/
lemma continuous_reflectEdge {σ : V →L[ℝ] V} {u : ℝ × ℝ → V}
    (hu : ContinuousOn u {z | 0 ≤ z.1}) (hb : ∀ t, σ (u (0, t)) = u (0, t)) :
    Continuous (reflectEdge σ u) := by
  refine continuous_if ?_ ?_ ?_
  · intro z hz
    have hz0 : z.1 = 0 := (frontier_le_subset_eq continuous_const continuous_fst hz).symm
    have hzz : z = (0, z.2) := Prod.ext hz0 rfl
    rw [hzz]
    simp [hb]
  · rwa [(isClosed_le continuous_const continuous_fst).closure_eq]
  · refine σ.continuous.comp_continuousOn
      (hu.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun z hz => ?_)
    have h' : z.1 ≤ 0 := closure_lt_subset_le continuous_fst continuous_const
      (by simpa only [not_le] using hz)
    show 0 ≤ -z.1
    linarith

/-- The reflection of the combination `g₁ + J g₂` is the same combination of the reflections,
when `σ` anticommutes with `J`. -/
lemma reflectEdge_add_comp {σ J : V →L[ℝ] V} (hσ : ∀ x, σ (J x) = -J (σ x))
    (g₁ g₂ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    reflectEdge (-σ) (fun w => g₁ w + J (g₂ w)) z
      = reflectEdge (-σ) g₁ z + J (reflectEdge σ g₂ z) := by
  unfold reflectEdge
  split_ifs <;> simp [hσ]; abel

/-- The change of the sign of the first coordinate preserves the area. -/
lemma measurePreserving_negFst :
    MeasurePreserving (fun z : ℝ × ℝ => (-z.1, z.2)) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)

/-- The change of the sign of the first coordinate is a measurable embedding. -/
lemma measurableEmbedding_negFst : MeasurableEmbedding (fun z : ℝ × ℝ => (-z.1, z.2)) :=
  ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding

/-- The edge `s = 0` has no area. -/
lemma ae_fst_ne_zero : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 :=
  Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne 0)

/-- The reflected map is a sum of two restricted maps. -/
lemma reflectEdge_ae_eq (σ : V →L[ℝ] V) (f : ℝ × ℝ → V) :
    reflectEdge σ f =ᵐ[volume] {z : ℝ × ℝ | 0 ≤ z.1}.indicator f
      + fun z => σ ({z : ℝ × ℝ | 0 ≤ z.1}.indicator f (-z.1, z.2)) := by
  filter_upwards [ae_fst_ne_zero] with z hz
  simp only [reflectEdge, Pi.add_apply, indicator_apply, mem_ofPred_eq]
  rcases lt_or_gt_of_ne hz with h | h
  · simp [h.not_ge, neg_nonneg.2 h.le]
  · simp [h.le, (neg_neg_of_pos h).not_ge]

variable {p : ℝ≥0∞}

/-- The reflection of an `L^p` map of the half plane is in `L^p` of the plane. -/
lemma memLp_reflectEdge (σ : V →L[ℝ] V) {f : ℝ × ℝ → V}
    (hf : MemLp f p (volume.restrict {z : ℝ × ℝ | 0 ≤ z.1})) :
    MemLp (reflectEdge σ f) p volume := by
  rw [← memLp_indicator_iff_restrict (measurableSet_le measurable_const measurable_fst)] at hf
  exact (hf.add (σ.comp_memLp' (hf.comp_measurePreserving measurePreserving_negFst))).ae_eq
    (reflectEdge_ae_eq σ f).symm

/-- The `L^p` norm of a reflected map is at most twice that on the half plane. -/
lemma eLpNorm_reflectEdge_le (hp : 1 ≤ p) (σ : V →L[ℝ] V) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    {f : ℝ × ℝ → V} (hf : AEStronglyMeasurable f (volume.restrict {z : ℝ × ℝ | 0 ≤ z.1})) :
    eLpNorm (reflectEdge σ f) p volume
      ≤ 2 * eLpNorm f p (volume.restrict {z : ℝ × ℝ | 0 ≤ z.1}) := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1} := measurableSet_le measurable_const measurable_fst
  rw [← aestronglyMeasurable_indicator_iff hm] at hf
  rw [eLpNorm_congr_ae (reflectEdge_ae_eq σ f), two_mul,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hm]
  refine (eLpNorm_add_le hf (σ.continuous.comp_aestronglyMeasurable
    (hf.comp_measurePreserving measurePreserving_negFst)) hp).trans_eq ?_
  congr 1
  refine Eq.trans ?_ (eLpNorm_comp_measurePreserving hf measurePreserving_negFst)
  exact eLpNorm_congr_norm_ae (Eventually.of_forall fun z => hσ _)

/-- The `L^p` norm on the half plane is at most that of the reflected map. -/
lemma eLpNorm_le_reflectEdge (σ : V →L[ℝ] V) (f : ℝ × ℝ → V) :
    eLpNorm f p (volume.restrict {z : ℝ × ℝ | 0 ≤ z.1}) ≤ eLpNorm (reflectEdge σ f) p volume := by
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_fst)] with z hz
  exact (if_pos hz).symm

/-- A map, Lipschitz on the half plane with edge values fixed by an isometry, reflects to a
Lipschitz map. -/
lemma lipschitzWith_reflectEdge {σ : V →L[ℝ] V} (hσn : ∀ x, ‖σ x‖ = ‖x‖) {u : ℝ × ℝ → V} {K : ℝ≥0}
    (hu : LipschitzOnWith K u {z | 0 ≤ z.1}) (hb : ∀ t, σ (u (0, t)) = u (0, t)) :
    LipschitzWith (2 * K) (reflectEdge σ u) := by
  have habs : ∀ z : ℝ × ℝ, ‖z‖ = max |z.1| |z.2| := fun z => rfl
  have hcross : ∀ z w : ℝ × ℝ, 0 ≤ z.1 → w.1 < 0 →
      ‖reflectEdge σ u z - reflectEdge σ u w‖ ≤ 2 * K * ‖z - w‖ := by
    intro z w hz hw
    have h1 : ‖z - (0, z.2)‖ ≤ ‖z - w‖ := by
      simp only [habs, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self, abs_zero]
      refine max_le (le_max_of_le_left ?_) ((abs_nonneg _).trans (le_max_left _ _))
      rw [abs_of_nonneg hz, abs_of_nonneg (by linarith)]
      linarith
    have h2 : ‖((0, z.2) : ℝ × ℝ) - (-w.1, w.2)‖ ≤ ‖z - w‖ := by
      simp only [habs, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, zero_add]
      refine max_le_max ?_ le_rfl
      rw [abs_of_neg hw, abs_of_nonneg (by linarith)]
      linarith
    simp only [reflectEdge, if_pos hz, if_neg hw.not_ge]
    calc ‖u z - σ (u (-w.1, w.2))‖
        = ‖(u z - u (0, z.2)) + σ (u (0, z.2) - u (-w.1, w.2))‖ := by
          rw [map_sub, hb]; abel_nf
      _ ≤ ‖u z - u (0, z.2)‖ + ‖σ (u (0, z.2) - u (-w.1, w.2))‖ := norm_add_le _ _
      _ ≤ K * ‖z - (0, z.2)‖ + K * ‖((0, z.2) : ℝ × ℝ) - (-w.1, w.2)‖ := by
          rw [hσn]
          exact add_le_add (hu.norm_sub_le hz (le_refl (0 : ℝ)))
            (hu.norm_sub_le (le_refl (0 : ℝ)) (neg_nonneg.2 hw.le))
      _ ≤ 2 * K * ‖z - w‖ := by nlinarith [K.coe_nonneg]
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_or_gt 0 z.1 with hz | hz <;> rcases le_or_gt 0 w.1 with hw | hw
  · simp only [reflectEdge, if_pos hz, if_pos hw]
    nlinarith [hu.norm_sub_le hz hw, mul_nonneg K.coe_nonneg (norm_nonneg (z - w))]
  · exact hcross z w hz hw
  · rw [norm_sub_rev (reflectEdge σ u z), norm_sub_rev z]
    exact hcross w z hw hz
  · simp only [reflectEdge, if_neg hz.not_ge, if_neg hw.not_ge]
    rw [← map_sub, hσn]
    have h3 := hu.norm_sub_le (x := (-z.1, z.2)) (y := (-w.1, w.2)) (neg_nonneg.2 hz.le)
      (neg_nonneg.2 hw.le)
    have h4 : ‖((-z.1, z.2) : ℝ × ℝ) - (-w.1, w.2)‖ = ‖z - w‖ := by
      simp only [habs, Prod.fst_sub, Prod.snd_sub, neg_sub_neg, abs_sub_comm w.1]
    rw [h4] at h3
    nlinarith [mul_nonneg K.coe_nonneg (norm_nonneg (z - w))]

/-- A reflected map with compact support has compact support. -/
lemma hasCompactSupport_reflectEdge (σ : V →L[ℝ] V) {u : ℝ × ℝ → V} (hu : HasCompactSupport u) :
    HasCompactSupport (reflectEdge σ u) := by
  refine HasCompactSupport.intro (hu.isCompact.union
    (((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).isCompact_preimage.2 hu.isCompact))
    fun z hz => ?_
  simp only [mem_union, mem_preimage, not_or] at hz
  unfold reflectEdge
  split_ifs
  · exact image_eq_zero_of_notMem_tsupport hz.1
  · rw [show u (-z.1, z.2) = 0 from image_eq_zero_of_notMem_tsupport hz.2, map_zero]

end Reflect

section HalfPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The estimate of the derivative by `∂ₛ + J ∂ₜ` for smooth maps with compact support on the
plane holds on the half plane `0 < s`, with twice the constant, for Lipschitz maps with compact
support whose edge values are fixed by an isometry anticommuting with `J`. -/
theorem eLpNorm_fderiv_halfPlane_le (J σ : V →L[ℝ] V) (hσn : ∀ x, ‖σ x‖ = ‖x‖)
    (hσ : ∀ x, σ (J x) = -J (σ x)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {C : ℝ≥0}
    (h : ∀ v : ℝ × ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p volume
        ≤ C * eLpNorm (fun z => fderiv ℝ v z (1, 0) + J (fderiv ℝ v z (0, 1))) p volume)
    {u : ℝ × ℝ → V} {K : ℝ≥0} (hu : LipschitzOnWith K u {z | 0 ≤ z.1})
    (hus : HasCompactSupport u) (hb : ∀ t, σ (u (0, t)) = u (0, t)) :
    eLpNorm (fderiv ℝ u) p (volume.restrict {z | 0 < z.1}) ≤ (2 * C : ℝ≥0) *
      eLpNorm (fun z => fderiv ℝ u z (1, 0) + J (fderiv ℝ u z (0, 1))) p
        (volume.restrict {z | 0 < z.1}) := by
  borelize V
  set U := reflectEdge σ u with hU
  have hpos : ∀ z : ℝ × ℝ, 0 < z.1 → fderiv ℝ U z = fderiv ℝ u z := fun z hz => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
    exact if_pos (le_of_lt hw)
  have hneg : ∀ z : ℝ × ℝ, z.1 < 0 → DifferentiableAt ℝ u (-z.1, z.2) → ∀ v : ℝ × ℝ,
      fderiv ℝ U z v = σ (fderiv ℝ u (-z.1, z.2) (-v.1, v.2)) := by
    intro z hz hd v
    have he : U =ᶠ[𝓝 z] fun w => σ (u (-w.1, w.2)) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
      exact if_neg (not_le.2 hw)
    have h1 := σ.hasFDerivAt.comp z (hd.hasFDerivAt.comp z
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))))
    rw [he.fderiv_eq]
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] V => A v) h1.fderiv
  have hdiff : ∀ᵐ z : ℝ × ℝ, z.1 < 0 → DifferentiableAt ℝ u (-z.1, z.2) := by
    have := hu.ae_differentiableWithinAt_of_mem (μ := (volume : Measure (ℝ × ℝ)))
    filter_upwards [measurePreserving_negFst.quasiMeasurePreserving.ae this] with z hz hneg'
    exact (hz (neg_nonneg.2 hneg'.le)).differentiableAt
      ((mem_nhds_iff.2 ⟨{w | 0 < w.1}, fun w hw => le_of_lt (mem_ofPred_eq ▸ hw),
        isOpen_lt continuous_const continuous_fst, neg_pos.2 hneg'⟩))
  have hdbar : (fun z => fderiv ℝ U z (1, 0) + J (fderiv ℝ U z (0, 1))) =ᵐ[volume]
      reflectEdge (-σ) (fun z => fderiv ℝ u z (1, 0) + J (fderiv ℝ u z (0, 1))) := by
    filter_upwards [ae_fst_ne_zero, hdiff] with z hz hzd
    rw [reflectEdge_add_comp hσ]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · simp only [reflectEdge, if_neg hlt.not_ge, hneg z hlt (hzd hlt)]
      simp only [neg_apply, ← map_neg (fderiv ℝ u (-z.1, z.2)), ← map_neg σ, Prod.neg_mk, neg_zero]
    · simp only [reflectEdge, if_pos hgt.le, hpos z hgt]
  have hrest : volume.restrict {z : ℝ × ℝ | 0 ≤ z.1} = volume.restrict {z : ℝ × ℝ | 0 < z.1} := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [ae_fst_ne_zero] with z hz
    exact propext ⟨fun h0 => lt_of_le_of_ne h0 (Ne.symm hz), fun h0 => le_of_lt h0⟩
  let L : (ℝ × ℝ →L[ℝ] V) →L[ℝ] V :=
    ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × ℝ)
      + J.comp (ContinuousLinearMap.apply ℝ V ((0, 1) : ℝ × ℝ))
  calc eLpNorm (fderiv ℝ u) p (volume.restrict {z | 0 < z.1})
      = eLpNorm (fderiv ℝ U) p (volume.restrict {z | 0 < z.1}) := eLpNorm_congr_ae <| by
        filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_fst)]
          with z hz
        exact (hpos z hz).symm
    _ ≤ eLpNorm (fderiv ℝ U) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ C * eLpNorm (fun z => L (fderiv ℝ U z)) p volume :=
        eLpNorm_fderiv_le_of_lipschitz L (zero_lt_one.trans_le hp).ne' hp' h
          (lipschitzWith_reflectEdge hσn hu hb) (hasCompactSupport_reflectEdge σ hus)
    _ ≤ C * (2 * eLpNorm (fun z => fderiv ℝ u z (1, 0) + J (fderiv ℝ u z (0, 1))) p
          (volume.restrict {z | 0 < z.1})) := by
        gcongr
        rw [show (fun z => L (fderiv ℝ U z))
          = fun z => fderiv ℝ U z (1, 0) + J (fderiv ℝ U z (0, 1)) from rfl,
          eLpNorm_congr_ae hdbar, ← hrest]
        refine eLpNorm_reflectEdge_le hp _ (fun x => by simp [hσn]) ?_
        exact ((measurable_fderiv_apply_const ℝ u _).add
          (J.continuous.measurable.comp (measurable_fderiv_apply_const ℝ u _))).aestronglyMeasurable
    _ = _ := by rw [← mul_assoc, ENNReal.coe_mul, mul_comm (C : ℝ≥0∞)]; rfl

end HalfPlane

end FloerAnalysis.LP
