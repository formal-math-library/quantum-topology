/-
Weak derivatives of a composition with a smooth map.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.PlaneSupport
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.TR.StripEquation

/-!
# Weak derivatives of a composition

If a continuous map `u` of an open set of the plane has a locally integrable weak derivative `g`
along `e` and `Φ` is continuously differentiable near the graph of `u`, then `x ↦ Φ (x, u x)` has
the weak derivative `x ↦ dΦ (x, u x) (e, g x)`.  This reads the jet of a section in the coordinates
of the target.

## Main results

* `BorderedFloer.Strips.hasWeakPartial_comp_smooth`: the chain rule.
* `BorderedFloer.Strips.hasWeakPartial_comp_section`: the jet of a section in other coordinates.
-/

open MeasureTheory Set Metric Filter ContinuousLinearMap FloerAnalysis HeegaardFloer
open scoped Topology ENNReal ContDiff Convolution

noncomputable section

namespace BorderedFloer.Strips

attribute [local instance] GLUA.isAddHaarMeasure_plane

/-- A function with compact support in an open set times a function locally integrable there is
integrable. -/
private theorem integrable_smul_of_tsupport {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ O) {f : ℝ × ℝ → W}
    (hf : ∀ K ⊆ O, IsCompact K → IntegrableOn f K) : Integrable fun x => w x • f x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport w)
    ((Function.support_smul_subset_left w f).trans (subset_tsupport w))).1 ?_
  exact (hf _ hs hc).continuousOn_smul hw.continuousOn hc

/-- A measurable field of linear maps applied to a measurable map is measurable. -/
private theorem aestronglyMeasurable_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : α → E →L[ℝ] F} {f : α → E} (hA : AEStronglyMeasurable A μ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => A x (f x)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hA.prodMk hf)

/-- **The chain rule.** -/
theorem hasWeakPartial_comp_smooth {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {O : Set (ℝ × ℝ)} (hO : IsOpen O) {D : Set ((ℝ × ℝ) × V)} (hD : IsOpen D)
    {Φ : (ℝ × ℝ) × V → W} (hΦ : ContDiffOn ℝ 1 Φ D) {u g : ℝ × ℝ → V} (hu : ContinuousOn u O)
    (hmem : ∀ x ∈ O, (x, u x) ∈ D) (hg : ∀ K ⊆ O, IsCompact K → IntegrableOn g K) {e : ℝ × ℝ}
    (h : HasWeakPartial O e u g) :
    HasWeakPartial O e (fun x => Φ (x, u x)) fun x => fderiv ℝ Φ (x, u x) (e, g x) := by
  intro w hw hc hs
  rw [hO.interior_eq] at hs
  set S := tsupport w
  have hS : IsCompact S := hc
  -- the integrands
  set N : (ℝ × ℝ) → V → W := fun x a => fderiv ℝ Φ (x, u x) (e, a)
  have hΦc : ContinuousOn (fun x => Φ (x, u x)) O :=
    hΦ.continuousOn.comp (continuousOn_id.prodMk hu) fun x hx => hmem x hx
  have hdc : ContinuousOn (fun x => fderiv ℝ Φ (x, u x)) O :=
    (hΦ.continuousOn_fderiv_of_isOpen hD le_rfl).comp (continuousOn_id.prodMk hu)
      fun x hx => hmem x hx
  have hdint : ∀ K ⊆ O, IsCompact K →
      IntegrableOn (fun x => fderiv ℝ Φ (x, u x) (e, g x)) K := fun K hK hKc => by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    have hpair : IntegrableOn (fun x => (e, g x)) K := (integrable_const e).prodMk (hg K hK hKc)
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hdc.mono hK)
    refine Integrable.mono' (hpair.norm.const_mul C) ?_ ?_
    · exact aestronglyMeasurable_apply
        ((hdc.mono hK).aestronglyMeasurable hKc.measurableSet) hpair.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
      exact ContinuousLinearMap.le_of_opNorm_le _ (hC x hx) _
  have i₁ := integrable_smul_of_tsupport hw.continuous hc hs hdint
  have hw' : Continuous fun x => fderiv ℝ w x e :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have i₂ := integrable_smul_of_tsupport hw' (hc.fderiv_apply (𝕜 := ℝ) e)
    ((tsupport_fderiv_apply_subset ℝ e).trans hs)
    fun K hK hKc => (hΦc.mono hK).integrableOn_compact hKc
  refine ⟨i₁.integrableOn, i₂.integrableOn, ?_⟩
  -- the mollifications
  obtain ⟨δ, hδ, hδO⟩ := hS.exists_cthickening_subset_open hO hs
  set K := cthickening δ S
  have hK : IsCompact K := hS.cthickening
  set k : ℕ → ℝ × ℝ → ℝ := fun n => (GLUA.shrinkingBump n).normed volume
  set un : ℕ → ℝ × ℝ → V := fun n => k n ⋆[lsmul ℝ ℝ, volume] K.indicator u
  set gn : ℕ → ℝ × ℝ → V := fun n => k n ⋆[lsmul ℝ ℝ, volume] K.indicator g
  have hiu : Integrable (K.indicator u) :=
    (integrable_indicator_iff hK.measurableSet).2 ((hu.mono hδO).integrableOn_compact hK)
  have hig : Integrable (K.indicator g) :=
    (integrable_indicator_iff hK.measurableSet).2 (hg K hδO hK)
  have hsm : ∀ n, ContDiff ℝ 1 (un n) := fun n =>
    (GLUA.shrinkingBump n).hasCompactSupport_normed.contDiff_convolution_left _
      (GLUA.shrinkingBump n).contDiff_normed hiu.locallyIntegrable
  have hr : ∀ᶠ n in atTop, (GLUA.shrinkingBump n).rOut < δ :=
    GLUA.tendsto_shrinkingBump_rOut.eventually (gt_mem_nhds hδ)
  have hball : ∀ x ∈ S, ∀ r < δ, closedBall x r ⊆ interior K := fun x hx r hr y hy =>
    interior_maximal (thickening_subset_cthickening δ S) isOpen_thickening
      (mem_thickening_iff.2 ⟨x, hx, (mem_closedBall.1 hy).trans_lt hr⟩)
  have hder : ∀ᶠ n in atTop, ∀ x ∈ S, fderiv ℝ (un n) x e = gn n x := by
    filter_upwards [hr] with n hn x hx
    exact LP.fderiv_mollified_eq_of_hasWeakPartial hK.measurableSet (h.mono hδO)
      hiu.locallyIntegrable _ (hball x hx _ hn)
  -- they converge uniformly to the map on the support
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, dist (un n x) (u x) ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous (hu.mono hδO)) ε hε
    filter_upwards [GLUA.tendsto_shrinkingBump_rOut.eventually (gt_mem_nhds (lt_min hη hδ))]
      with n hn x hx
    have hxK : x ∈ K := self_subset_cthickening S hx
    rw [← indicator_of_mem hxK u]
    refine (GLUA.shrinkingBump n).dist_normed_convolution_le hiu.aestronglyMeasurable fun y hy => ?_
    have hy' : dist y x < min η δ := (mem_ball.1 hy).trans hn
    have hyK : y ∈ K := interior_subset
      (hball x hx (dist y x) (hy'.trans_le (min_le_right _ _)) (mem_closedBall.2 le_rfl))
    rw [indicator_of_mem hyK, indicator_of_mem hxK]
    exact (hηu y hyK x hxK (hy'.trans_le (min_le_left _ _))).le
  -- a compact neighbourhood of the graph
  obtain ⟨η, hη, hηD⟩ : ∃ η > 0, cthickening η ((fun x => (x, u x)) '' S) ⊆ D :=
    (hS.image_of_continuousOn (continuousOn_id.prodMk (hu.mono hs))).exists_cthickening_subset_open
      hD (image_subset_iff.2 fun x hx => hmem x (hs hx))
  set L := cthickening η ((fun x => (x, u x)) '' S)
  have hL : IsCompact L :=
    (hS.image_of_continuousOn (continuousOn_id.prodMk (hu.mono hs))).cthickening
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hD le_rfl).mono hηD)
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (hΦ.continuousOn.mono hηD)
  have hinL : ∀ᶠ n in atTop, ∀ x ∈ S, (x, un n x) ∈ L := by
    filter_upwards [hunif η hη] with n hn x hx
    exact mem_cthickening_of_dist_le _ (x, u x) _ _ (mem_image_of_mem _ hx) (by
      rw [dist_prod_same_left]; exact hn x hx)
  have hlim : ∀ x ∈ S, Tendsto (fun n => (x, un n x)) atTop (𝓝 (x, u x)) := fun x hx =>
    tendsto_const_nhds.prodMk_nhds (Metric.tendsto_nhds.2 fun ε hε =>
      (hunif (ε / 2) (half_pos hε)).mono fun n hn => (hn x hx).trans_lt (half_lt_self hε))
  have hcontN : ∀ n, (∀ x ∈ S, (x, un n x) ∈ L) →
      ContinuousOn (fun x => fderiv ℝ Φ (x, un n x)) S := fun n hn =>
    ((hΦ.continuousOn_fderiv_of_isOpen hD le_rfl).comp
      (continuousOn_id.prodMk (hsm n).continuous.continuousOn) fun x hx => hηD (hn x hx))
  -- the identity for the mollifications
  have hid : ∀ᶠ n in atTop, ∫ x in S, fderiv ℝ w x e • Φ (x, un n x) =
      -∫ x in S, w x • fderiv ℝ Φ (x, un n x) (e, gn n x) := by
    filter_upwards [hinL, hder] with n hn hdn
    set U := {x | (x, un n x) ∈ D}
    have hU : IsOpen U := hD.preimage (continuous_id.prodMk (hsm n).continuous)
    have hSU : S ⊆ U := fun x hx => hηD (hn x hx)
    have hd := hasWeakPartial_fderiv (U := U) (v := e) (f := fun x => Φ (x, un n x))
      (hU.interior_eq.symm ▸ hΦ.comp (contDiffOn_id.prodMk (hsm n).contDiffOn) fun x hx => hx)
      w hw hc (hSU.trans hU.interior_eq.ge)
    have hS1 : ∀ F : ℝ × ℝ → W, (∀ x ∉ S, F x = 0) → ∫ x in U, F x = ∫ x in S, F x := fun F hF => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun hxS => hx (hSU hxS),
        setIntegral_eq_integral_of_forall_compl_eq_zero hF]
    have hd' := hd.2.2
    rw [hS1 _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]),
      hS1 _ (fun x hx => by simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx])] at hd'
    rw [← neg_eq_iff_eq_neg.2 hd', setIntegral_congr_fun hS.measurableSet fun x hx => ?_]
    have hdd : HasFDerivAt (fun y => Φ (y, un n y)) _ x :=
      ((hΦ.differentiableOn one_ne_zero).differentiableAt
        (hD.mem_nhds (hηD (hn x hx)))).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (((hsm n).differentiable one_ne_zero) x).hasFDerivAt)
    show w x • fderiv ℝ (fun y => Φ (y, un n y)) x e = _
    rw [hdd.fderiv]
    simp [hdn x hx]
  -- the limits
  have hwb : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∃ c, 0 ≤ c ∧ ∀ x ∈ S, ‖f x‖ ≤ c := fun {f} hf => by
    obtain ⟨c, hc'⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max c 0, le_max_right _ _, fun x hx => (hc' x hx).trans (le_max_left _ _)⟩
  obtain ⟨c₀, hc₀, hw₀⟩ := hwb hw.continuous
  obtain ⟨c₁, hc₁, hw₁⟩ := hwb hw'
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  have hl₁ : Tendsto (fun n => ∫ x in S, fderiv ℝ w x e • Φ (x, un n x)) atTop
      (𝓝 (∫ x in S, fderiv ℝ w x e • Φ (x, u x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => c₁ * M)
      (hinL.mono fun n hn => (hw'.continuousOn.smul (hΦ.continuousOn.comp
        (continuousOn_id.prodMk (hsm n).continuous.continuousOn)
        fun x hx => hηD (hn x hx))).aestronglyMeasurable hS.measurableSet) ?_
      (integrable_const _) ?_
    · filter_upwards [hinL] with n hn
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [norm_smul]
      exact mul_le_mul (hw₁ x hx) (hM _ (hn x hx)) (norm_nonneg _) hc₁
    · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact ((hΦ.continuousOn.continuousAt (hD.mem_nhds (hmem x (hs hx)))).tendsto.comp
        (hlim x hx)).const_smul _
  have hpair : IntegrableOn (fun x => (e, g x)) S := (integrable_const e).prodMk (hg S hs hS)
  have hl₂ : Tendsto (fun n => ∫ x in S, w x • fderiv ℝ Φ (x, un n x) (e, g x)) atTop
      (𝓝 (∫ x in S, w x • fderiv ℝ Φ (x, u x) (e, g x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => c₀ * (C * ‖(e, g x)‖))
      (hinL.mono fun n hn => hw.continuous.aestronglyMeasurable.smul (aestronglyMeasurable_apply
        ((hcontN n hn).aestronglyMeasurable hS.measurableSet) hpair.aestronglyMeasurable)) ?_
      ((hpair.norm.const_mul C).const_mul c₀) ?_
    · filter_upwards [hinL] with n hn
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [norm_smul]
      exact mul_le_mul (hw₀ x hx) (ContinuousLinearMap.le_of_opNorm_le _ (hC _ (hn x hx)) _)
        (norm_nonneg _) hc₀
    · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact ((isBoundedBilinearMap_apply.continuous.tendsto
        (fderiv ℝ Φ (x, u x), (e, g x))).comp
          ((((hΦ.continuousOn_fderiv_of_isOpen hD le_rfl).continuousAt
            (hD.mem_nhds (hmem x (hs hx)))).tendsto.comp (hlim x hx)).prodMk_nhds
              tendsto_const_nhds)).const_smul _
  have hgn1 : ∀ n, Integrable (gn n) := fun n =>
    (GLUA.shrinkingBump n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hig
  have hl₃ : Tendsto (fun n => ∫ x in S, w x • fderiv ℝ Φ (x, un n x) (0, gn n x - g x)) atTop
      (𝓝 0) := by
    have hL1 : Tendsto (fun n => ∫ x, ‖gn n x - K.indicator g x‖) atTop (𝓝 0) := by
      have h0 := LP.tendsto_eLpNorm_normed_convolution_sub (μ := (volume : Measure (ℝ × ℝ)))
        GLUA.tendsto_shrinkingBump_rOut le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hig)
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      refine h1.congr fun n => ?_
      rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm]
      exact (integral_norm_eq_lintegral_enorm ((hgn1 n).sub hig).aestronglyMeasurable).symm
    refine squeeze_zero_norm' ?_ (by simpa using hL1.const_mul (c₀ * max C 0))
    filter_upwards [hinL] with n hn
    have hd := ((hgn1 n).sub hig).norm.const_mul (c₀ * max C 0)
    refine (norm_integral_le_of_norm_le hd.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [norm_smul, Pi.sub_apply, indicator_of_mem (self_subset_cthickening S hx)]
      refine (mul_le_mul (hw₀ x hx) (ContinuousLinearMap.le_of_opNorm_le _
        ((hC _ (hn x hx)).trans (le_max_left _ 0)) _) (norm_nonneg _) hc₀).trans_eq ?_
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), mul_assoc]
    · refine (setIntegral_le_integral hd (.of_forall fun x => by positivity)).trans_eq ?_
      exact integral_const_mul _ _
  have hsplit : ∀ᶠ n in atTop, ∫ x in S, w x • fderiv ℝ Φ (x, un n x) (e, gn n x) =
      (∫ x in S, w x • fderiv ℝ Φ (x, un n x) (e, g x)) +
        ∫ x in S, w x • fderiv ℝ Φ (x, un n x) (0, gn n x - g x) := by
    filter_upwards [hinL] with n hn
    have hbd : ∀ {F : ℝ × ℝ → (ℝ × ℝ) × V}, IntegrableOn F S →
        IntegrableOn (fun x => w x • fderiv ℝ Φ (x, un n x) (F x)) S := fun {F} hF => by
      refine Integrable.mono' ((hF.norm.const_mul C).const_mul c₀)
        (hw.continuous.aestronglyMeasurable.smul (aestronglyMeasurable_apply
          ((hcontN n hn).aestronglyMeasurable hS.measurableSet) hF.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [norm_smul]
      exact mul_le_mul (hw₀ x hx) (ContinuousLinearMap.le_of_opNorm_le _ (hC _ (hn x hx)) _)
        (norm_nonneg _) hc₀
    rw [← integral_add (hbd hpair) (hbd (F := fun x => (0, gn n x - g x))
      ((integrable_const (0 : ℝ × ℝ)).prodMk ((hgn1 n).integrableOn.sub (hg S hs hS))))]
    refine setIntegral_congr_fun hS.measurableSet fun x _ => ?_
    rw [← smul_add, ← map_add, Prod.mk_add_mk, add_zero, add_sub_cancel]
  have hrhs := (hl₂.add hl₃).congr' (hsplit.mono fun n hn => hn.symm)
  rw [add_zero] at hrhs
  have heq := tendsto_nhds_unique hl₁ (hrhs.neg.congr' (hid.mono fun n hn => hn.symm))
  have hOS : ∀ F : ℝ × ℝ → W, (∀ x ∉ S, F x = 0) → ∫ x in O, F x = ∫ x in S, F x := fun F hF => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun hxS => hx (hs hxS),
      setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  rw [hOS _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]),
    hOS _ (fun x hx => by simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]), heq, neg_neg]

/-- **A section in the coordinates of the target.**  Inside the strip a section followed by a
smooth map is continuous, with weak derivatives that are locally in `L^p`. -/
theorem hasWeakPartial_comp_section {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ξ : TR.StripSections d p) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ strip)
    {D : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hD : IsOpen D) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → W}
    (hΦ : ContDiffOn ℝ 1 Φ D) (hmem : ∀ x ∈ O, (x, CR.rep ξ x) ∈ D) :
    ContinuousOn (fun x => Φ (x, CR.rep ξ x)) O ∧
      (HasWeakPartial O (1, 0) (fun x => Φ (x, CR.rep ξ x))
          (fun x => fderiv ℝ Φ (x, CR.rep ξ x) ((1, 0), (CR.jet ξ x).2.1)) ∧
        HasWeakPartial O (0, 1) (fun x => Φ (x, CR.rep ξ x))
          fun x => fderiv ℝ Φ (x, CR.rep ξ x) ((0, 1), (CR.jet ξ x).2.2)) ∧
      ∀ K ⊆ O, IsCompact K →
        MemLp (fun x => fderiv ℝ Φ (x, CR.rep ξ x) ((1, 0), (CR.jet ξ x).2.1)) p
            (volume.restrict K) ∧
          MemLp (fun x => fderiv ℝ Φ (x, CR.rep ξ x) ((0, 1), (CR.jet ξ x).2.2)) p
            (volume.restrict K) := by
  have hu : ContinuousOn (CR.rep ξ) O := (CR.continuousOn_rep ξ).mono hOs
  have hpair : ContinuousOn (fun x => (x, CR.rep ξ x)) O := continuousOn_id.prodMk hu
  have hc : ContinuousOn (fun x => fderiv ℝ Φ (x, CR.rep ξ x)) O :=
    (hΦ.continuousOn_fderiv_of_isOpen hD le_rfl).comp hpair hmem
  have hLp : ∀ {L : ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ)} (e : ℝ × ℝ),
      ∀ K ⊆ O, IsCompact K → MemLp (fun x => fderiv ℝ Φ (x, CR.rep ξ x) (e, L (CR.jet ξ x))) p
        (volume.restrict K) := fun {L} e K hK hKc => by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    have hg : MemLp (fun x => L (CR.jet ξ x)) p (volume.restrict K) :=
      (L.comp_memLp' (Lp.memLp (CR.jet ξ))).mono_measure
        (Measure.restrict_mono (hK.trans hOs) le_rfl)
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hc.mono hK)
    refine (((memLp_const ‖e‖).add hg.norm).const_mul C).of_le_mul (c := 1)
      (aestronglyMeasurable_apply ((hc.mono hK).aestronglyMeasurable hKc.measurableSet)
        (aestronglyMeasurable_const.prodMk hg.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
    rw [one_mul, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hC x hx) _).trans
      (mul_le_mul_of_nonneg_left ?_ h0)
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hint : ∀ {L : ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ)},
      ∀ K ⊆ O, IsCompact K → IntegrableOn (fun x => L (CR.jet ξ x)) K := fun {L} K hK hKc => by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    exact ((L.comp_memLp' (Lp.memLp (CR.jet ξ))).mono_measure
      (Measure.restrict_mono (hK.trans hOs) le_rfl)).integrable Fact.out
  let Ls := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  let Lt := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  have he : (fun x => (CR.jet ξ x).1) =ᵐ[volume.restrict O] CR.rep ξ :=
    ae_mono (Measure.restrict_mono hOs le_rfl) (CR.rep_ae_eq ξ)
  refine ⟨hΦ.continuousOn.comp hpair hmem,
    ⟨hasWeakPartial_comp_smooth hO hD hΦ hu hmem (hint (L := Ls))
      ((ξ.2.1.1.mono hOs).congr he EventuallyEq.rfl),
    hasWeakPartial_comp_smooth hO hD hΦ hu hmem (hint (L := Lt))
      ((ξ.2.1.2.mono hOs).congr he EventuallyEq.rfl)⟩,
    fun K hK hKc => ⟨hLp (L := Ls) (1, 0) K hK hKc, hLp (L := Lt) (0, 1) K hK hKc⟩⟩

end BorderedFloer.Strips
