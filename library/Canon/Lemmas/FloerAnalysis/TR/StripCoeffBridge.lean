/-
The strip equation as a quasilinear map, and closeness in the Sobolev norm of its zeros.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartCoefficients
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TR.CloseInW
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripEquation

/-!
# The strip equation as a quasilinear map

At a fixed parameter the strip equation is a quasilinear map in the sense of gluing, and its
derivative in the section is the linearisation.  So zeros of nearby strip equations that are
uniformly close to a zero with Fredholm linearisation are close in the Sobolev norm.

## Main results

* `FloerAnalysis.TR.exists_stripJets`: values and derivatives on the space of sections.
* `FloerAnalysis.TR.exists_coefficients_of_isStripCoeff`: the coefficients.
* `FloerAnalysis.TR.op_eq_stripMap`, `FloerAnalysis.TR.fderiv_stripMap_slice`: the map and its
  derivative.
* `FloerAnalysis.TR.tendsto_section_of_stripMap_eq_zero`: uniform closeness gives closeness in
  the Sobolev norm.
-/

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- A quasilinear map is differentiable, with derivative its linearisation, at a point with
values well inside the ball of its coefficients. -/
theorem hasFDerivAt_op {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V) {ξ : W}
    (hξ : c.InBall J ξ) {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ᵐ x ∂μ, ‖J.val ξ x‖ + m ≤ c.radius) :
    HasFDerivAt (c.op J) (c.deriv J hξ) ξ := by
  set B := c.bound * (‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun e : W => ‖e‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (B * J.supConst) ?_
  have hsmall : ∀ᶠ e : W in 𝓝 0, J.supConst * ‖e‖ ≤ m := by
    have : Tendsto (fun e : W => J.supConst * ‖e‖) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_norm_zero.const_mul J.supConst
    exact this.eventually_le_const hm
  filter_upwards [hsmall] with e he
  have hin : c.InBall J (ξ + e) := by
    filter_upwards [hmargin, J.ae_norm_val_le e,
      (J.val.map_add ξ e) ▸ Lp.coeFn_add (J.val ξ) (J.val e)] with x h₁ h₂ h₃
    rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  refine (c.norm_op_add_sub_deriv_le J (mul_nonneg J.supConst_nonneg (norm_nonneg e)) hξ hin
    (J.ae_norm_val_le e)).trans_eq ?_
  rw [Real.norm_of_nonneg (by positivity)]
  ring

namespace TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The values and the two derivatives of a section, as jets in the sense of gluing; the values
determine the section. -/
theorem exists_stripJets (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ J : GLUB.Jets (volume.restrict strip) p (Fin d → ℂ) (StripSections d p),
      Function.Injective J.val ∧ ∀ ξ, ∀ᵐ x ∂volume.restrict strip,
        J.val ξ x = (CR.jet ξ x).1 ∧ J.ds ξ x = (CR.jet ξ x).2.1 ∧
          J.dt ξ x = (CR.jet ξ x).2.2 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_rep_le (d := d) (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp hp'
  set E := Fin d → ℂ
  set L₀ : E × E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E × E)
  set L₁ : E × E × E →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  set L₂ : E × E × E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  set S : StripSections d p →L[ℝ] Lp (E × E × E) p (volume.restrict strip) :=
    (StripSections d p).subtypeL
  have hco : ∀ (L : E × E × E →L[ℝ] E) (ξ : StripSections d p),
      (L.compLpL p _).comp S ξ =ᵐ[volume.restrict strip] fun x => L (CR.jet ξ x) :=
    fun L ξ => L.coeFn_compLpL (CR.jet ξ)
  refine ⟨{ val := (L₀.compLpL p _).comp S
            ds := (L₁.compLpL p _).comp S
            dt := (L₂.compLpL p _).comp S
            supConst := C
            supConst_nonneg := hC0
            ae_norm_val_le := fun ξ => ?_ }, ?_, fun ξ => ?_⟩
  · filter_upwards [hco L₀ ξ, CR.rep_ae_eq ξ,
      (ae_restrict_mem CR.measurableSet_strip : ∀ᵐ x ∂volume.restrict strip, x ∈ strip)]
      with x hx hx' hxs
    exact (congrArg norm (hx.trans hx')).trans_le (hC ξ x hxs)
  · refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    have h0 : (fun x => (CR.jet ξ x).1) =ᵐ[volume.restrict strip] fun _ => (0 : E) := by
      filter_upwards [hco L₀ ξ, (Lp.eq_zero_iff_ae_eq_zero.1 hξ)] with x hx hx'
      exact hx.symm.trans hx'
    obtain ⟨h1, h2⟩ := ξ.2.1
    have hz : ∀ v, HasWeakPartial strip v (fun x => (CR.jet ξ x).1) fun _ => (0 : E) := fun v =>
      (hasWeakPartial_zero strip v).congr h0.symm (EventuallyEq.rfl)
    have hmem : ∀ L : E × E × E →L[ℝ] E,
        MemLp (fun x => L (CR.jet ξ x)) p (volume.restrict strip) :=
      fun L => L.comp_memLp' (Lp.memLp (CR.jet ξ))
    have hμ : (volume : Measure (ℝ × ℝ)).restrict (interior strip) = volume.restrict strip :=
      LP.restrict_interior_strip
    have e1 : (fun x => (CR.jet ξ x).2.1) =ᵐ[volume.restrict strip] fun _ => (0 : E) := by
      rw [← hμ]; exact h1.ae_eq (hz _) (hmem L₁) MemLp.zero'
    have e2 : (fun x => (CR.jet ξ x).2.2) =ᵐ[volume.restrict strip] fun _ => (0 : E) := by
      rw [← hμ]; exact h2.ae_eq (hz _) (hmem L₂) MemLp.zero'
    refine Subtype.ext (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    filter_upwards [h0, e1, e2] with x a b c
    exact Prod.ext a (Prod.ext b c)
  · filter_upwards [hco L₀ ξ, hco L₁ ξ, hco L₂ ξ] with x a b c
    exact ⟨a, b, c⟩

variable {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}

/-- The coefficients at one parameter, on a closed ball inside the ball of the strip
coefficients, as coefficients of a quasilinear map. -/
theorem exists_coefficients_of_isStripCoeff (p : ℝ≥0∞) (h : IsStripCoeff U ρ R a b) {c : P}
    (hc : c ∈ U) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∃ C : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ),
      C.radius = r ∧ (∀ x v, C.a x v = a x (c, v)) ∧ (∀ x v, C.b x v = b x (c, v)) ∧
        ∀ x ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
          C.Db x v = fderiv ℝ (fun v => b x (c, v)) v := by
  set E := Fin d → ℂ
  set V : Set ((ℝ × ℝ) × E) := univ ×ˢ ball 0 ρ
  have hV : IsOpen V := isOpen_univ.prod isOpen_ball
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hsub : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r ⊆ V :=
    fun q hq => ⟨mem_univ _, closedBall_subset_ball hrρ hq.2⟩
  have hι : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E => (q.1, c, q.2) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × E => (q.1, c, q.2))
      (V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ) (strip ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.2.1, hc, hq.1.2⟩
  have ha : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E => a q.1 (c, q.2))
      (V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ) := h.contDiffOn_lead.comp hι.contDiffOn hmaps
  have hb : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E => b q.1 (c, q.2))
      (V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ) := h.contDiffOn_zero.comp hι.contDiffOn hmaps
  have hend : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → ∀ v ∈ closedBall (0 : E) r,
      a x (c, v) = a (GLUB.clampTime R' x) (c, v) ∧
        b x (c, v) = b (GLUB.clampTime R' x) (c, v) := by
    rintro ⟨s, t⟩ hs v hv
    have hz : (c, v) ∈ U ×ˢ ball 0 ρ := ⟨hc, closedBall_subset_ball hrρ hv⟩
    rcases le_total R' t with ht | ht
    · have hcl : GLUB.clampTime R' (s, t) = (s, R') := by
        simp only [GLUB.clampTime, min_eq_left ht]
        rw [max_eq_right (by linarith)]
      have h1 := h.static_pos s hs t ((le_max_left _ _).trans ht) _ hz
      have h2 := h.static_pos s hs R' (le_max_left _ _) _ hz
      rw [hcl]
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    rcases le_total t (-R') with ht' | ht'
    · have hcl : GLUB.clampTime R' (s, t) = (s, -R') := by
        simp only [GLUB.clampTime, min_eq_right ht]
        rw [max_eq_left ht']
      have h1 := h.static_neg s hs t (ht'.trans (neg_le_neg (le_max_left _ _))) _ hz
      have h2 := h.static_neg s hs (-R') (neg_le_neg (le_max_left _ _)) _ hz
      rw [hcl]
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hcl : GLUB.clampTime R' (s, t) = (s, t) := by
        simp only [GLUB.clampTime, min_eq_right ht]
        rw [max_eq_right ht']
      rw [hcl]
      exact ⟨rfl, rfl⟩
  obtain ⟨Da, Ca, hCa, hDac, hDa⟩ :=
    GLUB.exists_fibre_bounds hV ha hR' hsub fun x hx v hv => (hend x hx v hv).1
  obtain ⟨Db, Cb, hCb, hDbc, hDb⟩ :=
    GLUB.exists_fibre_bounds hV hb hR' hsub fun x hx v hv => (hend x hx v hv).2
  have hstrip : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.1 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [(ae_restrict_mem CR.measurableSet_strip :
      ∀ᵐ x ∂volume.restrict strip, x ∈ strip)] with x hx using hx.1
  have hB : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r ⊆
      V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ := fun q hq => ⟨hsub hq, hq.1, mem_univ _⟩
  refine ⟨{
    a := fun x v => a x (c, v)
    b := fun x v => b x (c, v)
    Da := Da
    Db := Db
    radius := r
    bound := max Ca Cb
    radius_pos := hr
    bound_nonneg := le_max_of_le_left hCa
    ae_hasFDeriv_a := ?_
    ae_hasFDeriv_b := ?_
    ae_bound := ?_
    ae_lipschitz := ?_
    aestronglyMeasurable_comp := ?_
    memLp_b_zero := ?_ }, rfl, fun _ _ => rfl, fun _ _ => rfl, fun x hx v hv => ?_⟩
  · filter_upwards [hstrip] with x hx z hz using (hDa x hx z hz).1
  · filter_upwards [hstrip] with x hx z hz using (hDb x hx z hz).1
  · filter_upwards [hstrip] with x hx z hz
    exact ⟨(hDa x hx z hz).2.1.trans (le_max_left _ _),
      (hDa x hx z hz).2.2.1.trans (le_max_left _ _),
      (hDb x hx z hz).2.2.1.trans (le_max_right _ _)⟩
  · filter_upwards [hstrip] with x hx z hz z' hz'
    exact ⟨((hDa x hx z hz).2.2.2 z' hz').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      ((hDb x hx z hz).2.2.2 z' hz').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · intro u hu hmem
    exact ⟨GLUB.aestronglyMeasurable_comp_strip hr (ha.continuousOn.mono hB) hu hmem,
      GLUB.aestronglyMeasurable_comp_strip hr (hb.continuousOn.mono hB) hu hmem,
      GLUB.aestronglyMeasurable_comp_strip (f := fun q => Da q.1 q.2) hr hDac hu hmem,
      GLUB.aestronglyMeasurable_comp_strip (f := fun q => Db q.1 q.2) hr hDbc hu hmem⟩
  · set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R') R'
    have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
    have hzero : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
        b x (c, 0) = K.indicator (fun x => b x (c, 0)) x := by
      filter_upwards [hstrip] with x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
      rw [indicator_of_notMem hxK]
      refine h.end_zero x ⟨hx, mem_univ _⟩ ?_ c hc
      by_contra hlt
      exact hxK ⟨hx, abs_le.1 ((not_le.1 hlt).le.trans (le_max_left _ _))⟩
    refine (memLp_indicator_iff_restrict hK).2 ?_ |>.ae_eq (hzero.mono fun x h => h.symm)
    have : IsFiniteMeasure (((volume : Measure (ℝ × ℝ)).restrict strip).restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
    refine MemLp.of_bound ((GLUB.aestronglyMeasurable_comp_strip hr (hb.continuousOn.mono hB)
      (x := fun _ => (0 : E)) aestronglyMeasurable_const
      (Eventually.of_forall fun _ => mem_closedBall_self hr.le)).restrict) Cb ?_
    filter_upwards [ae_restrict_of_ae hstrip] with x hx
    exact (hDb x hx 0 (mem_closedBall_self hr.le)).2.1
  · have hd : DifferentiableAt ℝ (fun v => b x (c, v)) v := by
      have hcd : ContDiffOn ℝ ∞ (fun v : E => b x (c, v)) (ball 0 ρ) :=
        h.contDiffOn_zero.comp (contDiff_const.prodMk
          (contDiff_const.prodMk contDiff_id)).contDiffOn fun w hw => ⟨hx, hc, hw⟩
      exact (hcd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrρ hv))).differentiableAt
        (by simp)
    exact (uniqueDiffOn_convex (convex_closedBall 0 r)
      ((nonempty_ball.2 hr).mono (ball_subset_interior_closedBall)) v hv).eq (hDb x hx.1 v hv).1
        hd.hasFDerivAt.hasFDerivWithinAt

variable {c : P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- With these coefficients the quasilinear map is the strip equation. -/
theorem op_eq_stripMap (J : GLUB.Jets (volume.restrict strip) p (Fin d → ℂ) (StripSections d p))
    (hJ : ∀ ξ, ∀ᵐ x ∂volume.restrict strip,
      J.val ξ x = (CR.jet ξ x).1 ∧ J.ds ξ x = (CR.jet ξ x).2.1 ∧ J.dt ξ x = (CR.jet ξ x).2.2)
    {C : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
    (ha : ∀ x v, C.a x v = a x (c, v)) (hb : ∀ x v, C.b x v = b x (c, v))
    {ξ : StripSections d p} (hξ : C.InBall J ξ) : C.op J ξ = stripMap a b (c, ξ) := by
  have heq : C.opFun J ξ =ᵐ[volume.restrict strip] fun x => jetExpr a b x (c, CR.jet ξ x) := by
    filter_upwards [hJ ξ] with x hx
    obtain ⟨h₀, h₁, h₂⟩ := hx
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, jetExpr, ha, hb, h₀, h₁, h₂]
  have hm := (C.memLp_opFun J hξ).ae_eq heq
  refine Lp.ext ((C.coeFn_op J hξ).trans (heq.trans ?_))
  rw [stripMap, dif_pos hm]
  exact hm.coeFn_toLp.symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The derivative of the strip equation in the section is the linearisation. -/
theorem fderiv_stripMap_slice
    (J : GLUB.Jets (volume.restrict strip) p (Fin d → ℂ) (StripSections d p))
    (hJ : ∀ ξ, ∀ᵐ x ∂volume.restrict strip,
      J.val ξ x = (CR.jet ξ x).1 ∧ J.ds ξ x = (CR.jet ξ x).2.1 ∧ J.dt ξ x = (CR.jet ξ x).2.2)
    {C : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
    (ha : ∀ x v, C.a x v = a x (c, v)) (hb : ∀ x v, C.b x v = b x (c, v))
    {ξ : StripSections d p} (hξ : C.InBall J ξ) {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ᵐ x ∂volume.restrict strip, ‖J.val ξ x‖ + m ≤ C.radius) :
    HasFDerivAt (fun η => stripMap a b (c, η)) (C.deriv J hξ) ξ := by
  refine (hasFDerivAt_op J C hξ hm hmargin).congr_of_eventuallyEq ?_
  have hsmall : ∀ᶠ η : StripSections d p in 𝓝 ξ, J.supConst * ‖η - ξ‖ ≤ m := by
    have : Tendsto (fun η => J.supConst * ‖η - ξ‖) (𝓝 ξ) (𝓝 0) :=
      ((continuous_id.sub continuous_const).norm.const_mul J.supConst).tendsto' ξ 0 (by simp)
    exact this.eventually_le_const hm
  filter_upwards [hsmall] with η hη
  refine (op_eq_stripMap J hJ ha hb ?_).symm
  filter_upwards [hmargin, J.ae_norm_val_le (η - ξ),
    (J.val.map_add ξ (η - ξ)) ▸ Lp.coeFn_add (J.val ξ) (J.val (η - ξ))] with x h₁ h₂ h₃
  rw [add_sub_cancel] at h₃
  rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
  exact (norm_add_le _ _).trans (by linarith)

/-- Zeros of nearby strip equations that converge uniformly to a zero with finite-dimensional
kernel and closed range of the linearisation converge in the Sobolev norm. -/
theorem tendsto_section_of_stripMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤) {ι : Type*}
    {l : Filter ι} (h : IsStripCoeff U ρ R a b) {an : ι → LeadCoeff d P}
    {bn : ι → ZeroCoeff d P} (hn : ∀ i, IsStripCoeff U ρ R (an i) (bn i)) (hc : c ∈ U)
    {r : ℝ} (hrρ : r < ρ) {ξ : StripSections d p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x ∈ strip, ‖CR.rep ξ x‖ + r₀ ≤ r) (hzero : stripMap a b (c, ξ) = 0)
    [FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun η => stripMap a b (c, η)) ξ :
      StripSections d p →ₗ[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)))]
    (hrange : IsClosed (Set.range (fderiv ℝ (fun η => stripMap a b (c, η)) ξ)))
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an i x (c, v) - a x (c, v)‖ ≤ ε ∧ ‖bn i x (c, 0) - b x (c, 0)‖ ≤ ε ∧
        ‖fderiv ℝ (fun v => bn i x (c, v)) v - fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε)
    {η : ι → StripSections d p}
    (hsup : ∀ m > 0, ∀ᶠ i in l, ∀ x ∈ strip, ‖CR.rep (η i) x - CR.rep ξ x‖ ≤ m)
    (hη : ∀ᶠ i in l, stripMap (an i) (bn i) (c, η i) = 0) : Tendsto η l (𝓝 ξ) := by
  have hs : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ strip :=
    ae_restrict_mem CR.measurableSet_strip
  have hr : 0 < r := by
    have h1 := hξr (0, 0) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
    linarith [norm_nonneg (CR.rep ξ (0, 0))]
  obtain ⟨J, hinj, hJ⟩ := exists_stripJets (d := d) hp hp'
  have hval : ∀ ζ : StripSections d p,
      ∀ᵐ x ∂volume.restrict strip, J.val ζ x = CR.rep ζ x := fun ζ => by
    filter_upwards [hJ ζ, CR.rep_ae_eq ζ] with x hx hx' using hx.1.trans hx'
  obtain ⟨C, hCr, hCa, hCb, hCD⟩ := exists_coefficients_of_isStripCoeff p h hc hr hrρ
  choose Cn hCnr hCna hCnb hCnD using fun i =>
    exists_coefficients_of_isStripCoeff p (hn i) hc hr hrρ
  have hmargin : ∀ᵐ x ∂volume.restrict strip, ‖J.val ξ x‖ + r₀ ≤ r := by
    filter_upwards [hval ξ, hs] with x hx hxs
    rw [hx]; exact hξr x hxs
  have hin : C.InBall J ξ := hmargin.mono fun x hx => by
    rw [mem_closedBall_zero_iff, hCr]; linarith
  have hD : fderiv ℝ (fun η => stripMap a b (c, η)) ξ = C.deriv J hin :=
    (fderiv_stripMap_slice J hJ hCa hCb hin hr₀ (hmargin.mono fun x hx => hCr.symm ▸ hx)).fderiv
  have : FiniteDimensional ℝ (LinearMap.ker (C.deriv J hin : StripSections d p →ₗ[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip))) := by
    rw [← hD]; infer_instance
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-max R 0) (max R 0)
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hb0 : Tendsto (fun i => eLpNorm (fun x => (Cn i).b x 0 - C.b x 0) p
      (volume.restrict strip)) l (𝓝 0) := by
    set L : ℝ≥0∞ := (volume K) ^ p.toReal⁻¹
    have hL : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ L * ENNReal.ofReal ε ≤ e := by
      have : Tendsto (fun ε : ℝ => L * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have h0 := ENNReal.Tendsto.const_mul (a := L)
          ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
          (Or.inr hL)
        simpa using h0
      obtain ⟨ε, h1, h2⟩ := ((this.eventually_le_const he).and self_mem_nhdsWithin).exists
      exact ⟨ε, h2, h1⟩
    filter_upwards [hclose ε hε] with i hi
    have hle : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
        ‖(Cn i).b x 0 - C.b x 0‖ ≤ ‖K.indicator (fun _ => ε) x‖ := by
      filter_upwards [hs] with x hxs
      rw [hCnb, hCb]
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_of_nonneg hε.le]
        exact (hi x hxs 0 (mem_closedBall_self hr.le)).2.1
      · have hR : R ≤ |x.2| := by
          by_contra hlt
          exact hxK ⟨hxs.1, abs_le.1 ((not_le.1 hlt).le.trans (le_max_left _ _))⟩
        rw [(hn i).end_zero x hxs hR c hc, h.end_zero x hxs hR c hc, sub_self, norm_zero]
        exact norm_nonneg _
    refine (eLpNorm_mono_ae hle).trans (le_trans ?_ hεe)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK]
    refine (eLpNorm_le_of_ae_bound (C := ε) (Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg hε.le])).trans ?_
    gcongr
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _)
      (inv_nonneg.2 ENNReal.toReal_nonneg)
  have h0 : Tendsto (fun i => η i - ξ) l (𝓝 0) := by
    refine tendsto_zero_of_op_eq_zero J hinj C Cn (r := r) hr₀ hmargin hr.le hCr.ge
      (fun i => (hCnr i).ge) hin (by rw [op_eq_stripMap J hJ hCa hCb hin]; exact hzero)
      (by rw [← hD]; exact hrange) (fun ε hε => ?_) hb0 (fun m hm => ?_) ?_
    · filter_upwards [hclose ε hε] with i hi
      filter_upwards [hs] with x hxs z hz
      rw [hCna, hCa, hCnD i x hxs z hz, hCD x hxs z hz]
      exact ⟨(hi x hxs z hz).1, (hi x hxs z hz).2.2⟩
    · filter_upwards [hsup m hm] with i hi
      filter_upwards [hval (η i - ξ), hs] with x hx hxs
      rw [hx, map_sub]
      exact hi x hxs
    · filter_upwards [hη, hsup r₀ hr₀] with i hi hs₁
      rw [add_sub_cancel, op_eq_stripMap J hJ (hCna i) (hCnb i) ?_]
      · exact hi
      filter_upwards [hval (η i), hs] with x hx hxs
      rw [mem_closedBall_zero_iff, hx, hCnr]
      linarith [norm_le_norm_add_norm_sub' (CR.rep (η i) x) (CR.rep ξ x), hs₁ x hxs, hξr x hxs]
  simpa using h0.add_const ξ

end TR

end FloerAnalysis
