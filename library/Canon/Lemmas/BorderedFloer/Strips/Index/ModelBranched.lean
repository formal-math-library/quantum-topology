/-
The branched system of the linearisation of a model at its centre.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.IndexInstance
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelOperator

/-!
# The branched system at the centre of a model

At the family zero the linearised equation of a model has, before the cut-off, the structure of the
fibre in each chart as leading coefficient and the fibre derivative of the term of order zero, which
turns by `-π / 2` at the ends.  With the changes of frame along the centre they form a branched
system, whose readings, cut-offs and coefficients are those of the model, so that the index of the
branched system is the index of the linearisation.

## Main results

* `BorderedFloer.Strips.CurveModel.operatorZero_zero`: the term of order zero at the centre.
* `BorderedFloer.Strips.CurveModel.exists_branchedSystem`: the branched system.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The coordinates of a chart are those of its part of the strip. -/
theorem preimage_target (i : Fin M.cover.size) :
    equivRealProdCLM.symm ⁻¹' (M.cover.chart i).target = strip ∩ chartPart (M.cover.chart i) := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => M.mem_target hx
  have h := M.coord_mem ((M.cover.chart i).map_target' hx)
  rwa [(M.cover.chart i).right_inv' hx, ContinuousLinearEquiv.apply_symm_apply] at h

/-- The leading coefficient at the centre before the cut-off is smooth. -/
theorem contDiffOn_rawLead_base (i : Fin M.cover.size) :
    ContDiffOn ℝ ∞ (fun x => M.rawLead i x (M.base, 0)) (strip ∩ chartPart (M.cover.chart i)) := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hd := M.flat_data i hi
    obtain ⟨hPs, hP⟩ := hd.fibre_facts
    have hall : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin 1 → ℂ) =>
        pullLead (fibreChart (M.expMap i) (M.map i))
          (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)) q.1 q.2)
        ((strip ∩ chartPart (M.cover.chart i)) ×ˢ M.domain ×ˢ ball 0 M.radius) :=
      contDiffOn_pullLead hd.uniqueDiffOn isOpen_ball hPs (fun x hx w hw => (hP x hx w hw).1)
        (fun x hx w hw => (hP x hx w hw).2) hd.contDiffOn_equationLead
    have hsel : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => (x, ((M.base, 0) :
        (P × M.data.Parameter) × (Fin 1 → ℂ)))) (strip ∩ chartPart (M.cover.chart i)) :=
      contDiffOn_id.prodMk contDiffOn_const
    have hmem : MapsTo (fun x : ℝ × ℝ => (x, ((M.base, 0) :
        (P × M.data.Parameter) × (Fin 1 → ℂ)))) (strip ∩ chartPart (M.cover.chart i))
        ((strip ∩ chartPart (M.cover.chart i)) ×ˢ M.domain ×ˢ ball 0 M.radius) :=
      fun x hx => ⟨hx, M.isOpen_domain.2, mem_ball_self M.radius_pos⟩
    refine (hall.comp hsel hmem).congr fun x _ => ?_
    simp only [rawLead, if_pos hi, Function.comp_apply]
  · simp only [rawLead, if_neg hi]
    refine (contDiffOn_const (c := scalarEquiv.symm.toContinuousLinearMap.comp
      (mulI.comp scalarEquiv.toContinuousLinearMap))).congr fun x hx => ?_
    simp only [eastRaw, base]
    rw [standardLead_of_holomorphic ((M.east_data i hi).holomorphic x hx)]

variable [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp)
include hv

omit [BorderedRiemannSurface X] in
/-- Off east infinity it is the structure of the fibre at the centre. -/
theorem rawLead_base_eq_valueStructure {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) :
    M.rawLead i (equivRealProdCLM ((M.cover.chart i).toFun q)) (M.base, 0) =
      M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p) i q := by
  have h0 : M.cover.patch (M.cover.frameChange M.centre)
      (0 : Fin M.cover.size → TR.StripSections 1 p) i q = 0 := by
    simp [SourceCover.patch]
  rw [M.rawLead_eq (z := (M.base, 0)) (M.coord_mem hq) (by rwa [M.chartPoint_coord hq])
    M.isOpen_domain.2 ?_ (mem_ball_self M.radius_pos), valueStructure, h0]
  rw [M.chartPoint_coord hq, show M.base.2 = 0 from rfl, DeformationData.deform_zero]
  exact hv.strip q (disjoint_left.1 (M.cover.disjoint_source i) hq)

variable [CompactSpace X] (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The term of order zero at the centre** is the fibre derivative of that of the model; it is
smooth. -/
theorem operatorZero_zero (i : Fin M.cover.size) :
    (∀ x, M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p) i x =
      (fderiv ℝ (M.zero i x) (M.base, 0)).comp
        (ContinuousLinearMap.inr ℝ (P × M.data.Parameter) (Fin 1 → ℂ))) ∧
      ContDiffOn ℝ ∞ (M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p) i)
        strip := by
  have hA : ∀ x, M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p) i x =
      (fderiv ℝ (M.zero i x) (M.base, 0)).comp
        (ContinuousLinearMap.inr ℝ (P × M.data.Parameter) (Fin 1 → ℂ)) := fun x =>
    ContinuousLinearMap.ext fun w => by
      simp [operatorZero, TR.linZero_apply, readAt_apply, map_zero]
  refine ⟨hA, ?_⟩
  set f := fun q : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin 1 → ℂ) => M.zero i q.1 q.2
  set O : Set ((P × M.data.Parameter) × (Fin 1 → ℂ)) := M.domain ×ˢ ball 0 M.radius
  set z₀ : (P × M.data.Parameter) × (Fin 1 → ℂ) := (M.base, 0)
  have hO : IsOpen O := M.isOpen_domain.1.prod isOpen_ball
  have hz₀ : z₀ ∈ O := ⟨M.isOpen_domain.2, mem_ball_self M.radius_pos⟩
  have hf : ContDiffOn ℝ ∞ f (strip ×ˢ O) := (M.isSmoothStripCoeff i).contDiffOn_zero
  have hu : UniqueDiffOn ℝ (strip ×ˢ O) := TR.uniqueDiffOn_strip.prod hO.uniqueDiffOn
  refine (((hf.fderivWithin hu (m := ∞) (by simp)).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun x hx => ⟨hx, hz₀⟩).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ)
        ((P × M.data.Parameter) × (Fin 1 → ℂ))))).clm_comp (contDiffOn_const
      (c := ContinuousLinearMap.inr ℝ (P × M.data.Parameter) (Fin 1 → ℂ))) |>.congr fun x hx => ?_
  have h := ((hf (x, z₀) ⟨hx, hz₀⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hd : HasFDerivAt (M.zero i x) ((fderivWithin ℝ f (strip ×ˢ O) (x, z₀)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) _)) z₀ :=
    (h.comp z₀ (hasFDerivAt_prodMk_right x z₀).hasFDerivWithinAt
      fun z (hz : z ∈ O) => (⟨hx, hz⟩ : (x, z) ∈ strip ×ˢ O)).hasFDerivAt (hO.mem_nhds hz₀)
  rw [hA, hd.fderiv]
  rfl

/-- Where the cut-off is one beyond the height the term of order zero at the centre turns by
`-π / 2`. -/
theorem operatorZero_zero_end {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ strip)
    (h1 : M.cutoff i x = 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hxR : M.height + 1 ≤ ε * x.2) :
    M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p) i x =
      CR.diagTerm (fun _ _ => -(Real.pi / 2)) (0, 0) := by
  have hi : Disjoint (M.cover.nbhd i) E := by
    by_contra hi
    refine one_ne_zero (h1.symm.trans ((M.east_data i hi).cutoff_bounded x ?_))
    rcases hε with rfl | rfl
    · linarith [le_abs_self x.2]
    · linarith [neg_le_abs x.2]
  have hc := (M.flat_data i hi).cutoff_static x.1 hx.1
  have h1' : M.cutoff i (x.1, ε * (M.height + 1)) = 1 := by
    rcases hε with rfl | rfl
    · rw [one_mul, ← hc.1 x.2 (by linarith)]
      exact h1
    · rw [neg_one_mul, ← hc.2 x.2 (by linarith)]
      exact h1
  have hst : ∀ z ∈ M.domain ×ˢ ball (0 : Fin 1 → ℂ) M.radius,
      M.zero i x z = M.zero i (x.1, ε * (M.height + 1)) z := fun z hz => by
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact ((M.isSmoothStripCoeff i).static_pos x.1 hx.1 x.2 (by linarith) z hz).2
    · rw [neg_one_mul]
      exact ((M.isSmoothStripCoeff i).static_neg x.1 hx.1 x.2 (by linarith) z hz).2
  have hmem : (M.base, (0 : Fin 1 → ℂ)) ∈ M.domain ×ˢ ball (0 : Fin 1 → ℂ) M.radius :=
    ⟨M.isOpen_domain.2, mem_ball_self M.radius_pos⟩
  have he : M.zero i x =ᶠ[𝓝 (M.base, 0)]
      ⇑(((-(Real.pi / 2)) • Gauge.mulI 1).comp
        (ContinuousLinearMap.snd ℝ (P × M.data.Parameter) (Fin 1 → ℂ))) := by
    filter_upwards [(M.isOpen_domain.1.prod isOpen_ball).mem_nhds hmem] with z hz
    rw [hst z hz, M.zero_end_of_cutoff_one i hε hx.1 h1' hz.2]
    simp
  rw [(M.operatorZero_zero hv hbd i).1, he.fderiv_eq, ContinuousLinearMap.fderiv]
  ext w l
  simp [Complex.real_smul, Subsingleton.elim l 0]
  ring

omit [BorderedRiemannSurface X] [CompactSpace X] hv in
/-- Beyond the height, where the cut-off is one at two points over one abscissa, the structure at
the centre is the same. -/
theorem rawLead_base_static {i : Fin M.cover.size} {x y : ℝ × ℝ}
    (hx : x ∈ strip ∩ chartPart (M.cover.chart i)) (hy : y ∈ strip ∩ chartPart (M.cover.chart i))
    (hx1 : M.cutoff i x = 1) (hy1 : M.cutoff i y = 1) (hxy : x.1 = y.1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hxR : M.height + 1 ≤ ε * x.2) (hyR : M.height + 1 ≤ ε * y.2) :
    M.rawLead i x (M.base, 0) = M.rawLead i y (M.base, 0) := by
  have hball : (0 : Fin 1 → ℂ) ∈ ball (0 : Fin 1 → ℂ) M.radius := mem_ball_self M.radius_pos
  have hz : (M.base, (0 : Fin 1 → ℂ)) ∈ M.domain ×ˢ ball (0 : Fin 1 → ℂ) M.radius :=
    ⟨M.isOpen_domain.2, hball⟩
  have hS := M.isSmoothStripCoeff i
  have key : ∀ w ∈ strip, M.height + 1 ≤ ε * w.2 →
      M.lead i w (M.base, 0) = M.lead i (w.1, ε * (M.height + 1)) (M.base, 0) := fun w hw hwR => by
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact (hS.static_pos w.1 hw.1 w.2 (by linarith) _ hz).1
    · rw [neg_one_mul]
      exact (hS.static_neg w.1 hw.1 w.2 (by linarith) _ hz).1
  rw [← M.lead_eq_rawLead hx hx1 (z := (M.base, 0)) hball,
    ← M.lead_eq_rawLead hy hy1 (z := (M.base, 0)) hball, key x hx.1 hxR, key y hy.1 hyR, hxy]

/-- At a puncture at an end the coefficients at the centre are static and turn by `-π / 2`. -/
theorem eventually_static_base {i : Fin M.cover.size} :
    ((M.cover.nbhd i ∩ Pp).Nonempty → ∀ᶠ T in atTop, ∀ x ∈ strip, T ≤ x.2 →
        M.rawLead i x (M.base, 0) = M.rawLead i (x.1, T) (M.base, 0) ∧
        M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p) i x =
          CR.diagTerm (fun _ _ => -(Real.pi / 2)) (0, 0)) ∧
      ((M.cover.nbhd i ∩ Pm).Nonempty → ∀ᶠ T in atTop, ∀ x ∈ strip, x.2 ≤ -T →
        M.rawLead i x (M.base, 0) = M.rawLead i (x.1, -T) (M.base, 0) ∧
        M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p) i x =
          CR.diagTerm (fun _ _ => -(Real.pi / 2)) (0, 0)) := by
  have him : ∀ x : ℝ × ℝ, (equivRealProdCLM.symm x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hout : ∀ x : ℝ × ℝ, x ∈ strip → equivRealProdCLM.symm x ∈ closedStrip := fun x hx => by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1
  -- at an end where the coordinates see the cut-off function the cut-off is one
  have hone : ∀ x : ℝ × ℝ, equivRealProdCLM.symm x ∈ (M.cover.chart i).target →
      M.cover.psi i ((M.cover.chart i).invFun (equivRealProdCLM.symm x)) = 1 →
      x ∈ strip ∩ chartPart (M.cover.chart i) ∧ M.cutoff i x = 1 := fun x hxt h1 => by
    have hxs : x ∈ strip ∩ chartPart (M.cover.chart i) := M.preimage_target i ▸ hxt
    exact ⟨hxs, (M.cutoff_eq_one hxs (show M.cover.psi i
      ((M.cover.chart i).invFun (equivRealProdCLM.symm x)) ≠ 0 by rw [h1]; exact one_ne_zero)).1⟩
  refine ⟨fun ⟨q, hqi, hq⟩ => ?_, fun ⟨q, hqi, hq⟩ => ?_⟩
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (M.cover.eventually_end_top hv hq hqi)
    filter_upwards [eventually_ge_atTop (max T₀ (M.height + 1))] with T hT x hx hxT
    obtain ⟨h₀, hR⟩ := max_le_iff.1 hT
    have key : ∀ y ∈ strip, T ≤ y.2 →
        y ∈ strip ∩ chartPart (M.cover.chart i) ∧ M.cutoff i y = 1 := fun y hy hyT => by
      obtain ⟨ht, h1, -⟩ := hT₀ T h₀ (equivRealProdCLM.symm y) (hout y hy) (by rw [him]; exact hyT)
      exact hone y ht h1
    obtain ⟨hk, hk1⟩ := key x hx hxT
    obtain ⟨hk', hk1'⟩ := key (x.1, T) ⟨hx.1, trivial⟩ le_rfl
    exact ⟨M.rawLead_base_static hk hk' hk1 hk1' rfl (.inl rfl) (by linarith)
      (show M.height + 1 ≤ 1 * T by linarith),
      M.operatorZero_zero_end hv hbd hx hk1 (.inl rfl) (by linarith)⟩
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (M.cover.eventually_end_bot hv hq hqi)
    filter_upwards [eventually_ge_atTop (max T₀ (M.height + 1))] with T hT x hx hxT
    obtain ⟨h₀, hR⟩ := max_le_iff.1 hT
    have key : ∀ y ∈ strip, y.2 ≤ -T →
        y ∈ strip ∩ chartPart (M.cover.chart i) ∧ M.cutoff i y = 1 := fun y hy hyT => by
      obtain ⟨ht, h1, -⟩ := hT₀ T h₀ (equivRealProdCLM.symm y) (hout y hy) (by rw [him]; exact hyT)
      exact hone y ht h1
    obtain ⟨hk, hk1⟩ := key x hx hxT
    obtain ⟨hk', hk1'⟩ := key (x.1, -T) ⟨hx.1, trivial⟩ le_rfl
    exact ⟨M.rawLead_base_static hk hk' hk1 hk1' rfl (.inr rfl) (by linarith)
      (show M.height + 1 ≤ -1 * -T by linarith),
      M.operatorZero_zero_end hv hbd hx hk1 (.inr rfl) (by linarith)⟩

/-- **The branched system at the centre.**  Its frames are those along the centre, its structures
those of the fibre, and its coefficients agree with the model's where the cut-offs live. -/
theorem exists_branchedSystem (hord : ∀ l, 2 ≤ M.data.order l) {g : ℕ} (hg : Pm.ncard = g)
    (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
        (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p))))
      (B : Index.BranchedSystem X g (M.cover.system hv (M.isFrame hbd hv))
        (M.cover.system hv hL')),
      B.proj = v ∧ B.bot = Pm ∧ B.top = Pp ∧
      (∀ i, (B.chart i).toPartialEquiv = (M.cover.chart i).toPartialEquiv) ∧
      B.branched = Finset.univ.image M.disc ∧
      (∀ l, B.order (M.disc l) = M.data.order l ∧ B.value (M.disc l) = M.data.value l) ∧
      B.change = M.cover.frameChange M.centre ∧
      B.lead = (fun i x => M.rawLead i x (M.base, 0)) ∧ B.angle = -(Real.pi / 2) ∧
      B.psi = (fun i => ⇑(M.cover.psi i)) ∧
      B.IsReading (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') ∧
      B.IsCoeffs (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 p))
        (M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p)) := by
  obtain ⟨δ, hδ⟩ := M.exists_isChangeRadius
  have hpatch : ∀ i q, M.cover.patch (M.cover.frameChange M.centre)
      (0 : Fin M.cover.size → TR.StripSections 1 p) i q = 0 := fun i q => by
    simp [SourceCover.patch]
  have hK := M.isFibreStructure_valueStructure (p := p) (η := 0) hv hbd hδ
    (fun i => (contDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun x _ => by
    simp [map_zero])
    fun i q _ => by rw [hpatch, norm_zero]; exact hδ.pos
  have hL := M.isFrame hbd hv
  have hL' := SourceCover.isFrame_valueFrame hv hL hK
  have hball : (0 : Fin 1 → ℂ) ∈ ball (0 : Fin 1 → ℂ) M.radius := mem_ball_self M.radius_pos
  have hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source, ‖M.cover.patch
      (M.cover.frameChange M.centre) (0 : Fin M.cover.size → TR.StripSections 1 p) i q‖ <
        M.radius :=
    fun i q _ => by rw [hpatch, norm_zero]; exact M.radius_pos
  have hz : (M.base, (0 : Fin M.cover.size → TR.StripSections 1 p)) ∈
      gluedDomain (M.cover.reading hv hL) M.domain fun _ => M.radius :=
    ⟨M.isOpen_domain.2, fun j => ⟨M.isOpen_domain.2, 0, M.radius_pos, fun x => by
      simp [readAt_apply, map_zero]⟩⟩
  have hdec : ∀ i, IsSmoothDecaying (CR.rep ((0 : Fin M.cover.size → TR.StripSections 1 p) i)) :=
    fun i => ⟨(contDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun x _ => by simp [map_zero],
      fun ε hε => ⟨0, fun x _ _ => by
        simp [map_zero, fderivWithin_const_apply, Pi.zero_def, hε.le]⟩⟩
  obtain ⟨B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    M.cover.exists_branchedSystem M.data hv (f := M.disc) (s := M.scale) M.disc_injective hord
      M.disc_chart M.other_chart hg hL hK hL'
      (J := fun i x => M.rawLead i x (M.base, 0))
      (A := M.operatorZero hv hbd (0 : Fin M.cover.size → TR.StripSections 1 p))
      (fun i q hq => M.rawLead_base_eq_valueStructure hv hq.1 hq.2)
      (fun i => ⟨(M.preimage_target i).symm ▸ M.contDiffOn_rawLead_base i,
        fun x hx => M.rawLead_facts (M.preimage_target i ▸ hx) hball⟩)
      (fun i => (M.operatorZero_zero hv hbd i).2.mono fun x hx =>
        (M.preimage_target i ▸ hx : x ∈ strip ∩ chartPart (M.cover.chart i)).1)
      (φ := -(Real.pi / 2)) (fun n h => by
        have hn : ((2 * n + 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
        rcases mul_eq_zero.1 hn with h' | h'
        · have := Int.cast_eq_zero.1 h'; omega
        · exact Real.pi_ne_zero h')
      fun i => M.eventually_static_base hv hbd
  refine ⟨hL', B, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12,
    fun j => (M.isModelCoeff_operator hv hbd hdec hp hp' hsmall hz j).isCoeff,
    fun j x hx hψ => ⟨?_, by rw [h9]⟩⟩
  have hxs : x ∈ strip ∩ chartPart (M.cover.chart j) := by
    rw [← M.preimage_target j]
    have ht : equivRealProdCLM.symm x ∈ (B.chart j).target := hx
    rwa [show (B.chart j).target = (M.cover.chart j).target from
      congrArg (fun e : PartialEquiv X ℂ => e.target) (h4 j)] at ht
  have hψ' : M.cover.psi j (chartPoint (M.cover.chart j) x) ≠ 0 := by
    rw [h11] at hψ
    rwa [show B.toBranchedCharts.point j x = chartPoint (M.cover.chart j) x from
      congrArg (fun e : PartialEquiv X ℂ => e.invFun (equivRealProdCLM.symm x)) (h4 j)] at hψ
  rw [h8, operatorLead, SourceCover.cutPatch,
    chartField_of_mem _ _ (M.mem_target hxs), hpatch, smul_zero]
  exact M.lead_eq_rawLead hxs (M.cutoff_eq_one hxs hψ').1 hball

end BorderedFloer.Strips.CurveModel
