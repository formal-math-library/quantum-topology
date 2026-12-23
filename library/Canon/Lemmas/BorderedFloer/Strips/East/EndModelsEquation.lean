/-
Zeros through a collision solve the equation of a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLift
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsRegular
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakEquation

/-!
# The equation of the maps through a collision

At a small family of sections at which the equations with offsets vanish almost everywhere on the
supports of the cut-off functions the map is smooth inside and solves the equation of a curve on
the deformed source: in the discs it is holomorphic in the chart at the puncture, off their inner
parts it is the map of the model.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.equation_splitCurve`: the equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips.East.LevelSplit

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- The closed inner part of a disc. -/
def rim (q : X) : Set X :=
  chartPoint (M.cover.chart (S.chart q)) '' {x | x.1 ≤ 1 ∧ ‖edgeCoord t₀ x‖ ≤ S.cut.rOut}

/-- A closed inner part is closed and in its disc. -/
theorem rim_spec [T2Space X] {q : X} (hq : q ∈ S.level) :
    IsClosed (S.rim q) ∧ S.rim q ⊆ S.disc q := by
  have hd := S.isMergeDisc hq
  set K : Set (ℝ × ℝ) := {x | x.1 ≤ 1 ∧ ‖edgeCoord t₀ x‖ ≤ S.cut.rOut}
  have hsub : K ⊆ mergeRegion t₀ S.radius := fun x hx => ⟨hx.1, hx.2.trans_lt S.cut_lt⟩
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : ℂ) S.cut.rOut).inter_right
      (isClosed_le continuous_const Complex.continuous_im)).image
        ((Complex.equivRealProdCLM.continuous).comp (continuous_eastPoint t₀)) |>.of_isClosed_subset
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const))
      fun x hx => ⟨edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hx.2, edgeCoord_im_nonneg hx.1⟩, ?_⟩
    show Complex.equivRealProdCLM (eastPoint t₀ (edgeCoord t₀ x)) = x
    rw [← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨(hK.image_of_continuousOn ((M.cover.chart (S.chart q)).continuousOn_invFun.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx => M.mem_target
      ⟨mem_strip_of_mem_mergeRegion hd.radius.2 (hsub hx), (hd.part x (hsub hx)).1⟩)).isClosed, ?_⟩
  rw [S.disc_eq_image hq]
  exact image_mono hsub

/-- Off the inner parts there is no term. -/
theorem term_eq_zero_of_notMem_rim (δ : Fin 2 → ℝ) {j : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ strip) (h : ∀ q ∈ S.level, chartPoint (M.cover.chart j) x ∉ S.rim q) :
    S.term δ j x = 0 := by
  rw [term]
  split_ifs with hj
  · refine (S.term_of_mem hj.choose_spec.1 δ x).symm.trans (S.term_of_far δ _ (not_le.1 fun hle =>
      h _ hj.choose_spec.1 ⟨x, ⟨hx.1.2, hle⟩, ?_⟩))
    rw [hj.choose_spec.2]
  · rfl

/-- Off the inner parts the map is that of the model. -/
theorem splitCurve_of_notMem_rim {p : ℝ≥0∞} [Fact (1 ≤ p)] (δ : Fin 2 → ℝ)
    (η : Fin M.cover.size → TR.StripSections 1 p) {r : X} (h : ∀ q ∈ S.level, r ∉ S.rim q) :
    S.splitCurve δ η r = M.curve η r :=
  S.splitCurve_of_far δ η fun q hq hr => le_of_lt (not_le.1 fun hle =>
    h q hq ⟨_, ⟨hr.2.1, hle⟩, M.chartPoint_coord hr.1⟩)

variable [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ : Fin 2 → ℝ} (hδ : S.IsSmallOffset δ)
  {b : P × M.data.Parameter} (hb : b ∈ M.domain)
  (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b.2 q).re ∈ Ioo (0 : ℝ) 1)
  {η : Fin M.cover.size → TR.StripSections 1 p} {d : ℝ} (hdr : d < M.radius)
  (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ d)
  (heq : ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
    M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
    TR.jetExpr (M.lead i) (S.zero δ i) x
      (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0)
  {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
  (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im) (ht : ofComplex z ∈ e.target)

/-- The equation of the map at a point of the source. -/
private def SolvesEquation (S : LevelSplit M t₀) (δ : Fin 2 → ℝ) (b : P × M.data.Parameter)
    (η : Fin M.cover.size → TR.StripSections 1 p)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) (z : ℂ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (S.splitCurve δ η ∘ param e) z ∧ ∀ w : ℂ,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.splitCurve δ η ∘ param e) z
        (pulledStructure (fun a => M.data.deform b.2 (param e a)) z w) =
      J b.1 (M.data.deform b.2 (param e z)).re (S.splitCurve δ η (param e z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.splitCurve δ η ∘ param e) z w)

omit [CompactSpace X] [Fact (1 ≤ p)] in
include he hz ht in
private theorem notMem_boundary : param e z ∉ (𝓡∂ 2).boundary X := fun h => hz.ne' (by
  have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.le, ht⟩)).2 h
  rwa [coord_param e ⟨hz.le, ht⟩] at h1)

omit [CompactSpace X] [Fact (1 ≤ p)] in
include he hz ht in
private theorem coord_mem_offEast (hEb : E ⊆ (𝓡∂ 2).boundary X) {i : Fin M.cover.size}
    (hi : param e z ∈ (M.cover.chart i).source) :
    Complex.equivRealProdCLM ((M.cover.chart i).toFun (param e z)) ∈ M.offEast i := by
  have hint := notMem_boundary he hz ht
  refine ⟨⟨?_, (M.coord_mem hi).2⟩, ?_⟩
  · rw [mem_interior_strip_iff, ContinuousLinearEquiv.symm_apply_apply]
    exact not_not.1 (((M.cover.chart i).mem_boundary_iff _ hi).not.1 hint)
  · show chartPoint (M.cover.chart i) _ ∉ E
    rw [M.chartPoint_coord hi]
    exact fun h => hint (hEb h)

include hp hp' hδ hb hre hdr hη heq he hz ht in
/-- In a disc. -/
private theorem equation_of_mem (hEb : E ⊆ (𝓡∂ 2).boundary X) {q : X} (hq : q ∈ S.level)
    (hzq : param e z ∈ S.disc q) : SolvesEquation S δ b η e z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hL := M.isFrame hbd hv
  set q₀ := param e z with hq₀
  have hint : q₀ ∉ (𝓡∂ 2).boundary X := notMem_boundary he hz ht
  have hinterior := coord_mem_offEast he hz ht hEb (M := M) hzq.1
  set i := S.chart q with hi
  set C := M.cover.chart i
  set ξ := combine (M.cover.reading hv hL) p η i
  have hm := S.isMergeDisc hq
  have hx : Complex.equivRealProdCLM (C.toFun q₀) ∈ openMergeRegion t₀ S.radius :=
    ⟨((mem_interior_strip_iff.1 hinterior.1.1).2.trans_eq' (by simp [hq₀, C, i])), hzq.2.2⟩
  have hbi : M.cover.psi i q₀ = 1 := by
    have := (hm.one _ hzq.2).1
    rwa [M.chartPoint_coord hzq.1] at this
  have hpr : ∀ r ∈ S.disc q, M.cover.patch (M.cover.frameChange M.centre) η i r =
      CR.rep ξ (Complex.equivRealProdCLM (C.toFun r)) := fun r hr =>
    (M.patch_eq_rep hv hp' hL η hr.1 (subset_tsupport _
      (show M.cover.psi i r ≠ 0 from (S.psi_ne_zero_iff hq hr _).2 rfl))).symm
  have hpart : openMergeRegion t₀ S.radius ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion hm.radius.2 (openMergeRegion_spec hx).1
  obtain ⟨hU, hCR⟩ := S.holomorphic_of_equation hp hp' hq hδ.1 hb ξ (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hpart (heq i),
      ae_restrict_mem (isOpen_openMergeRegion t₀ S.radius).measurableSet] with x h hx
    obtain ⟨hxm, -⟩ := openMergeRegion_spec hx
    refine h (M.mem_target ⟨hpart hx, (hm.part x hxm).1⟩) ?_
    rw [(hm.one x hxm).1]
    exact one_ne_zero)
  have hsm := splitCurve_mem hδ hq hzq (η := η) (by
    rw [hpr q₀ hzq]
    exact (hη i _).trans_lt hdr)
  have hUx : S.value δ q (Complex.equivRealProdCLM (C.toFun q₀)) *
      Complex.exp (scalarEquiv (CR.rep ξ (Complex.equivRealProdCLM (C.toFun q₀)))) =
        H.endChart (S.splitCurve δ η q₀) := by rw [hsm.2.1, hpr q₀ hzq]
  refine M.equation_param_of_reading (Q := J b.1) (c := H.endChart)
    (U := fun x => S.value δ q x * Complex.exp (scalarEquiv (CR.rep ξ x)))
    (H.endChart.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_endChart H).1
      (contMDiffOn_endChart H).2) he hz ht hzq.1 b.2 ?_
    (hU.contDiffAt ((isOpen_openMergeRegion t₀ S.radius).mem_nhds hx))
    (hUx ▸ H.endChart.map_source hsm.1) fun w => ?_
  · filter_upwards [(S.isOpen_disc q).mem_nhds hzq] with r hr
    rw [S.splitCurve_of_mem δ η hq hr, hpr r hr]
  · simp only [ContinuousLinearEquiv.symm_apply_apply]
    have hF : wirtingerBar (chartModel M.data M.disc M.scale i b.2) (C.toFun q₀) = 0 := by
      have := hm.undeformed _ hzq.2 _ hb.2
      rwa [ContinuousLinearEquiv.symm_apply_apply] at this
    have hs : ((chartModel M.data M.disc M.scale i b.2) (C.toFun q₀)).re ∈ Icc (0 : ℝ) 1 := by
      rw [M.model_coord b.2 hzq.1]
      exact Ioo_subset_Icc_self (hre _ hint)
    have hV : H.endChart.symm (H.endChart (S.splitCurve δ η q₀)) ∈ V :=
      M.east_spec.2.2.2.1 _ (by rw [H.endChart.left_inv hsm.1]; exact hsm.1) (by
        rw [H.endChart.left_inv hsm.1, hsm.2.1]
        exact hsm.2.2)
    rw [pulledStructure_of_wirtingerBar_eq_zero hF, hCR _ hx, hUx,
      chartCoeff_endChart_of_split (M.split _ hb.1) hs (H.endChart.map_source hsm.1) hV]
    simp [C, i, hq₀]

include hp hp' hb hre hdr hη heq he hz ht in
/-- Off the discs. -/
private theorem equation_of_notMem (hEb : E ⊆ (𝓡∂ 2).boundary X) (hfin : E.Finite)
    (hreg : M.data.IsRegular b.2)
    (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.cutoff i x = 1 ∧
      M.curve η (chartPoint (M.cover.chart i) x) = M.point i (chartPoint (M.cover.chart i) x)
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x))
    (hdisc : ∀ q ∈ S.level, param e z ∉ S.disc q) : SolvesEquation S δ b η e z := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hL := M.isFrame hbd hv
  set q₀ := param e z with hq₀
  have hint : q₀ ∉ (𝓡∂ 2).boundary X := notMem_boundary he hz ht
  have hqP : q₀ ∉ Pm ∪ Pp := fun h => hint (hv.subset_boundary h)
  obtain ⟨j, hjs, hjψ⟩ : ∃ j, q₀ ∈ (M.cover.chart j).source ∧ M.cover.psi j q₀ ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, M.cover.psi j q₀ ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := M.cover.psi.sum_eq_one (mem_univ q₀)
      rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ => h l] at h1
      exact zero_ne_one h1
    exact ⟨j, (M.cover.source_eq j).symm.subset
      ⟨M.cover.psi_subset j (subset_tsupport _ hj), hqP⟩, hj⟩
  set C := M.cover.chart j
  set ξ := combine (M.cover.reading hv hL) p η j
  set R : Set X := ⋃ q ∈ S.level, S.rim q
  have hR : IsClosed R := (hfin.subset fun q (hq : q ∈ S.level) => hq.1).isClosed_biUnion
    fun q hq => (S.rim_spec hq).1
  have hqR : q₀ ∉ R := by
    intro h
    obtain ⟨q, hq, hqr⟩ := mem_iUnion₂.1 h
    exact hdisc q hq ((S.rim_spec hq).2 hqr)
  set O : Set (ℝ × ℝ) := M.weightPart j ∩ chartPoint C ⁻¹' Rᶜ
  have hO : IsOpen O := (C.continuousOn_invFun.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
      M.mem_target (M.of_mem_offEast hx.1).1).isOpen_inter_preimage (M.isOpen_weightPart j)
        hR.isOpen_compl
  set x₀ := Complex.equivRealProdCLM (C.toFun q₀) with hx₀
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨coord_mem_offEast he hz ht hEb hjs, ?_⟩, ?_⟩
    · show M.cover.psi j (chartPoint C x₀) ≠ 0
      rwa [M.chartPoint_coord hjs]
    · show chartPoint C x₀ ∈ Rᶜ
      rwa [M.chartPoint_coord hjs]
  have hrim : ∀ r ∉ R, ∀ q ∈ S.level, r ∉ S.rim q := fun r hr q hq hrq =>
    hr (mem_iUnion₂.2 ⟨q, hq, hrq⟩)
  have hzero : ∀ x ∈ O, S.term δ j x = 0 := fun x hx =>
    S.term_eq_zero_of_notMem_rim δ (M.of_mem_offEast hx.1.1).1.1 (hrim _ hx.2)
  obtain ⟨hU, heqU⟩ := M.contDiffOn_of_section_equation hp hp' hb hreg ξ hO
    (fun x hx => hx.1.1) (fun x hx => (hcurve j x hx.1).1)
    (fun x hx => hre _ (M.chartPoint_notMem_boundary hv hx.1.1))
    (fun x _ => (hη j x).trans_lt hdr) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun x hx => (M.of_mem_offEast hx.1.1).1.1) (heq j),
        ae_restrict_mem hO.measurableSet] with x h hx
      have := h (M.mem_target (M.of_mem_offEast hx.1.1).1) hx.1.2
      simp only [TR.jetExpr, zero, hzero x hx, map_zero, add_zero] at this ⊢
      exact this)
  have hc : M.cover.readingChart j ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    (M.cover.readingChart j).mem_maximalAtlas_of_contMDiffOn
      (M.cover.contMDiffOn_readingChart j).1 (M.cover.contMDiffOn_readingChart j).2
  have hev : ∀ᶠ r in 𝓝 q₀, r ∈ C.source ∧
      Complex.equivRealProdCLM (C.toFun r) ∈ O ∧ r ∉ R :=
    ((C.open_source.eventually_mem hjs)).and ((((Complex.equivRealProdCLM.continuous.continuousAt
      (x := C.toFun q₀)).comp (C.continuousOn_toFun.continuousAt (C.open_source.mem_nhds hjs))
        ).eventually_mem (hO.mem_nhds hx₀O)).and (hR.isOpen_compl.eventually_mem hqR))
  refine M.equation_param_of_reading (Q := J b.1) hc
    (U := fun x => M.cover.readingChart j (M.point j (chartPoint C x) (CR.rep ξ x)))
    he hz ht hjs b.2 ?_ (hU.contDiffAt (hO.mem_nhds hx₀O))
    ((M.cover.readingChart j).map_source (M.point_mem (M.of_mem_offEast hx₀O.1.1).2.1
      ((hη j _).trans_lt hdr))) (heqU _ hx₀O)
  filter_upwards [hev] with r hr
  obtain ⟨hrs, hrO, hrR⟩ := hr
  have h := (hcurve j _ hrO.1).2
  refine (S.splitCurve_of_notMem_rim δ η (hrim r hrR)).trans ?_
  refine Eq.trans ?_ (((M.cover.readingChart j).left_inv (M.point_mem
    (M.of_mem_offEast hrO.1.1).2.1 ((hη j _).trans_lt hdr))).symm)
  exact ((congrArg (M.curve η) (M.chartPoint_coord hrs)).symm).trans h

omit hp hp' hδ hb hre hdr hη heq he hz ht in
include hp hp' in
/-- **The equation of a zero.**  For small offsets and readings and a regular deformation that
keeps the interior inside the strip, where all equations with the offsets vanish the map is smooth
inside and solves the equation of a curve. -/
theorem equation_splitCurve (hEb : E ⊆ (𝓡∂ 2).boundary X) (hfin : E.Finite) {r d : ℝ}
    (hr : M.IsChangeRadius r) (hd : d < r) {δ : Fin 2 → ℝ} (hδ : S.IsSmallOffset δ)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b.2 q).re ∈ Ioo (0 : ℝ) 1)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ d)
    (heq : ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.lead i) (S.zero δ i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0) :
      ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (S.splitCurve δ η ∘ param e) z ∧ ∀ w : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.splitCurve δ η ∘ param e) z
              (pulledStructure (fun a => M.data.deform b.2 (param e a)) z w) =
            J b.1 (M.data.deform b.2 (param e z)).re (S.splitCurve δ η (param e z))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (S.splitCurve δ η ∘ param e) z w) := by
  intro e he z hz ht
  have hdr := hd.trans_le hr.le_radius
  by_cases hdisc : ∃ q ∈ S.level, param e z ∈ S.disc q
  · obtain ⟨q, hq, hzq⟩ := hdisc
    exact S.equation_of_mem hv hbd hp hp' hδ hb hre hdr hη heq he hz ht hEb hq hzq
  · push Not at hdisc
    exact S.equation_of_notMem hv hbd hp hp' hb hre hdr hη heq he hz ht hEb hfin hreg
      (fun i x hx => M.readingChart_curve_eq hv hbd hp' hr hd hη i hx) hdisc

end BorderedFloer.Strips.East.LevelSplit
