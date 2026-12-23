/-
The equation of the map on the glued surface of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEquation
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueValues
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLift
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakEquation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Sections

/-!
# The equation on the glued surface of two merging sheets

At a matched zero near no merging the map of the glued surface solves the equation of a curve
along every section of its projection off finitely many values: off the rims of the two discs it
is the map of the model on the deformed source, and on the discs and on the piece it is
holomorphic in the chart at the puncture, where all the structures are standard.

## Main results

* `BorderedFloer.Strips.East.DoublePair.eventually_isSurfaceCurveOn_gluedCurve`: the equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover CauchyTransform

noncomputable section

namespace BorderedFloer.Strips.East

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The coordinate at a point of the edge is entire in the point. -/
private theorem exists_eastCoord (t : ℝ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, eastPoint t (g z) = z := by
  refine ⟨fun z => -Complex.I * (z - 1) - t, by fun_prop, fun z => ?_⟩
  simp only [eastPoint]
  linear_combination -(z - 1) * Complex.I_mul_I

/-- A map that is holomorphic in the chart at the puncture solves the equation of a split
structure. -/
private theorem isSurfaceCurveOn_endChart {V : Set H.Surface}
    {Q : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hQ : Q ∈ H.structuresSplitOver V) {h : ℂ → ℂ}
    {T : Set ℂ} (hT : IsOpen T) (hre : ∀ z ∈ T, z.re ∈ Ioo (0 : ℝ) 1)
    (hh : DifferentiableOn ℂ h T) (ht : ∀ z ∈ T, h z ∈ H.endChart.target)
    (hV : ∀ z ∈ T, H.endChart.symm (h z) ∈ V) :
    IsSurfaceCurveOn Q (H.endChart.symm ∘ h) id T := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hc : H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    H.endChart.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_endChart H).1
      (contMDiffOn_endChart H).2
  have hsm : ∀ z ∈ T, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart.symm (h z) := fun z hz =>
    (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
      (H.endChart.open_target.mem_nhds (ht z hz))
  refine ⟨hQ.1, fun s hs a w hw => (hQ.2 s hs).1 a w hw, hT, fun z hz => ?_, differentiableOn_id,
    hre, fun z hz => ?_⟩
  · exact ((hsm z hz).comp z (((hh.contDiffOn (n := ∞) hT).contDiffAt (hT.mem_nhds hz)
      |>.restrict_scalars ℝ).contMDiffAt)).contMDiffWithinAt
  · have hd := (hh.differentiableAt (hT.mem_nhds hz)).hasDerivAt
    have hF := hd.hasFDerivAt.restrictScalars ℝ
    have hkey : ∀ a : ℂ, Q z.re (H.endChart.symm (h z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm (h z) a) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm (h z)
          (chartCoeff H.endChart (fun _ => Q z.re) (0, h z) a) := fun a => by
      have h' := mfderiv_symm_apply_mfderiv hc (H.endChart.map_target (ht z hz))
        (Q z.re (H.endChart.symm (h z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm (h z) a))
      rw [H.endChart.right_inv (ht z hz)] at h'
      exact h'.symm
    rw [mfderiv_comp z ((hsm z hz).mdifferentiableAt (by simp))
      hF.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hF.fderiv]
    refine Eq.trans ?_ (hkey _).symm
    refine congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm (h z)) ?_
    rw [chartCoeff_endChart_of_split hQ (Ioo_subset_Icc_self (hre z hz)) (ht z hz) (hV z hz)]
    show Complex.I • deriv h z = Complex.I * ((1 : ℂ) • deriv h z)
    rw [one_smul, smul_eq_mul]

/-- A map that is a curve near every point of an open set is a curve on it. -/
private theorem isSurfaceCurveOn_of_local {Q : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    {V : Set H.Surface} (hQ : Q ∈ H.structuresSplitOver V) {O : Set ℂ} (hO : IsOpen O)
    (hre : ∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1) {c : ℂ → H.Surface}
    (hloc : ∀ z ∈ O, ∃ T g, IsSurfaceCurveOn Q g id T ∧ z ∈ T ∧ c =ᶠ[𝓝 z] g) :
    IsSurfaceCurveOn Q c id O := by
  refine ⟨hQ.1, fun s hs a w hw => (hQ.2 s hs).1 a w hw, hO, fun z hz => ?_, differentiableOn_id,
    hre, fun z hz => ?_⟩ <;> obtain ⟨T, g, hg, hzT, heq⟩ := hloc z hz
  · exact (((hg.smooth z hzT).contMDiffAt (hg.isOpen.mem_nhds hzT)).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  · rw [heq.mfderiv_eq, heq.self_of_nhds]
    exact hg.equation z hzT

/-- Off the branch value a preimage in the double cover moves holomorphically. -/
private theorem exists_inverse_doubleCover {p q : ℝ} {z : ℂ} (hz : 0 < z.im)
    (hd : (1 : ℂ) + (p * q : ℝ) / z ^ 2 ≠ 0) :
    ∃ T : OpenPartialHomeomorph ℂ ℂ, (T : ℂ → ℂ) = doubleCover p q ∧ z ∈ T.source ∧
      (∀ a ∈ T.source, 0 < a.im) ∧ DifferentiableOn ℂ T.symm T.target := by
  set N : Set ℂ := {a | 0 < a.im} ∩ (fun a => (1 : ℂ) + (p * q : ℝ) / a ^ 2) ⁻¹' {0}ᶜ
  have hne : ∀ a : ℂ, 0 < a.im → a ≠ 0 := fun a ha h0 => by simp [h0] at ha
  have hN : IsOpen N := ContinuousOn.isOpen_inter_preimage (continuousOn_const.add
    (continuousOn_const.div (continuousOn_id.pow 2) fun a ha => pow_ne_zero 2 (hne a ha)))
      (isOpen_lt continuous_const Complex.continuous_im) isOpen_compl_singleton
  have hzN : z ∈ N := ⟨hz, hd⟩
  have hdiff : DifferentiableOn ℂ (doubleCover p q) N := fun a ha =>
    (hasDerivAt_doubleCover (hne a ha.1)).differentiableAt.differentiableWithinAt
  have han := (hdiff.analyticAt (hN.mem_nhds hzN)).hasStrictDerivAt
  rw [(hasDerivAt_doubleCover (hne z hz)).deriv] at han
  set T₀ := (han.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (doubleCover p q)
  have hT₀ : (T₀ : ℂ → ℂ) = doubleCover p q :=
    (han.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph_coe
  refine ⟨T₀.restrOpen N hN, hT₀, ⟨(han.hasStrictFDerivAt_equiv
    hd).mem_toOpenPartialHomeomorph_source, hzN⟩, fun a ha => ha.2.1, fun w hw => ?_⟩
  have ha := (T₀.restrOpen N hN).map_target hw
  refine ((T₀.restrOpen N hN).hasDerivAt_symm hw ha.2.2 ?_).differentiableAt.differentiableWithinAt
  show HasDerivAt T₀ _ _
  rw [hT₀]
  exact hasDerivAt_doubleCover (hne _ ha.2.1)

/-- **Sections of a deformed projection.**  Off finitely many values a map that solves the
equation of a curve on the deformed source solves it along every continuous section. -/
private theorem exists_isSurfaceCurveOn_section {X : Type} [TopologicalSpace X]
    {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
    [BorderedRiemannSurface X] [CompactSpace X]
    {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ] {Pm Pp : Set X} (hv : IsStripMap v Pm Pp)
    {F : DeformationData v ι κ} {c : F.Parameter} (hc : F.IsRegular c)
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ F c))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ F c) Pm Pp)
    {V : Set H.Surface} {Q : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hQ : Q ∈ H.structuresSplitOver V) {W : Set X} (hW : IsOpen W) {f : X → H.Surface}
    (hf : ∀ q ∈ W, SolvesAt H F Q c f q) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ z₀ : ℂ, z₀.re ∈ Ioo (0 : ℝ) 1 → z₀ ∉ B → ∀ a : ℂ → X,
      ContinuousAt a z₀ → a z₀ ∈ W →
      (∀ᶠ z in 𝓝 z₀, a z ∉ Pm ∪ Pp ∧ @DeformationData.deform X _ cs v ι κ _ F c (a z) = z) →
      ∃ T g, IsSurfaceCurveOn Q g id T ∧ z₀ ∈ T ∧ f ∘ a =ᶠ[𝓝 z₀] g := by
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hC
  obtain ⟨B, hB, hsys⟩ := @IsStripMap.exists_sheets X _ C inferInstance hsurf _ Pm Pp hvC
  refine ⟨B, hB, fun z₀ hz₀ hzB a ha haW hsec => ?_⟩
  obtain ⟨r, hr, ch, φ, hs⟩ := hsys z₀ hz₀ hzB
  obtain ⟨Ws, hWo, hWd, hWm⟩ := @IsSheetSystem.separated X _ C _ _ _ _ _ _ _ hs
  obtain ⟨j, hj⟩ := @IsSheetSystem.fibre X _ C _ _ _ _ _ _ _ hs z₀ (mem_ball_self hr) (a z₀)
    hsec.self_of_nhds.1 hsec.self_of_nhds.2
  set e := ch j
  have he : e ∈ C.atlas := @IsSheetSystem.chart X _ C _ _ _ _ _ _ _ hs j
  have hφd := @IsSheetSystem.differentiableOn X _ C _ _ _ _ _ _ _ hs j
  have hφm := @IsSheetSystem.mem_insideTarget X _ C _ _ _ _ _ _ _ hs j
  have hφs := @IsSheetSystem.section_eq X _ C _ _ _ _ _ _ _ hs j
  set S : Set ℂ := {z | 0 < z.im ∧ ofComplex z ∈ e.target} ∩ param e ⁻¹' W
  have hS : IsOpen S := ((continuousOn_param e).mono fun z hz => hz.2).isOpen_inter_preimage
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)) hW
  have hcurve : IsSurfaceCurveOn Q (f ∘ param e)
      (fun z => @DeformationData.deform X _ cs v ι κ _ F c (param e z)) S :=
    ⟨hQ.1, fun t ht b w hw => (hQ.2 t ht).1 b w hw, hS,
      fun z hz => ((hf _ hz.2).contMDiffAt_adapted hC he hz.1.1 hz.1.2).contMDiffWithinAt,
      (@IsAdapted.holomorphic X _ C cs _ hC e he).mono inter_subset_left,
      fun z hz => @IsStripMap.re_mem_Ioo X _ C _ _ _ hvC hsurf _ fun h => hz.1.1.ne' (by
        have h1 := (@coord_im_eq_zero_iff X _ C _ _ he _
          (param_mem_source e ⟨hz.1.1.le, hz.1.2⟩)).2 h
        rwa [coord_param e ⟨hz.1.1.le, hz.1.2⟩] at h1),
      fun z hz => (hf _ hz.2).equation_adapted hv hc hC he hz.1.1 hz.1.2⟩
  set T : Set ℂ := ball z₀ r ∩ φ j ⁻¹' S
  have hT : IsOpen T := hφd.continuousOn.isOpen_inter_preimage isOpen_ball hS
  have hz₀T : z₀ ∈ T := ⟨mem_ball_self hr, hφm z₀ (mem_ball_self hr), by
    show param e (φ j z₀) ∈ W
    exact (show a z₀ = param e (φ j z₀) from hj) ▸ haW⟩
  have hcomp := hcurve.comp_holomorphic hT (hφd.mono inter_subset_left) fun z hz => hz.2
  refine ⟨T, (f ∘ param e) ∘ φ j, ⟨hcomp.path, hcomp.positive, hT, hcomp.smooth,
    differentiableOn_id, fun z hz => ?_, fun z hz => ?_⟩, hz₀T, ?_⟩
  · exact @IsSheetSystem.ball_subset X _ C _ _ _ _ _ _ _ hs z hz.1
  · have heq := hcomp.equation z hz
    rwa [show ((fun z => @DeformationData.deform X _ cs v ι κ _ F c (param e z)) ∘ φ j) z = z from
      hφs z hz.1] at heq
  · filter_upwards [hsec, ball_mem_nhds z₀ hr,
      ha.eventually_mem ((hWo j).mem_nhds (hj ▸ hWm j z₀ (mem_ball_self hr)))] with z hz hzb hzW
    obtain ⟨j', hj'⟩ := @IsSheetSystem.fibre X _ C _ _ _ _ _ _ _ hs z hzb _ hz.1 hz.2
    obtain rfl : j' = j := by
      by_contra hne
      exact disjoint_left.1 (hWd hne) (hWm j' z hzb) (hj' ▸ hzW)
    exact congrArg f hj'

namespace DoublePair

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)

/-- The closed parts of radius `ρ` of the two sheets. -/
private def sheetParts (ρ : ℝ) : Set X :=
  ⋃ k, D.sheet k '' (closedBall 0 ρ ∩ {w | 0 ≤ w.im})

variable [BorderedRiemannSurface X]

/-- They are closed. -/
private theorem isClosed_sheetParts {ρ : ℝ} (hρ : ρ < D.radius) : IsClosed (D.sheetParts ρ) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  exact isClosed_iUnion_of_finite fun k => (((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
      ((D.continuousOn_sheet k).mono fun w hw =>
        ⟨closedBall_subset_ball hρ hw.1, hw.2⟩)).isClosed

omit [BorderedRiemannSurface X] in
/-- A point of a disc off them has a larger coordinate. -/
private theorem lt_norm_coordOf {ρ : ℝ} {k : Bool} {q : X} (hq : q ∈ D.disc k)
    (hout : q ∉ D.sheetParts ρ) : ρ < ‖D.coordOf k q‖ := not_le.1 fun hle => by
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k hq
  exact hout (mem_iUnion.2 ⟨k, _, ⟨mem_closedBall_zero_iff.2 hle, hw.2⟩, he⟩)

omit [BorderedRiemannSurface X] in
/-- A point of a sheet is one only once. -/
private theorem sheet_inj {k k' : Bool} {w w' : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
    (hw' : w' ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) (h : D.sheet k w = D.sheet k' w') :
    k = k' ∧ w = w' := by
  obtain ⟨h1, h2, -⟩ := D.sheet_spec k hw
  obtain ⟨h1', h2', -⟩ := D.sheet_spec k' hw'
  obtain rfl := D.eq_of_mem_disc h1 (h ▸ h1')
  exact ⟨rfl, by rw [← h2, h, h2']⟩

omit [BorderedRiemannSurface X] in
/-- A point of a sheet at a distance of the centre is off the smaller parts. -/
private theorem sheet_notMem_sheetParts {ρ : ℝ} (hρ : ρ < D.radius) {k : Bool} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) (hn : ρ < ‖w‖) :
    D.sheet k w ∉ D.sheetParts ρ := fun h => by
  obtain ⟨k', w', hw', he⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := D.sheet_inj ⟨closedBall_subset_ball hρ hw'.1, hw'.2⟩ hw he
  exact hn.not_ge (mem_closedBall_zero_iff.1 hw'.1)

variable [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

include hv hbd in
/-- **Off the rims a matched zero solves the equation of a curve on the deformed source.** -/
private theorem solvesAt_outerCurve (hp : 2 < p) (hp' : p ≠ ⊤) (hEb : E ⊆ (𝓡∂ 2).boundary X)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ) {s : ℝ × ℝ}
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : D.IsMatchedZero hv hbd s z)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    {q : X} (hq : q ∉ D.sheetParts D.cut.rOut) :
    SolvesAt H M.data (J z.1.1) z.1.2 (D.outerCurve s z.2) q := by
  intro e he a ha ht hpe
  subst hpe
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set q₀ := param e a
  have hint : q₀ ∉ (𝓡∂ 2).boundary X := fun h => ha.ne' (by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 h
    rwa [coord_param e ⟨ha.le, ht⟩] at h1)
  obtain ⟨j, hjs, hjψ⟩ := M.exists_psi_ne_zero fun h => hint (hv.subset_boundary h)
  set C := M.cover.chart j
  have hR := D.isClosed_sheetParts D.cut_lt
  set O : Set (ℝ × ℝ) := M.weightPart j ∩ chartPoint C ⁻¹' (D.sheetParts D.cut.rOut)ᶜ
  have hO : IsOpen O := (C.continuousOn_invFun.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
      M.mem_target (M.of_mem_offEast hx.1).1).isOpen_inter_preimage (M.isOpen_weightPart j)
        hR.isOpen_compl
  have hx₀ : Complex.equivRealProdCLM (C.toFun q₀) ∈ O := by
    have hcp := M.chartPoint_coord hjs
    refine ⟨⟨⟨⟨?_, (M.coord_mem hjs).2⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_interior_strip_iff, ContinuousLinearEquiv.symm_apply_apply]
      exact not_not.1 ((C.mem_boundary_iff _ hjs).not.1 hint)
    · show chartPoint C _ ∉ E
      rw [hcp]
      exact fun h => hint (hEb h)
    · show M.cover.psi j (chartPoint C _) ≠ 0
      rwa [hcp]
    · show chartPoint C _ ∈ (D.sheetParts D.cut.rOut)ᶜ
      rwa [hcp]
  have hterm : ∀ x ∈ O, D.chartTerm s z.2 j x = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hw | hw
      · simp [sheetTerm, D.cutDerivative_bump_eq_zero hw]
      · refine absurd ?_ (show chartPoint C x ∉ D.sheetParts D.cut.rOut from hx.2)
        refine mem_iUnion.2 ⟨l, edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hw,
          edgeCoord_im_nonneg (M.of_mem_offEast hx.1.1).1.1.1.2⟩, ?_⟩
        rw [sheet, planePoint_edgeCoord, hl]
    · rfl
  obtain ⟨hU, heU⟩ := M.contDiffOn_of_equation hv hbd hp hp' hδ hc hz.regular.1 hz.regular.2
    hz.re_mem hη j hO inter_subset_left (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun x hx => (M.of_mem_offEast hx.1.1).1.1) (hz.solves j),
        ae_restrict_mem hO.measurableSet] with x h hx
      have h' := h (M.mem_target (M.of_mem_offEast hx.1.1).1) hx.1.2
      rwa [hterm x hx, map_zero, add_zero] at h')
  have hmem : ∀ x ∈ O, M.curve z.2 (chartPoint C x) ∈ (M.cover.readingChart j).source :=
    fun x hx => by
      rw [(M.readingChart_curve_eq hv hbd hp' hδ hc hη j hx.1).2]
      exact M.point_mem (M.of_mem_offEast hx.1.1).2.1
        (((hη j x).trans_lt hc).trans_le hδ.le_radius)
  refine M.equation_param_of_reading (Q := J z.1.1) (c := M.cover.readingChart j)
    (U := fun x => M.cover.readingChart j (M.curve z.2 (chartPoint C x)))
    ((M.cover.readingChart j).mem_maximalAtlas_of_contMDiffOn
      (M.cover.contMDiffOn_readingChart j).1 (M.cover.contMDiffOn_readingChart j).2)
    he ha ht hjs z.1.2 ?_ (hU.contDiffAt (hO.mem_nhds hx₀))
    ((M.cover.readingChart j).map_source (hmem _ hx₀)) (heU _ hx₀)
  filter_upwards [C.open_source.mem_nhds hjs, hR.isOpen_compl.mem_nhds hq,
    ((Complex.equivRealProdCLM.continuous.continuousAt (x := C.toFun q₀)).comp
      (C.continuousOn_toFun.continuousAt (C.open_source.mem_nhds hjs))).eventually_mem
        (hO.mem_nhds hx₀)] with r hrs hrR hrO
  have hm := hmem _ hrO
  simp only [Function.comp_apply, C, M.chartPoint_coord hrs] at hm ⊢
  rw [(M.cover.readingChart j).left_inv hm]
  exact D.outerCurve_of_far s z.2 fun l hl => (D.lt_norm_coordOf hl hrR).le

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A small value in the chart at the puncture is the value of a point over `V`. -/
private theorem target_of_lt {y : ℂ} (hy : ‖y‖ < M.size * Real.exp M.radius) :
    y ∈ H.endChart.target ∧ H.endChart.symm y ∈ V := by
  have ht : y ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    exact hy.trans M.east_spec.2.2.1
  exact ⟨ht, M.east_spec.2.2.2.1 _ (H.endChart.map_target ht)
    (by rwa [H.endChart.right_inv ht])⟩

section Local

variable {b : P × M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
  {η : Fin M.cover.size → TR.StripSections 1 p} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'} {j : ℂ → X'}
  (h : D.IsGlued b.2 β s f i j) {O : Set ℂ} (hO : IsOpen O)
  (hre : ∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1) {sec : ℂ → X'} (hsc : ContinuousOn sec O)
  (hsec : ∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) {z₀ : ℂ} (hz₀ : z₀ ∈ O)
include h hO hsc hsec hz₀

omit [BorderedRiemannSurface X] [CompactSpace X] in
include hre in
/-- Inside the piece the glued map is holomorphic in the chart at the puncture. -/
private theorem exists_curve_piece (hQ : J b.1 ∈ H.structuresSplitOver V)
    (hη : ∀ l, DifferentiableOn ℂ (D.reading η l) (ball 0 D.cut.rIn))
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η)
    (hsmall : ∀ y ∈ D.piece s, ‖D.innerValue s η y‖ < M.size * Real.exp M.radius) {ζ : ℂ}
    (hζ : ζ ∈ D.piece s) (hjζ : j ζ = sec z₀)
    (hζr : ‖doubleCover s.1 s.2 ζ‖ < 2 * D.gluingRadius)
    (hcrit : ζ ^ 2 ≠ -((s.1 * s.2 : ℝ) : ℂ)) :
    ∃ T gg, IsSurfaceCurveOn (J b.1) gg id T ∧ z₀ ∈ T ∧
      D.gluedCurve s η i j ∘ sec =ᶠ[𝓝 z₀] gg := by
  obtain ⟨g, hgd, hg⟩ := exists_eastCoord (t₀ + β)
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  have hval : eastPoint (t₀ + β) (doubleCover s.1 s.2 ζ) = z₀ :=
    (h.gluedProj_right hζ).symm.trans (by rw [hjζ]; exact (hsec z₀ hz₀).2)
  have hζi : 0 < ζ.im := (show 0 ≤ ζ.im from hζ.1).lt_of_ne' fun h0 => by
    have hζre : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have hlt1 := (hre z₀ hz₀).2
    rw [← hval, hζre] at hlt1
    simp [doubleCover] at hlt1
  have hd : (1 : ℂ) + (s.1 * s.2 : ℝ) / ζ ^ 2 ≠ 0 := fun h0 => by
    have h1 : ((1 : ℂ) + (s.1 * s.2 : ℝ) / ζ ^ 2) * ζ ^ 2 = 0 := by rw [h0, zero_mul]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hζ.2.1)] at h1
    exact hcrit (eq_neg_of_add_eq_zero_left h1)
  obtain ⟨T, hT, hζT, hTi, hTd⟩ := exists_inverse_doubleCover hζi hd
  have hgz : g z₀ = doubleCover s.1 s.2 ζ := eastPoint_injective _ ((hg z₀).trans hval.symm)
  set T₁ : Set ℂ := O ∩ g ⁻¹' (T.target ∩ ball 0 (2 * D.gluingRadius))
  have hT₁ : IsOpen T₁ :=
    hO.inter ((T.open_target.inter isOpen_ball).preimage hgd.continuous)
  have hz₁ : z₀ ∈ T₁ := by
    refine ⟨hz₀, ?_, ?_⟩
    · rw [hgz, ← hT]
      exact T.map_source hζT
    · rw [hgz]
      exact mem_ball_zero_iff.2 hζr
  set φ : ℂ → ℂ := fun z => T.symm (g z)
  have hφ : ∀ z ∈ T₁, 0 < (φ z).im ∧ φ z ∈ D.piece s ∧
      ‖doubleCover s.1 s.2 (φ z)‖ < D.cut.rIn := fun z hz => by
    have h1 := hTi _ (T.map_target hz.2.1)
    have h2 : doubleCover s.1 s.2 (φ z) = g z := by rw [← hT]; exact T.right_inv hz.2.1
    have h3 := mem_ball_zero_iff.1 hz.2.2
    exact ⟨h1, ⟨h1.le, fun h0 => h1.ne' ((congrArg Complex.im h0).trans Complex.zero_im),
      by rw [h2]; exact h3.le⟩,
      by rw [h2]; linarith⟩
  refine ⟨T₁, H.endChart.symm ∘ fun z => D.innerValue s η (φ z),
    isSurfaceCurveOn_endChart hQ hT₁ (fun z hz => hre z hz.1) ?_
      (fun z hz => (target_of_lt (hsmall _ (hφ z hz).2.1)).1)
      (fun z hz => (target_of_lt (hsmall _ (hφ z hz).2.1)).2), hz₁, ?_⟩
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := hφ z hz
    refine (DifferentiableAt.comp z (D.differentiableAt_innerValue hη h1.le h2.2.1
      (fun h0 => h1.ne' (by simp [h0])) (.inr fun h0 => h1.ne' (by simp [h0])) h3) ?_
      ).differentiableWithinAt
    exact (hTd.differentiableAt (T.open_target.mem_nhds hz.2.1)).comp z (hgd z)
  · have hN : j '' {y ∈ D.piece s | y ∈ T.source ∧ ‖doubleCover s.1 s.2 y‖ < 2 * D.gluingRadius}
        ∈ 𝓝 (sec z₀) :=
      (h.isOpen_right _ T.open_source).mem_nhds ⟨ζ, ⟨hζ, hζT, hζr⟩, hjζ⟩
    filter_upwards [(hsc.continuousAt (hO.mem_nhds hz₀)).eventually_mem hN, hT₁.mem_nhds hz₁]
      with z ⟨y, ⟨hy, hyT, _⟩, hjy⟩ hzT
    have hy' : φ z = y := by
      have he : eastPoint (t₀ + β) (doubleCover s.1 s.2 y) = z :=
        (h.gluedProj_right hy).symm.trans (by rw [hjy]; exact (hsec z hzT.1).2)
      show T.symm (g z) = y
      rw [← eastPoint_injective _ (he.trans (hg z).symm), ← hT, T.left_inv hyT]
    simp only [Function.comp_apply]
    rw [← hjy, h.gluedCurve_right hmatch hy, hy']
    rfl

omit [CompactSpace X] in
/-- Off the inner parts of the discs a section lifts to the old source. -/
private theorem exists_lift (η : Fin M.cover.size → TR.StripSections 1 p) {q : X}
    (hq : q ∉ D.sheetParts D.gluingRadius) (hiq : i q = sec z₀) :
    ∃ pick : ℂ → X, pick z₀ = q ∧ ContinuousAt pick z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (pick z ∉ Pm ∪ Pp ∧ M.data.deform b.2 (pick z) = z) ∧
        D.gluedCurve s η i j (sec z) = D.outerCurve s η (pick z) := by
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  have hsec₀ : ContinuousAt sec z₀ := hsc.continuousAt (hO.mem_nhds hz₀)
  set Ω : Set X := (D.sheetParts D.gluingRadius)ᶜ
  have hΩo : IsOpen Ω := (D.isClosed_sheetParts (by linarith)).isOpen_compl
  have hΩ : Ω ⊆ D.outer := fun y hy k ⟨w, hw, he⟩ =>
    hy (mem_iUnion.2 ⟨k, w, ⟨ball_subset_closedBall hw.1, hw.2⟩, he⟩)
  have : Nonempty X := ⟨q⟩
  set pick : ℂ → X := fun z => Function.invFunOn i D.outer (sec z)
  have hpick : ∀ N ⊆ Ω, IsOpen N → q ∈ N →
      ∀ᶠ z in 𝓝 z₀, pick z ∈ N ∧ i (pick z) = sec z := fun N hNΩ hN hqN => by
    have hNi := (h.isOpen_left N hN fun k => disjoint_left.2 fun y hy hy' =>
      hNΩ hy (mem_iUnion.2 ⟨k, hy'⟩)).mem_nhds ⟨q, hqN, hiq⟩
    filter_upwards [hsec₀.eventually_mem hNi] with z ⟨y, hy, hiy⟩
    have : pick z = y := by
      show Function.invFunOn i D.outer (sec z) = y
      rw [← hiy, h.injOn_left.leftInvOn_invFunOn (hΩ (hNΩ hy))]
    exact ⟨this ▸ hy, this ▸ hiy⟩
  have hq₀ : pick z₀ = q := by
    show Function.invFunOn i D.outer (sec z₀) = q
    rw [← hiq, h.injOn_left.leftInvOn_invFunOn (hΩ hq)]
  refine ⟨pick, hq₀, ?_, ?_⟩
  · rw [ContinuousAt, hq₀]
    intro N hN
    obtain ⟨N', hN'N, hN', hqN'⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hΩo.mem_nhds hq))
    exact (hpick N' (fun y hy => (hN'N hy).2) hN' hqN').mono fun z hz => (hN'N hz.1).1
  · filter_upwards [hpick Ω subset_rfl hΩo hq, hO.mem_nhds hz₀] with z ⟨hzm, hiz⟩ hzO
    obtain ⟨hsP, hsv⟩ := hsec z hzO
    have hP : pick z ∉ Pm ∪ Pp := fun h' =>
      hsP (by rw [← image_union, ← hiz]; exact mem_image_of_mem i h')
    refine ⟨⟨hP, ?_⟩, by rw [← hiz, h.gluedCurve_left η (hΩ hzm)]⟩
    rw [← hiz, h.gluedProj_left (hΩ hzm) hP] at hsv
    exact hsv

omit [CompactSpace X] in
include hre in
/-- In a disc off its inner part the glued map is holomorphic in the chart at the puncture. -/
private theorem exists_curve_disc (hb : b ∈ M.domain) (hequ : D.HasDiscEquations s η b)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmall : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue s η k w‖ < M.size * Real.exp M.radius) {q : X}
    (hq : q ∉ D.sheetParts D.gluingRadius) (hiq : i q = sec z₀) {k : Bool} (hk : q ∈ D.disc k) :
    ∃ T gg, IsSurfaceCurveOn (J b.1) gg id T ∧ z₀ ∈ T ∧
      D.gluedCurve s η i j ∘ sec =ᶠ[𝓝 z₀] gg := by
  obtain ⟨g, hgd, hg⟩ := exists_eastCoord (t₀ + β)
  obtain ⟨pick, hq₀, hcont, hlift⟩ := D.exists_lift h hO hsc hsec hz₀ η hq hiq
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  obtain ⟨hs1, hs2, hs1r, hs2r⟩ := h.small
  obtain ⟨hw, hwe⟩ := D.exists_sheet_eq k hk
  have hwr := D.lt_norm_coordOf hk hq
  have hcoord : ∀ y ∈ D.disc k, ∀ z, M.data.deform b.2 y = z → D.coordOf k y = g z := by
    intro y hy z hyz
    obtain ⟨hyw, hye⟩ := D.exists_sheet_eq k hy
    refine eastPoint_injective (t₀ + β) (((h.shift k _ hyw).symm.trans ?_).trans (hg z).symm)
    rw [hye, hyz]
  have hg₀ : D.coordOf k q = g z₀ := hcoord q hk z₀ (hq₀ ▸ hlift.self_of_nhds.1.2)
  set W : Set ℂ := (ball 0 D.radius ∩ {w | 0 < w.im}) ∩ {w | D.gluingRadius < ‖w‖}
  have hW : IsOpen W := (isOpen_ball.inter (isOpen_lt continuous_const
    Complex.continuous_im)).inter (isOpen_lt continuous_const continuous_norm)
  set T₁ : Set ℂ := O ∩ g ⁻¹' W
  have hz₁ : z₀ ∈ T₁ := ⟨hz₀, by
    show g z₀ ∈ W
    refine ⟨⟨hg₀ ▸ hw.1, ?_⟩, hg₀ ▸ hwr⟩
    have := (hre z₀ hz₀).2
    rw [← hg z₀, eastPoint_re] at this
    show 0 < (g z₀).im
    linarith⟩
  have hT₁ : IsOpen T₁ := hO.inter (hW.preimage hgd.continuous)
  have hmem : ∀ z ∈ T₁, g z ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} := fun z hz =>
    ⟨hz.2.1.1, le_of_lt (show 0 < (g z).im from hz.2.1.2)⟩
  have hb' := fun z (hz : z ∈ T₁) => target_of_lt (hsmall k _ (hmem z hz) (le_of_lt hz.2.2))
  refine ⟨T₁, H.endChart.symm ∘ fun z => D.discValue s η k (g z),
    isSurfaceCurveOn_endChart (M.split _ hb.1) hT₁ (fun z hz => hre z hz.1) ?_
      (fun z hz => (hb' z hz).1) (fun z hz => (hb' z hz).2), hz₁, ?_⟩
  · intro z hz
    have hn : D.gluingRadius < ‖g z‖ := hz.2.2
    have hcorr := D.differentiableAt_corrected hb hequ hp hp' k hz.2.1.1 hz.2.1.2
      (by rw [abs_of_pos hs1]; linarith) (by rw [abs_of_pos hs2]; linarith)
    have hpow := differentiableAt_upperPower
      (if k then D.left + D.right - D.lower else D.lower)
      (le_of_lt (show 0 < (g z).im from hz.2.1.2)) (norm_pos_iff.1 (hr.trans hn))
    have hH := (((differentiableAt_const
      (((if k then D.angle else D.angle + (D.left - D.lower) * Real.pi : ℝ) : ℂ) *
        Complex.I)).add hcorr).cexp.mul hpow)
    refine (DifferentiableAt.comp z (g := fun w => D.discValue s η k w) ?_
      (hgd z)).differentiableWithinAt
    refine hH.congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hz.2] with w hw
    have hval := (D.spec k).value _ (planePoint_mem (t₀ := t₀)
      (⟨hw.1.1, le_of_lt (show 0 < w.im from hw.1.2)⟩ :
        w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}))
    rw [planePoint, edgeCoord_eastPoint, ← planePoint] at hval
    simp only [discValue, sheet, hval, Pi.add_apply, Pi.mul_apply, Complex.exp_add]
    ring
  · filter_upwards [hlift, hcont.eventually_mem ((D.isOpen_disc k).mem_nhds (hq₀.symm ▸ hk)),
      hT₁.mem_nhds hz₁] with z hzl hzd hzT
    obtain ⟨hyw, hye⟩ := D.exists_sheet_eq k hzd
    simp only [Function.comp_apply]
    rw [hzl.2, ← hye, hcoord _ hzd z hzl.1.2]
    exact D.outerCurve_eq_symm s η k (hmem z hzT)

end Local

include hv hbd in
/-- **The equation on the glued surface.**  Near a family of a curve that avoids the region of the
basepoint and no merging the map of a matched zero on the glued surface solves the equation of a
curve along the sections of the projection off finitely many values. -/
theorem eventually_isSurfaceCurveOn_gluedCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (hEb : E ⊆ (𝓡∂ 2).boundary X) (havoid : ∀ q, u q ∉ H.baseRegion) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsMatchedZero hv hbd a.1 a.2 →
      ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
        (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
        ∃ B : Set ℂ, B.Finite ∧
          ∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ sec : ℂ → X',
            ContinuousOn sec O →
            (∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) →
            IsSurfaceCurveOn (J a.2.1.1) (D.gluedCurve a.1 a.2.2 i j ∘ sec) id O := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hproj : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => (a.1, a.2.2))
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 ((0 : ℝ × ℝ), η₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hpar : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1.2)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 0) :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto _
  filter_upwards [D.eventually_innerValue hv hbd hp hp' havoid hδ hc hη₀ hu,
    hproj.eventually ((D.eventually_discValue hv hbd hp hp' havoid hδ hc hη₀ hu
      D.gluingRadius_spec.1).and ((continuous_snd.tendsto _).eventually
        (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
          fun i x => (hη₀ i x).trans (le_max_left c 0)))),
    hpar.eventually (M.data.eventually_exists_adapted hv)]
    with a hpiece ⟨⟨_, hdisc⟩, hrep⟩ hadapt hz β X' tX' cX' f i j h
  set s := a.1
  set η := a.2.2
  have hQ := M.split _ hz.regular.1.1
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  obtain ⟨hs1, hs2, hs1r, hs2r⟩ := h.small
  obtain ⟨B₁, hB₁, hfar⟩ := exists_isSurfaceCurveOn_section (C := hadapt.choose) hv
    hz.regular.2 hadapt.choose_spec.1 hadapt.choose_spec.2 hQ
    (D.isClosed_sheetParts D.cut_lt).isOpen_compl
    fun q hq => D.solvesAt_outerCurve hv hbd hp hp' hEb hδ hc'δ hz hrep hq
  set crit : Set ℂ := {ζ | ζ ^ 2 = -((s.1 * s.2 : ℝ) : ℂ)}
  have hcrit : crit.Finite := by
    refine (toFinite {Complex.I * (√(s.1 * s.2) : ℝ), -(Complex.I * (√(s.1 * s.2) : ℝ))}).subset
      fun ζ hζ => sq_eq_sq_iff_eq_or_eq_neg.1 (hζ.trans ?_)
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hs1 hs2).le]
    ring
  refine ⟨B₁ ∪ (fun ζ => eastPoint (t₀ + β) (doubleCover s.1 s.2 ζ)) '' crit,
    hB₁.union (hcrit.image _), fun O hO hOs sec hsc hsec => ?_⟩
  have hre := fun z (hz : z ∈ O) => (hOs z hz).1
  refine isSurfaceCurveOn_of_local hQ hO hre fun z₀ hz₀ => ?_
  have hA : ∀ ζ ∈ D.piece s, j ζ = sec z₀ → ‖doubleCover s.1 s.2 ζ‖ < 2 * D.gluingRadius →
      ∃ T gg, IsSurfaceCurveOn (J a.2.1.1) gg id T ∧ z₀ ∈ T ∧
        D.gluedCurve s η i j ∘ sec =ᶠ[𝓝 z₀] gg := fun ζ hζ hjζ hζr =>
    D.exists_curve_piece h hO hre hsc hsec hz₀ hQ (hz.differentiableOn_reading hp hp')
      hz.matched (fun y hy => (hpiece hz y hy).1) hζ hjζ hζr fun hc₂ =>
        (hOs z₀ hz₀).2 (.inr ⟨ζ, hc₂, (h.gluedProj_right hζ).symm.trans
          (by rw [hjζ]; exact (hsec z₀ hz₀).2)⟩)
  have hB : ∀ q, q ∉ D.sheetParts D.gluingRadius → i q = sec z₀ →
      ∃ T gg, IsSurfaceCurveOn (J a.2.1.1) gg id T ∧ z₀ ∈ T ∧
        D.gluedCurve s η i j ∘ sec =ᶠ[𝓝 z₀] gg := by
    intro q hq hiq
    by_cases hd : ∃ k, q ∈ D.disc k
    · obtain ⟨k, hk⟩ := hd
      exact D.exists_curve_disc h hO hre hsc hsec hz₀ hz.regular.1
        (hz.solves.hasDiscEquations hp') hp hp' (fun k w hw hwr => (hdisc k w hw hwr).1) hq hiq hk
    push Not at hd
    obtain ⟨pick, hq₀, hcont, hlift⟩ := D.exists_lift h hO hsc hsec hz₀ η hq hiq
    have hqR : q ∉ D.sheetParts D.cut.rOut := fun hm => by
      obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 hm
      exact hd k (D.sheet_spec k ⟨closedBall_subset_ball D.cut_lt hw.1, hw.2⟩).1
    obtain ⟨T, gg, hgg, hzT, heq⟩ := hfar z₀ (hre z₀ hz₀) (fun h' => (hOs z₀ hz₀).2 (.inl h'))
      pick hcont (hq₀.symm ▸ hqR) (hlift.mono fun z hz => hz.1)
    exact ⟨T, gg, hgg, hzT, EventuallyEq.trans (hlift.mono fun z hz => hz.2) heq⟩
  rcases h.covers (sec z₀) with ⟨q, hq, hiq⟩ | ⟨ζ, hζ, hjζ⟩
  · by_cases hqP : q ∈ D.sheetParts D.gluingRadius
    · obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 hqP
      have hwr : D.gluingRadius ≤ ‖w‖ := not_lt.1 fun hlt' =>
        hq k ⟨w, ⟨mem_ball_zero_iff.2 hlt', hw.2⟩, rfl⟩
      have hwle := mem_closedBall_zero_iff.1 hw.1
      obtain ⟨h1, h2, h3, h4⟩ := sheetRoot_spec hs1 hs2 (w := w) (by linarith) (by linarith) hw.2 k
      have hmem : sheetRoot s.1 s.2 k w ∈ D.piece s := ⟨h1, h2, by rw [h3]; linarith⟩
      refine hA _ hmem ?_ (by rw [h3]; linarith)
      rw [← hiq]
      exact ((h.eq_iff _ hq _ hmem).2 ⟨by rw [h3]; exact hwr, by rw [h3, h4]⟩).symm
    · exact hB q hqP hiq
  · rcases lt_or_ge ‖doubleCover s.1 s.2 ζ‖ (2 * D.gluingRadius) with hζr | hζr
    · exact hA ζ hζ hjζ hζr
    · have hwD := h.doubleCover_mem hζ
      have hnot : D.sheet (sheetIndex s.1 s.2 ζ) (doubleCover s.1 s.2 ζ) ∉
          D.sheetParts D.gluingRadius :=
        D.sheet_notMem_sheetParts (by linarith) hwD (by linarith)
      refine hB _ hnot ?_
      rw [← hjζ]
      refine (h.eq_iff _ (fun k' ⟨w', hw', he⟩ =>
        hnot (mem_iUnion.2 ⟨k', w', ⟨ball_subset_closedBall hw'.1, hw'.2⟩, he⟩)) ζ hζ).2
          ⟨by linarith, rfl⟩

end DoublePair

end BorderedFloer.Strips.East
