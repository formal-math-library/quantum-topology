/-
An angular field along the boundary of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularProfile
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularValue
import Canon.Lemmas.FloerAnalysis.IND.Maslov

/-!
# The field crosses the line of the boundary

The velocities of the curves of a diagram lie on the axes of the flat charts, and an angular field
crosses them.  So along the boundary of a model the vectors of the field are not real in any chart,
and twice the angle from the real line to the field, plus twice the turn, is a real function that
gives the squares of the phases and is continuous off east infinity.

## Main definitions

* `BorderedFloer.Strips.CurveModel.lineTurn`: the function.

## Main results

* `BorderedFloer.Strips.CurveModel.im_fieldVector_ne_zero`: the field crosses the line.
* `BorderedFloer.Strips.CurveModel.lineTurn_eq`: in any chart.
* `BorderedFloer.Strips.CurveModel.exp_lineTurn`: it gives the phases.
* `BorderedFloer.Strips.CurveModel.continuousWithinAt_lineTurn`: continuity.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis StripCover BorderedFloer.DomainFiniteness
open FloerAnalysis.TransverseField (component_chartAt)
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {F : H.Surface → ℂ}

/-- A real linear injection of the plane that makes one vector real makes no vector real that is
independent of it. -/
theorem im_ne_zero_of_line {T : ℂ →L[ℝ] ℂ} (hT : ∀ z, T z = 0 → z = 0) {a b : ℂ}
    (ha : (T a).im = 0) (hab : (conj a * b).im ≠ 0) : (T b).im ≠ 0 := fun hb => by
  have hz := hT ((T a).re • b - (T b).re • a) (by
    rw [map_sub, map_smul, map_smul]
    refine Complex.ext ?_ ?_ <;> simp [ha, hb]
    ring)
  have ha0 : (T a).re ≠ 0 := fun h => hab (by simp [hT a (Complex.ext h ha)])
  refine hab ((mul_eq_zero.1 ?_).resolve_left ha0)
  have h := congrArg (fun z : ℂ => (conj a * z).im) hz
  simp [Complex.mul_im] at h
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination h

/-- **At a point of the lower set** the velocity of the curve there crosses an angular field and is
real in every flat chart. -/
theorem IsAngularField.exists_alpha_velocity (hF : IsAngularField H F) {a : H.Surface}
    (ha : a ∈ H.alphaSet) (hne : a ≠ H.puncture) :
    ∃ i s, alphaCurve H i s = a ∧ (conj (velocity (alphaCurve H i) s) * F a).im ≠ 0 ∧
      ∀ c, IsFlatChart H c → a ∈ c.source → (fderiv ℝ (c ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)
        (velocity (alphaCurve H i) s)).im = 0 := by
  obtain ⟨i, s, his⟩ := exists_alphaCurve H ha hne
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  subst his
  refine ⟨i, Circle.exp θ, rfl, ?_, fun c hc hac => ?_⟩
  · rcases i with i | i
    · exact hF.cross_alpha i _
    · exact hF.cross_arc i _ fun h => hne (by rw [h]; exact (H.arc_spec.1 i).2.1)
  obtain ⟨hemb, hsm⟩ := alphaCurve_spec H i
  set a := alphaCurve H i (Circle.exp θ)
  set χ := chartAt ℂ a
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := IsManifold.chart_mem_maximalAtlas a
  have h1 := Adjunction.hasDerivAt_component_velocity (hsm _ hne).1 hχ (mem_chart_source ℂ a)
  rw [component_chartAt] at h1
  have hd : DifferentiableAt ℝ (c ∘ χ.symm) (χ a) :=
    ((FlatSystem.contDiffOn_change (CurveModel.contMDiffOn_chart hχ).2 hc.smooth).contDiffAt
      ((χ.symm.trans c).open_source.mem_nhds ⟨χ.map_source (mem_chart_source ℂ a), show χ.symm
        (χ a) ∈ c.source by
        rw [χ.left_inv (mem_chart_source ℂ a)]; exact hac⟩)).differentiableAt (by simp)
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq θ h1 rfl)
  have hcc : ContinuousAt (fun t : ℝ => alphaCurve H i (Circle.exp t)) θ :=
    (hemb.continuous.comp Circle.exp.continuous).continuousAt
  refine h2.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hcc.preimage_mem_nhds (χ.open_source.mem_nhds (mem_chart_source ℂ a)),
    hcc.preimage_mem_nhds (c.open_source.mem_nhds hac)] with t ht htc
  simp only [Function.comp_apply, Complex.imCLM_apply]
  rw [χ.left_inv ht]
  refine ((hc.alpha.resolve_left (not_disjoint_iff.2 ⟨a, hac, ha⟩)) _ htc).1 ?_
  rcases i with i | i
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩))
  · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩)

/-- **At a point of the upper set** the velocity crosses an angular field and is imaginary in every
flat chart. -/
theorem IsAngularField.exists_beta_velocity (hF : IsAngularField H F) {a : H.Surface}
    (ha : a ∈ H.betaSet) :
    ∃ j s, H.beta j s = a ∧ (conj (velocity (H.beta j) s) * F a).im ≠ 0 ∧
      ∀ c, IsFlatChart H c → a ∈ c.source →
        (fderiv ℝ (c ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) (velocity (H.beta j) s)).re = 0 := by
  obtain ⟨j, s, hjs⟩ := mem_iUnion.1 ha
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  subst hjs
  refine ⟨j, Circle.exp θ, rfl, hF.cross_beta j _, fun c hc hac => ?_⟩
  have hb := (H.circle_spec.1 j).1
  set a := H.beta j (Circle.exp θ)
  set χ := chartAt ℂ a
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := IsManifold.chart_mem_maximalAtlas a
  have h1 := Adjunction.hasDerivAt_component_velocity (hb.contMDiff (Circle.exp θ)) hχ
    (mem_chart_source ℂ a)
  rw [component_chartAt] at h1
  have hd : DifferentiableAt ℝ (c ∘ χ.symm) (χ a) :=
    ((FlatSystem.contDiffOn_change (CurveModel.contMDiffOn_chart hχ).2 hc.smooth).contDiffAt
      ((χ.symm.trans c).open_source.mem_nhds ⟨χ.map_source (mem_chart_source ℂ a), show χ.symm
        (χ a) ∈ c.source by
        rw [χ.left_inv (mem_chart_source ℂ a)]; exact hac⟩)).differentiableAt (by simp)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq θ h1 rfl)
  have hcc : ContinuousAt (fun t : ℝ => H.beta j (Circle.exp t)) θ :=
    (hb.isEmbedding.continuous.comp Circle.exp.continuous).continuousAt
  refine h2.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hcc.preimage_mem_nhds (χ.open_source.mem_nhds (mem_chart_source ℂ a)),
    hcc.preimage_mem_nhds (c.open_source.mem_nhds hac)] with t ht htc
  simp only [Function.comp_apply, Complex.reCLM_apply]
  rw [χ.left_inv ht]
  exact ((hc.beta.resolve_left (not_disjoint_iff.2 ⟨a, hac, ha⟩)) _ htc).1
    (mem_iUnion.2 ⟨j, mem_range_self _⟩)

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {ϑ : X → ℝ}

/-- **The field crosses the line** of the boundary in every chart. -/
theorem im_fieldVector_ne_zero (hF : IsAngularField H F) {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) (hb : q ∈ (𝓡∂ 2).boundary X)
    (hbd : ((v q).re = 1 ∧ M.centre q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.centre q ∈ H.betaSet)) :
    (M.fieldVector F i q 0).im ≠ 0 := by
  obtain ⟨hi, hne'⟩ := centre_mem hq
  have hne := hne' hE
  set a := M.centre q
  set χ := chartAt ℂ a
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := IsManifold.chart_mem_maximalAtlas a
  set T : ℂ →L[ℝ] ℂ := (M.cover.readingFactor M.centre i q)⁻¹ •
    fderiv ℝ (M.cover.readingChart i ∘ χ.symm) (χ a)
  have hT : ∀ z, T z = 0 → z = 0 := fun z hz => by_contra fun hz0 => by
    simp only [T, smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero,
      SourceCover.readingFactor_ne_zero hi hne, false_or] at hz
    obtain ⟨h1, h2⟩ := contMDiffOn_chart (H := H) hχ
    exact fderiv_change_ne_zero h1 h2 (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2 (mem_chart_source _ _) hi hz0 hz
  have hval : M.fieldVector F i q 0 = T (F a) := by
    simp [fieldVector, T, scalarEquiv_symm_apply, a, χ]
  rw [hval]
  rcases hbd with ⟨h1, hα⟩ | ⟨h0, hβ⟩
  · obtain ⟨_, _, _, hw, hflat⟩ := hF.exists_alpha_velocity hα hne
    refine im_ne_zero_of_line hT ?_ hw
    by_cases hd : Disjoint (M.cover.nbhd i) E
    · simp only [T, (SourceCover.readingFactor_boundary hb hq hi).1 h1 hd, inv_one, one_smul]
      exact hflat _ (M.cover.isFlatChart_readingChart hd) hi
    · obtain ⟨b, hab, -, hbf⟩ := exists_isFlatChart hne isOpen_univ (mem_univ a)
      have hh : a ∈ H.endChart.source := M.cover.readingChart_east hd ▸ hi
      have := hbf.im_div_change_endChart_eq_zero hh hab hα (hflat b hbf hab)
      rw [← FlatSystem.fderiv_change (contMDiffOn_chart hχ).2 hbf.smooth hbf.smooth_symm
        (contMDiffOn_endChart H).1 (mem_chart_source _ _) hab hh] at this
      simpa [T, SourceCover.readingFactor, if_neg hd, M.cover.readingChart_east hd] using this
  · obtain ⟨_, _, _, hw, hflat⟩ := hF.exists_beta_velocity hβ
    obtain ⟨hd, hfac⟩ := (SourceCover.readingFactor_boundary hb hq hi).2 h0 hβ
    refine im_ne_zero_of_line hT ?_ hw
    simpa [T, hfac, Complex.mul_im] using hflat _ (M.cover.isFlatChart_readingChart hd) hi

/-- Without turn the value is not real on the boundary. -/
theorem im_fieldValue_ne_zero (hF : IsAngularField H F) {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) (hb : q ∈ (𝓡∂ 2).boundary X)
    (hbd : ((v q).re = 1 ∧ M.centre q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.centre q ∈ H.betaSet)) :
    (M.fieldValue F 0 i ((M.cover.chart i).toFun q)).im ≠ 0 := by
  have hp := (M.rawLead_facts (M.coord_mem hq) (Metric.mem_ball_self M.radius_pos)).2
  simpa [-Complex.equivRealProdCLM_apply, fieldValue_coord hq hE, Index.lineCoord, Complex.mul_im,
    Complex.div_im,
    Complex.normSq_ofReal, hp.ne'] using im_fieldVector_ne_zero hF hq hE hb hbd

variable (M F ϑ) in
open Classical in
/-- Twice the angle from the real line to the field, plus twice the turn. -/
def lineTurn (q : X) : ℝ :=
  if h : ∃ i, q ∈ (M.cover.chart i).source then
    2 * lineAngle 1 (M.fieldValue F 0 h.choose ((M.cover.chart h.choose).toFun q)) + 2 * ϑ q
  else 0

variable [BorderedRiemannSurface X] {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}
  (hchart : ∀ i, (B.chart i).toPartialEquiv = (M.cover.chart i).toPartialEquiv)
  (hchange : B.change = M.cover.frameChange M.centre)
  (hlead : B.lead = fun i x => M.rawLead i x (M.base, 0)) (hproj : B.proj = v)
  (hF : IsAngularField H F)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ M.centre q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.centre q ∈ H.betaSet))
include hchart hchange hlead hproj hF hbd

/-- **In any chart.** -/
theorem lineTurn_eq {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hE : q ∉ E) (hb : q ∈ (𝓡∂ 2).boundary X) :
    M.lineTurn F ϑ q = 2 * lineAngle 1 (M.fieldValue F 0 i ((M.cover.chart i).toFun q))
      + 2 * ϑ q := by
  have h : ∃ l, q ∈ (M.cover.chart l).source := ⟨i, hq⟩
  rw [lineTurn, dif_pos h]
  set j := h.choose
  have hj : q ∈ (M.cover.chart j).source := h.choose_spec
  have hsrc : ∀ l, (B.chart l).source = (M.cover.chart l).source := fun l =>
    congrArg (fun e : PartialEquiv X ℂ => e.source) (hchart l)
  have hfun : ∀ l, (B.chart l).toFun = (M.cover.chart l).toFun := fun l =>
    congrArg (fun e : PartialEquiv X ℂ => e.toFun) (hchart l)
  have hjB : q ∈ (B.chart j).source := hsrc j ▸ hj
  have hiB : q ∈ (B.chart i).source := hsrc i ▸ hq
  have hbd' := hbd q ⟨hb, fun hP => hP.elim
    (disjoint_left.1 (M.cover.disjoint_source i) hq) hE⟩
  have him := B.factor_im (k := j) (i := i) hjB hiB (by
    rw [hproj]
    exact hbd'.elim (fun h => .inr h.1) fun h => .inl h.1)
  have key := fieldValue_eq (F := F) (ϑ := 0) (B := B) hchart hchange hlead hjB hiB
  rw [hfun, hfun] at key
  obtain ⟨r, hr⟩ : ∃ r : ℝ, B.factor j i q = r := ⟨_, Complex.ext rfl him⟩
  have hr0 : r ≠ 0 := fun h0 => B.factor_ne_zero hjB hiB (by rw [hr, h0, Complex.ofReal_zero])
  have hne : (M.fieldValue F 0 i ((M.cover.chart i).toFun q) / 1).im ≠ 0 := by
    rw [div_one]
    exact im_fieldValue_ne_zero hF hq hE hb hbd'
  rw [key, hr]
  have := FloerAnalysis.Index.lineAngle_real_mul hne one_ne_zero hr0
  rw [Complex.ofReal_one, one_mul] at this
  rw [this]

/-- **It gives the squares of the phases.** -/
theorem exp_lineTurn {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hE : q ∉ E) (hb : q ∈ (𝓡∂ 2).boundary X) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) /
        conj (M.fieldValue F ϑ i ((M.cover.chart i).toFun q)) =
      Complex.exp ((M.lineTurn F ϑ q : ℂ) * Complex.I) := by
  set w := M.fieldValue F 0 i ((M.cover.chart i).toFun q)
  have hw : w ≠ 0 := fun h => im_fieldValue_ne_zero hF hq hE hb (hbd q ⟨hb, fun hP => hP.elim
    (disjoint_left.1 (M.cover.disjoint_source i) hq) hE⟩) (show w.im = 0 by simp [h])
  have hval : M.fieldValue F ϑ i ((M.cover.chart i).toFun q) =
      Complex.exp (ϑ q * Complex.I) * w := by
    simp [w, fieldValue_coord hq hE]
  have hc : conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) / w := by
    rw [eq_div_iff hw, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hval, lineTurn_eq hchart hchange hlead hproj hF hbd hq hE hb, Complex.ofReal_add, add_mul,
    Complex.exp_add, HeegaardFloer.ClassMaslov.exp_two_mul_lineAngle one_ne_zero hw, div_one,
    HeegaardFloer.ClassMaslov.turn, map_mul, ← Complex.exp_conj, hc]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  rw [show ((2 * ϑ q : ℝ) : ℂ) * Complex.I = (2 : ℕ) * ((ϑ q : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul]
  have := Complex.exp_ne_zero ((ϑ q : ℂ) * Complex.I)
  push_cast
  field_simp

/-- **Continuity** along the boundary off east infinity. -/
theorem continuousWithinAt_lineTurn (hϑ : ContinuousOn ϑ Eᶜ) (hEc : IsClosed E)
    (hcont : ∀ i, ContinuousOn (M.fieldValue F ϑ i) (M.cover.chart i).target) {i : Fin M.cover.size}
    {q : X} (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) {A : Set X}
    (hA : A ⊆ (𝓡∂ 2).boundary X) (hqA : q ∈ A) :
    ContinuousWithinAt (M.lineTurn F ϑ) A q := by
  set c := M.cover.chart i
  set w : X → ℂ := fun p => Complex.exp (-(ϑ p : ℂ) * Complex.I) * M.fieldValue F ϑ i (c.toFun p)
  have hϑq : ContinuousAt ϑ q := hϑ.continuousAt (hEc.isOpen_compl.mem_nhds hE)
  have hwc : ContinuousAt w q := by
    refine ContinuousAt.mul (by fun_prop) ?_
    exact ((hcont i).comp c.continuousOn_toFun fun p hp => c.map_source' hp).continuousAt
      (c.open_source.mem_nhds hq)
  have hw : ∀ p ∈ c.source, p ∉ E → w p = M.fieldValue F 0 i (c.toFun p) := fun p hp hpE => by
    simp only [w, c, fieldValue_coord hp hpE, neg_mul, Complex.exp_neg, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    exact inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _
  have hne : (w q / (fun _ : X => (1 : ℂ)) q).im ≠ 0 := by
    simp only [div_one]
    rw [hw q hq hE]
    exact im_fieldValue_ne_zero hF hq hE (hA hqA) (hbd q ⟨hA hqA, fun hP => hP.elim
      (disjoint_left.1 (M.cover.disjoint_source i) hq) hE⟩)
  refine (((FloerAnalysis.Index.continuousAt_lineAngle continuousAt_const hwc hne).const_mul 2).add
    (hϑq.const_mul 2)).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hqA
  filter_upwards [nhdsWithin_le_nhds (c.open_source.mem_nhds hq),
    nhdsWithin_le_nhds (hEc.isOpen_compl.mem_nhds hE), self_mem_nhdsWithin] with p hp hpE hpA
  rw [lineTurn_eq hchart hchange hlead hproj hF hbd hp hpE (hA hpA), Pi.add_apply, hw p hp hpE]

end CurveModel

end BorderedFloer.Strips
