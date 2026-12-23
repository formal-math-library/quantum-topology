/-
A field of the surface in the charts of a model.
-/
import Canon.Lemmas.BorderedFloer.DomainCount
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.FieldOrder
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Push
import Canon.Lemmas.BorderedFloer.Strips.Index.ModelBranched

/-!
# Fields along the centre of a model

A field of the surface gives at the centre of a model a vector in every chart: its component in
the reading chart divided by the factor of the reading.  The changes of frame carry these vectors
to one another.  In the complex coordinates of the structure of the fibre, times a factor of
absolute value one that is continuous off east infinity and undoes there the turn of an angular
field, they form the values of a field of the line, continuous up to the punctures at east
infinity, where it is one.

## Main definitions

* `BorderedFloer.Strips.CurveModel.fieldVector`: the vectors.
* `BorderedFloer.Strips.CurveModel.fieldValue`: the values.
* `BorderedFloer.Strips.CurveModel.fieldMap`: the linear maps from the components to the values.

## Main results

* `BorderedFloer.Strips.CurveModel.frameChange_fieldVector`: the changes of frame.
* `BorderedFloer.Strips.CurveModel.fieldValue_eq`: the values change by the factors.
* `BorderedFloer.Strips.CurveModel.continuousOn_fieldValue`: continuity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis StripCover
open FloerAnalysis.TransverseField (component IsContinuousField)
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips

namespace Index

/-- The coordinate of a line as a real linear map of the plane, for a structure that takes the
real vector to `p`. -/
def lineCoordMap (p : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight ((Complex.I - p.re) / p.im)

/-- It is the coordinate. -/
theorem lineCoord_eq_lineCoordMap (a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (w : Fin 1 → ℂ) :
    lineCoord a w = lineCoordMap (a (fun _ => 1) 0) (w 0) := by
  simp only [lineCoord, lineCoordMap, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul, mul_one]
  push_cast
  ring

/-- It keeps the orientation. -/
theorem det_lineCoordMap_pos {p : ℂ} (hp : 0 < p.im) : 0 < (lineCoordMap p).det := by
  rw [DomainCount.det_eq_im]
  simp only [lineCoordMap, add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul,
    zero_smul, add_zero, zero_add, map_one, one_mul, Complex.div_ofReal_im, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  exact one_div_pos.2 hp

/-- It depends continuously on the structure. -/
theorem continuousOn_lineCoordMap : ContinuousOn lineCoordMap {p : ℂ | p.im ≠ 0} := by
  unfold lineCoordMap
  refine continuousOn_const.add ?_
  refine ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous.comp_continuousOn
    ((continuousOn_const.sub (Complex.continuous_ofReal.comp
      Complex.continuous_re).continuousOn).div
      (Complex.continuous_ofReal.comp Complex.continuous_im).continuousOn fun p hp => ?_)).congr
    fun p _ => rfl
  exact Complex.ofReal_ne_zero.2 hp

end Index

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (F : H.Surface → ℂ) (ϑ : X → ℝ)

/-- The vector of the field `F` at the centre in a chart: the component in the reading chart
divided by the factor. -/
def fieldVector (i : Fin M.cover.size) (q : X) : Fin 1 → ℂ :=
  scalarEquiv.symm ((M.cover.readingFactor M.centre i q)⁻¹ *
    fderiv ℝ (M.cover.readingChart i ∘ (chartAt ℂ (M.centre q)).symm)
      (chartAt ℂ (M.centre q) (M.centre q)) (F (M.centre q)))

open scoped Classical in
/-- The value of the field in the complex coordinates of a chart, turned by `ϑ`, and one at east
infinity. -/
def fieldValue (i : Fin M.cover.size) (z : ℂ) : ℂ :=
  if (M.cover.chart i).invFun z ∈ E then 1 else
    Complex.exp (ϑ ((M.cover.chart i).invFun z) * Complex.I) *
      Index.lineCoord (M.rawLead i (equivRealProdCLM z) (M.base, 0))
        (M.fieldVector F i ((M.cover.chart i).invFun z))

/-- The linear map that takes the component at the centre in the chart `φ` of the surface to the
value in a chart. -/
def fieldMap (i : Fin M.cover.size) (φ : OpenPartialHomeomorph H.Surface ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let q := (M.cover.chart i).invFun z
  Complex.exp (ϑ q * Complex.I) •
    ((Index.lineCoordMap (M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0)).comp
      ((M.cover.readingFactor M.centre i q)⁻¹ •
        fderiv ℝ (M.cover.readingChart i ∘ φ.symm) (φ (M.centre q))))

variable {M F ϑ}

/-- The centre of a point of a chart lies in the reading chart, and off east infinity is not the
puncture. -/
theorem centre_mem {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) :
    M.centre q ∈ (M.cover.readingChart i).source ∧ (q ∉ E → M.centre q ≠ H.puncture) :=
  ⟨M.mapsTo_centre i ((M.cover.source_eq i).subset hq).1,
    fun hE h => hE ((M.isCentre.eq_puncture_iff q).1 h)⟩

/-- A chart of the surface is smooth over the reals. -/
theorem contMDiffOn_chart {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn φ.open_source
      ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)),
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn φ.open_target
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp))⟩

/-- Between charts of the complex atlas the real derivative multiplies by the complex one. -/
theorem fderiv_change_eq_deriv_mul {φ ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface) {a : H.Surface} (haφ : a ∈ φ.source)
    (haψ : a ∈ ψ.source) (w : ℂ) :
    fderiv ℝ (ψ ∘ φ.symm) (φ a) w = deriv (ψ ∘ φ.symm) (φ a) * w := by
  rw [(differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hψ haφ
    haψ).1.hasDerivAt.complexToReal_fderiv.fderiv]
  simp

/-- The vector from the component in any chart of the complex atlas at the centre. -/
theorem fieldVector_eq {i : Fin M.cover.size} {q : X} {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface)
      (hi : M.centre q ∈ (M.cover.readingChart i).source)
    (hqφ : M.centre q ∈ φ.source) :
    M.fieldVector F i q = scalarEquiv.symm ((M.cover.readingFactor M.centre i q)⁻¹ *
      fderiv ℝ (M.cover.readingChart i ∘ φ.symm) (φ (M.centre q))
        (component F φ (M.centre q))) := by
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M.centre q)
  rw [fieldVector, component, ← fderiv_change_eq_deriv_mul hχ hφ (mem_chart_source _ _) hqφ,
    ← FlatSystem.fderiv_change (contMDiffOn_chart hχ).2 (contMDiffOn_chart hφ).1
      (contMDiffOn_chart hφ).2 (M.cover.contMDiffOn_readingChart i).1 (mem_chart_source _ _) hqφ hi]

/-- The derivative of a change of charts is injective. -/
theorem fderiv_change_ne_zero {b c : OpenPartialHomeomorph H.Surface ℂ}
    (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source)
    (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target) {a : H.Surface} (hab : a ∈ b.source)
    (hac : a ∈ c.source) {w : ℂ} (hw : w ≠ 0) : fderiv ℝ (c ∘ b.symm) (b a) w ≠ 0 := fun h => hw (by
  have := FlatSystem.fderiv_change hb' hc hc' hb hab hac hab w
  rwa [h, map_zero, fderiv_change_self hab, ContinuousLinearMap.id_apply] at this)

/-- **The vector vanishes with the field.** -/
theorem fieldVector_eq_zero_iff {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) :
    M.fieldVector F i q = 0 ↔ F (M.centre q) = 0 := by
  obtain ⟨hi, hne⟩ := centre_mem hq
  refine ⟨fun h => by_contra fun hF => ?_, fun h => by simp [fieldVector, h]⟩
  have h' := congrArg scalarEquiv h
  rw [fieldVector, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h'
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact SourceCover.readingFactor_ne_zero hi (hne hE) (inv_eq_zero.1 h'')
  · obtain ⟨h1, h2⟩ := contMDiffOn_chart (H := H)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M.centre q))
    exact fderiv_change_ne_zero h1 h2 (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2 (mem_chart_source _ _) hi hF h''

/-- **The changes of frame carry the vectors.** -/
theorem frameChange_fieldVector {i j : Fin M.cover.size} {q : X}
    (hi : q ∈ (M.cover.chart i).source) (hj : q ∈ (M.cover.chart j).source) (hE : q ∉ E) :
    M.cover.frameChange M.centre j i q (M.fieldVector F i q) = M.fieldVector F j q := by
  obtain ⟨hai, hne⟩ := centre_mem hi
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M.centre q)
  rw [SourceCover.frameChange_apply hai (hne hE), fieldVector, fieldVector,
    ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc (M.cover.readingFactor M.centre i q),
    mul_inv_cancel₀ (SourceCover.readingFactor_ne_zero hai (hne hE)), one_mul,
    ← FlatSystem.fderiv_change (contMDiffOn_chart hχ).2 (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2 (M.cover.contMDiffOn_readingChart j).1
      (mem_chart_source _ _) hai (centre_mem hj).1]

/-- The value at the coordinate of a point. -/
theorem fieldValue_coord {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hE : q ∉ E) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = Complex.exp (ϑ q * Complex.I) *
      Index.lineCoord (M.rawLead i (equivRealProdCLM ((M.cover.chart i).toFun q)) (M.base, 0))
        (M.fieldVector F i q) := by
  rw [fieldValue, (M.cover.chart i).left_inv' hq, if_neg hE]

/-- **The values vanish with the field** off east infinity, where they are one. -/
theorem fieldValue_eq_zero_iff {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = 0 ↔ q ∉ E ∧ F (M.centre q) = 0 := by
  by_cases hE : q ∈ E
  · simp [fieldValue, (M.cover.chart i).left_inv' hq, hE]
  · have hpos := (M.rawLead_facts (M.coord_mem hq) (mem_ball_self M.radius_pos)).2
    rw [fieldValue_coord hq hE, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
      ← fieldVector_eq_zero_iff (F := F) hq hE, and_iff_right hE]
    refine ⟨fun h => ?_, fun h => by simp [h, Index.lineCoord]⟩
    have := Index.lineFrame_lineCoord hpos (M.fieldVector F i q)
    rwa [h, map_zero, eq_comm] at this

variable [BorderedRiemannSurface X] {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}

/-- **The values change by the factors** of a branched system with the charts, changes of frame
and structures of the model. -/
theorem fieldValue_eq (hchart : ∀ i, (B.chart i).toPartialEquiv = (M.cover.chart i).toPartialEquiv)
    (hchange : B.change = M.cover.frameChange M.centre)
    (hlead : B.lead = fun i x => M.rawLead i x (M.base, 0)) {i j : Fin M.cover.size} {q : X}
    (hj : q ∈ (B.chart j).source) (hi : q ∈ (B.chart i).source) :
    M.fieldValue F ϑ j ((B.chart j).toFun q) =
      B.factor j i q * M.fieldValue F ϑ i ((B.chart i).toFun q) := by
  have hfun : ∀ l, (B.chart l).toFun = (M.cover.chart l).toFun := fun l =>
    congrArg (fun e : PartialEquiv X ℂ => e.toFun) (hchart l)
  have hsrc : ∀ l, (B.chart l).source = (M.cover.chart l).source := fun l =>
    congrArg (fun e : PartialEquiv X ℂ => e.source) (hchart l)
  have hi' : q ∈ (M.cover.chart i).source := hsrc i ▸ hi
  have hj' : q ∈ (M.cover.chart j).source := hsrc j ▸ hj
  by_cases hE : q ∈ E
  · obtain rfl : j = i := M.cover.puncture_unique q (.inr hE) j i
      ((M.cover.source_eq j).subset hj').1 ((M.cover.source_eq i).subset hi').1
    rw [B.factor_self hj, one_mul]
  · rw [hfun, hfun, fieldValue_coord hj' hE, fieldValue_coord hi' hE, mul_left_comm]
    congr 1
    have hco : ∀ l, B.lead l (B.toBranchedCharts.coords l q) =
        M.rawLead l (equivRealProdCLM ((M.cover.chart l).toFun q)) (M.base, 0) := fun l => by
      rw [hlead, Index.BranchedCharts.coords, hfun]
    obtain ⟨hpi, -⟩ := B.lead_coords hi
    obtain ⟨hpj, -⟩ := B.lead_coords hj
    rw [← hco i, ← hco j]
    refine Index.lineFrame_injective hpj ?_
    rw [Index.lineFrame_lineCoord hpj, ← frameChange_fieldVector hi' hj' hE, ← hchange]
    have h := B.change_lineFrame hj hi
      (Index.lineCoord (B.lead i (B.toBranchedCharts.coords i q)) (M.fieldVector F i q))
    rw [Index.BranchedSystem.frameAt, Index.BranchedSystem.frameAt,
      Index.lineFrame_lineCoord hpi] at h
    exact h

omit [BorderedRiemannSurface X]

/-- In a chart at east infinity an angular field has the turned unit vector as value. -/
theorem fieldValue_east {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E) {f : ℂ → ℝ}
    (hcomp : component F H.endChart (M.centre q) =
      spin f (H.endChart (M.centre q)) * H.endChart (M.centre q)) :
    M.fieldValue F ϑ i ((M.cover.chart i).toFun q) =
      Complex.exp (ϑ q * Complex.I) * spin f (H.endChart (M.centre q)) := by
  obtain ⟨hs, hne⟩ := centre_mem hq
  have hs' : M.centre q ∈ H.endChart.source := M.cover.readingChart_east hi ▸ hs
  rw [fieldValue_coord hq hE, Index.lineCoord_eq_lineCoordMap,
    fieldVector_eq (Adjunction.endChart_mem (H := H)) hs hs', M.cover.readingChart_east hi,
    fderiv_change_self hs', ContinuousLinearMap.id_apply, hcomp, SourceCover.readingFactor,
    if_neg hi, ← mul_assoc, mul_comm _ (spin f _), mul_assoc,
    inv_mul_cancel₀ (FlatSystem.endChart_ne_zero hs' (hne hE)), mul_one]
  have hlead : M.rawLead i (equivRealProdCLM ((M.cover.chart i).toFun q)) (M.base, 0)
      (fun _ => 1) 0 = Complex.I := by
    simp only [rawLead, if_neg hi, eastRaw, base]
    rw [standardLead_of_holomorphic ((M.east_data i hi).holomorphic _ (M.coord_mem hq))]
    simp [mulI, scalarEquiv]
  rw [hlead, scalarEquiv_symm_apply]
  simp only [Index.lineCoordMap, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, Complex.real_smul,
    Complex.ofReal_zero, sub_zero, Complex.ofReal_one, div_one, mul_one]
  rw [Complex.re_add_im]

/-- The values are those of the maps at the components. -/
theorem fieldValue_eq_fieldMap {i : Fin M.cover.size} {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface) {z : ℂ}
    (hz : z ∈ (M.cover.chart i).target) (hE : (M.cover.chart i).invFun z ∉ E)
    (hzφ : M.centre ((M.cover.chart i).invFun z) ∈ φ.source) :
    M.fieldValue F ϑ i z = M.fieldMap ϑ i φ z
      (component F φ (M.centre ((M.cover.chart i).invFun z))) := by
  rw [fieldValue, if_neg hE, Index.lineCoord_eq_lineCoordMap,
    fieldVector_eq hφ (centre_mem ((M.cover.chart i).map_target' hz)).1 hzφ, scalarEquiv_symm_apply]
  simp [fieldMap]

/-- The maps are continuous off east infinity. -/
theorem continuousWithinAt_fieldMap (hϑ : ContinuousOn ϑ Eᶜ) (hEc : IsClosed E)
    {i : Fin M.cover.size} {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (M.cover.chart i).target) (hE : (M.cover.chart i).invFun z₀ ∉ E)
    (hφ₀ : M.centre ((M.cover.chart i).invFun z₀) ∈ φ.source) :
    ContinuousWithinAt (M.fieldMap ϑ i φ) (M.cover.chart i).target z₀ := by
  set c := M.cover.chart i
  have hsymm : ContinuousWithinAt c.invFun c.target z₀ := c.continuousOn_invFun z₀ hz₀
  set ψ := M.cover.readingChart i
  have hac : ContinuousWithinAt (fun z => M.centre (c.invFun z)) c.target z₀ :=
    M.isCentre.continuous.continuousAt.comp_continuousWithinAt hsymm
  obtain ⟨hi₀, hne₀⟩ := centre_mem (c.map_target' hz₀)
  have hR : ContinuousWithinAt (fun z => M.cover.readingFactor M.centre i (c.invFun z)) c.target
      z₀ := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · simp only [SourceCover.readingFactor, if_pos hi]
      exact ((contDiff_frame.continuous.comp
        Complex.continuous_re).continuousAt.comp_continuousWithinAt
        continuousWithinAt_id).congr
        (fun z hz => congrArg (fun y : ℂ => frame y.re) (c.right_inv' hz))
        (congrArg (fun y : ℂ => frame y.re) (c.right_inv' hz₀))
    · simp only [SourceCover.readingFactor, if_neg hi]
      exact (H.endChart.continuousAt (M.cover.readingChart_east hi ▸ hi₀)).comp_continuousWithinAt
        (f := fun z => M.centre (c.invFun z)) hac
  have hD : ContinuousWithinAt
      (fun z => fderiv ℝ (ψ ∘ φ.symm) (φ (M.centre (c.invFun z)))) c.target z₀ := by
    have hd : ContinuousOn (fun y => fderiv ℝ (ψ ∘ φ.symm) y) (φ.symm.trans ψ).source :=
      (FlatSystem.contDiffOn_change (contMDiffOn_chart hφ).2
        (M.cover.contMDiffOn_readingChart i).1).continuousOn_fderiv_of_isOpen
        (φ.symm.trans ψ).open_source (by simp)
    exact (hd.continuousAt ((φ.symm.trans ψ).open_source.mem_nhds
      ⟨φ.map_source hφ₀, show φ.symm (φ (M.centre (c.invFun z₀))) ∈ ψ.source by
        rw [φ.left_inv hφ₀]; exact hi₀⟩)).comp_continuousWithinAt
        (f := fun z => φ (M.centre (c.invFun z))) ((φ.continuousAt hφ₀).comp_continuousWithinAt
          (f := fun z => M.centre (c.invFun z)) hac)
  have hmaps : MapsTo equivRealProdCLM c.target (HeegaardFloer.strip ∩ chartPart c) :=
    fun z hz => by
      have := M.coord_mem (c.map_target' hz)
      rwa [c.right_inv' hz] at this
  have hp : ContinuousWithinAt (fun z =>
    M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0)
      c.target z₀ :=
    (continuous_apply 0).continuousAt.comp_continuousWithinAt
      ((((M.contDiffOn_rawLead_base i).continuousOn _ (hmaps hz₀)).comp
        equivRealProdCLM.continuous.continuousWithinAt hmaps).clm_apply continuousWithinAt_const)
  have hlin : ContinuousWithinAt (fun z => Index.lineCoordMap
      (M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0)) c.target z₀ :=
    (Index.continuousOn_lineCoordMap.continuousAt ((isOpen_ne.preimage
      Complex.continuous_im).mem_nhds (M.rawLead_facts (hmaps hz₀)
        (mem_ball_self M.radius_pos)).2.ne')).comp_continuousWithinAt
      (f := fun z => M.rawLead i (equivRealProdCLM z) (M.base, 0) (fun _ => 1) 0) hp
  have hϑc : ContinuousWithinAt (fun z => Complex.exp (ϑ (c.invFun z) * Complex.I)) c.target z₀ :=
    (((Complex.continuous_ofReal.continuousAt.comp (hϑ.continuousAt
      (hEc.isOpen_compl.mem_nhds hE))).comp_continuousWithinAt hsymm).mul
        continuousWithinAt_const).cexp
  exact hϑc.smul (hlin.clm_comp
    ((hR.inv₀ (SourceCover.readingFactor_ne_zero hi₀ (hne₀ hE))).smul hD))

/-- **Continuity.**  If the field is continuous and the turn is continuous off east infinity and
undoes near it the turn of the field, the values are continuous. -/
theorem continuousOn_fieldValue (hF : IsContinuousField F) (hϑ : ContinuousOn ϑ Eᶜ)
    (hEc : IsClosed E)
    (hturn : ∀ e ∈ E, ∀ᶠ q in 𝓝 e, q ∉ E → ∀ i, q ∈ (M.cover.chart i).source →
      e ∈ M.cover.nbhd i → M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = 1)
    (i : Fin M.cover.size) : ContinuousOn (M.fieldValue F ϑ i) (M.cover.chart i).target := by
  intro z₀ hz₀
  set c := M.cover.chart i
  have hsymm : ContinuousWithinAt c.invFun c.target z₀ := c.continuousOn_invFun z₀ hz₀
  by_cases hE : c.invFun z₀ ∈ E
  · refine (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq ?_ (if_pos hE)
    filter_upwards [hsymm.eventually (hturn _ hE), self_mem_nhdsWithin] with z hz hzt
    by_cases hzE : c.invFun z ∈ E
    · exact if_pos hzE
    · have := hz hzE i (c.map_target' hzt) ((M.cover.source_eq i).subset (c.map_target' hz₀)).1
      rwa [c.right_inv' hzt] at this
  set φ := chartAt ℂ (M.centre (c.invFun z₀))
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := IsManifold.chart_mem_maximalAtlas _
  have hφ₀ : M.centre (c.invFun z₀) ∈ φ.source := mem_chart_source _ _
  have hac : ContinuousWithinAt (fun z => M.centre (c.invFun z)) c.target z₀ :=
    M.isCentre.continuous.continuousAt.comp_continuousWithinAt hsymm
  refine ((continuousWithinAt_fieldMap hϑ hEc hφ hz₀ hE hφ₀).clm_apply
    (((hF φ hφ).continuousAt (φ.open_source.mem_nhds hφ₀)).comp_continuousWithinAt
      (f := fun z => M.centre (c.invFun z)) hac)).congr_of_eventuallyEq ?_
    (fieldValue_eq_fieldMap hφ hz₀ hE hφ₀)
  filter_upwards [self_mem_nhdsWithin, hsymm.preimage_mem_nhdsWithin (hEc.isOpen_compl.mem_nhds hE),
    hac.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hφ₀)] with z hz hzE hzφ
  exact fieldValue_eq_fieldMap hφ hz hzE hzφ

end CurveModel

end BorderedFloer.Strips
