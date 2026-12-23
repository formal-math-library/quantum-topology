/-
The equation of a model at a curve moved to its source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySmooth
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakEquation
import Canon.Lemmas.BorderedFloer.Strips.Source.Structure
import Canon.Lemmas.BorderedFloer.Strips.Transversality.InteriorCharts
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelDirections

/-!
# The equation at a moved curve

A curve moved to an open part of the source of a model by an injective continuous map over a
deformed projection solves there, in every chart of the source, the equation of a curve over the
model of the deformed projection.  So at a family with small readings whose points are those of the
moved curve the equations of the model for the structures of the curve vanish almost everywhere
on that part where the cut-off functions do not.

## Main results

* `BorderedFloer.Strips.CurveModel.contDiffAt_lift_reading`: the classical equation in a chart.
* `BorderedFloer.Strips.CurveModel.ae_jetExpr_eq_zero_of_lift`: the equations of the model.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A weak derivative of a continuously differentiable map is its derivative. -/
theorem ae_eq_fderiv_of_hasWeakPartial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (ℝ × ℝ)} (hO : IsOpen O) {e : ℝ × ℝ}
    {U g : ℝ × ℝ → V} (hU : ContDiffOn ℝ 1 U O) (h : HasWeakPartial O e U g)
    (hg : ∀ K ⊆ O, IsCompact K → MemLp g p (volume.restrict K)) :
    g =ᵐ[volume.restrict O] fun x => fderiv ℝ U x e := by
  have hloc : ∀ x ∈ O, ∃ r > (0 : ℝ), closedBall x r ⊆ O := fun x hx =>
    (Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hx))
  choose r hr hsub using hloc
  obtain ⟨T, hT, hTc, hcov⟩ := TopologicalSpace.isOpen_biUnion_countable (univ : Set O)
    (fun x => ball x.1 (r x.1 x.2)) fun _ _ => isOpen_ball
  have hall : ∀ x : O, g =ᵐ[volume.restrict (ball x.1 (r x.1 x.2))] fun y => fderiv ℝ U y e := by
    intro x
    have hB : closedBall x.1 (r x.1 x.2) ⊆ O := hsub x.1 x.2
    have hBb := ball_subset_closedBall.trans hB
    have hcl := isCompact_closedBall x.1 (r x.1 x.2)
    have : IsFiniteMeasure (volume.restrict (closedBall x.1 (r x.1 x.2))) :=
      ⟨by simpa using hcl.measure_lt_top⟩
    have hd : ContinuousOn (fun y => fderiv ℝ U y e) O :=
      (hU.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := hcl.exists_bound_of_continuousOn (hd.mono hB)
    have h1 : MemLp (fun y => fderiv ℝ U y e) p (volume.restrict (closedBall x.1 (r x.1 x.2))) :=
      MemLp.of_bound ((hd.mono hB).aestronglyMeasurable hcl.measurableSet) C
        ((ae_restrict_mem hcl.measurableSet).mono fun y hy => hC y hy)
    have h2 := (h.mono hBb).ae_eq
      (hasWeakPartial_fderiv (U := ball x.1 (r x.1 x.2)) (v := e)
        (hU.mono (interior_subset.trans hBb)))
      ((hg _ hB hcl).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl))
      (h1.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl))
    rwa [isOpen_ball.interior_eq] at h2
  have hO' : O ⊆ ⋃ x ∈ T, ball (x : O).1 (r x.1 x.2) := fun y hy => by
    rw [hcov]
    exact mem_biUnion (mem_univ (⟨y, hy⟩ : O)) (mem_ball_self (hr y hy))
  refine ae_restrict_of_ae_restrict_of_subset hO' ?_
  exact (ae_restrict_biUnion_iff _ hTc _).2 fun x _ => hall x

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- Where the cut-off is one the coefficients of the model with a constant family are those of its
path. -/
theorem jetExpr_withFamily_eq {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hK : K ∈ H.structuresSplitOver V)
    (hKs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => PathCoefficients.coefficients K x₀ q.2)
      ((univ : Set ℝ) ×ˢ PathSpace.chartDomain ℂ x₀))
    {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ strip ∩ chartPart (M.cover.chart i))
    (h1 : M.cutoff i x = 1) (b : M.data.Parameter) {j : TR.Jet 1}
    (hj : j.1 ∈ ball (0 : Fin 1 → ℂ) M.radius) :
    let M' := M.withFamily (J' := fun _ : ℝ => K) hKs isOpen_univ (mem_univ 0) fun _ _ => hK
    TR.jetExpr (M'.lead i) (M'.zero i) x (((0 : ℝ), b), j) =
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x (b, j) := by
  intro M'
  suffices h : M'.lead i x (((0 : ℝ), b), j.1) = M.pathLead K i x (b, j.1) ∧
      M'.zero i x (((0 : ℝ), b), j.1) = M.pathZero K i x (b, j.1) by
    simp only [TR.jetExpr, h.1, h.2]
  suffices h : M'.pathLead K i x (b, j.1) = M.pathLead K i x (b, j.1) ∧
      M'.pathZero K i x (b, j.1) = M.pathZero K i x (b, j.1) from
    ⟨(congrFun (congrFun (M'.lead_eq_pathLead i) x) _).trans h.1,
      (congrFun (congrFun (M'.zero_eq_pathZero i) x) _).trans h.2⟩
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hi' : Disjoint (M'.cover.nbhd i) E := hi
    have e1 := ((M'.flatData hi').pullLead_facts hx hj).1
    have e2 := ((M.flatData hi).pullLead_facts hx hj).1
    simp only [pathLead, pathZero, if_pos hi, if_pos hi', chartLead, chartZero]
    exact ⟨(extend_of_one (b := pullZero (strip ∩ chartPart (M.cover.chart i))
        (fibreChart (M.expMap i) (M.map i)) (equationLead (M.cover.readingChart i)
          (fun L : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface => L)
          (chartModel M.data M.disc M.scale i))) h1 e1).1.trans
      (extend_of_one (b := pullZero (strip ∩ chartPart (M.cover.chart i))
        (fibreChart (M.expMap i) (M.map i)) (equationLead (M.cover.readingChart i)
          (fun L : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface => L)
          (chartModel M.data M.disc M.scale i))) h1 e2).1.symm, rfl⟩
  · have hi' : ¬ Disjoint (M'.cover.nbhd i) E := hi
    simp only [pathLead, pathZero, if_neg hi, if_neg hi']
    exact ⟨rfl, rfl⟩

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {K : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'} {u' : X' → H.Surface}
  {v' : X' → ℂ} {Φ : X → X'} {b : M.data.Parameter}
  (hv : IsStripMap v Pm Pp)
  (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h' : IsSimpleCurve H K x' y' ρ' Pm' Pp' E' u' v') (hreg : M.data.IsRegular b)
  (hadapt : let w := M.data.deform b
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      BorderedRiemannSurface.IsAdapted C (cy := cs) w)
  {Ω : Set X} (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) (hinj : InjOn Φ Ω)
  (hends : ∀ r ∈ Ω, (Φ r ∈ Pm' ↔ r ∈ Pm) ∧ (Φ r ∈ Pp' ↔ r ∈ Pp))
  (hside : ∀ r ∈ Ω, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
  (hvΦ : ∀ r ∈ Ω, r ∉ Pm ∪ Pp → v' (Φ r) = M.data.deform b r)
include hv hK h' hreg hadapt hΩ hΦ hinj hside hvΦ

omit [CompactSpace X] in
/-- **A moved curve in a chart of the source.**  Inside and off east infinity its reading in a
chart of the surface is smooth and solves the equation over the model of the deformed
projection. -/
theorem contDiffAt_lift_reading {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i)
    (hxΩ : chartPoint (M.cover.chart i) x ∈ Ω)
    {c : OpenPartialHomeomorph H.Surface ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hmem : u' (Φ (chartPoint (M.cover.chart i) x)) ∈ c.source) :
    let U := fun a => c (u' (Φ (chartPoint (M.cover.chart i) a)))
    let F := chartModel M.data M.disc M.scale i b
    ContDiffAt ℝ ∞ U x ∧ ∀ w : ℂ,
      fderiv ℝ U x (Complex.equivRealProdCLM (pulledStructure F (toC x) w)) =
        chartCoeff c (fun _ => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F (toC x)).re) (0, U x)
          (fderiv ℝ U x (Complex.equivRealProdCLM w)) := by
  intro U F
  have := h'.source.1
  have := h'.source.2
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨C, hC⟩ := hadapt
  let _ : ChartedSpace (EuclideanHalfSpace 2) X := cs
  obtain ⟨hxs, hqi, hqE⟩ := M.of_mem_offEast hx
  set c₁ := M.cover.chart i
  set q := chartPoint c₁ x
  have hw : toC x ∈ c₁.region ∩ openStrip := by
    refine ⟨hxs.2, ?_⟩
    have := mem_interior_strip_iff.1 hx.1.1
    exact ⟨this.1, this.2⟩
  have hqb : q ∉ (𝓡∂ 2).boundary X := M.chartPoint_notMem_boundary hv hx
  set e := chartAt (EuclideanHalfSpace 2) q with he_def
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  set e₁ := @chartAt (EuclideanHalfSpace 2) _ X _ C q
  have he₁ : e₁ ∈ C.atlas := @chart_mem_atlas (EuclideanHalfSpace 2) X _ _ C q
  have hqe₁ : q ∈ e₁.source := @mem_chart_source (EuclideanHalfSpace 2) X _ _ C q
  set e₂ := chartAt (EuclideanHalfSpace 2) (Φ q)
  have he₂ : e₂ ∈ atlas (EuclideanHalfSpace 2) X' := chart_mem_atlas _ _
  have hqe₂ : Φ q ∈ e₂.source := mem_chart_source _ _
  -- the coordinate of the source
  set T : ℂ → ℂ := fun a => coord e (c₁.invFun a)
  have hT : DifferentiableAt ℂ T (toC x) := c₁.differentiableAt_coord_symm he hw hqe
  have hz : 0 < (T (toC x)).im := (coord_im_nonneg e q).lt_of_ne fun h0 =>
    hqb ((coord_im_eq_zero_iff he hqe).1 h0.symm)
  have hTt : ofComplex (T (toC x)) ∈ (e.symm ≫ₕ e₁).source := by
    refine ⟨(coord_mem_half e hqe).2, ?_⟩
    show e.symm (ofComplex (coord e q)) ∈ e₁.source
    rw [show e.symm (ofComplex (coord e q)) = q from param_coord e hqe]
    exact hqe₁
  have hTev : ∀ᶠ a in 𝓝 (toC x), a ∈ c₁.target ∧ c₁.invFun a ∈ e.source ∧
      param e (T a) = c₁.invFun a := by
    have hct := (c₁.continuousOn_invFun.mono c₁.isOpen_inner.2).continuousAt
      (c₁.isOpen_inner.1.mem_nhds hw)
    filter_upwards [c₁.isOpen_inner.1.mem_nhds hw,
      hct.eventually (e.open_source.mem_nhds hqe)] with a ha hae
    exact ⟨c₁.isOpen_inner.2 ha, hae, param_coord e hae⟩
  -- the structures
  set f : ℂ → ℂ := fun a => M.data.deform b (param e a)
  have hFf : F =ᶠ[𝓝 (toC x)] f ∘ T := hTev.mono fun a ha => by
    rw [Function.comp_apply]
    show F a = M.data.deform b (param e (T a))
    rw [ha.2.2, ← M.model_coord b (c₁.map_target' ha.1), c₁.right_inv' ha.1]
  have hψ : DifferentiableAt ℂ (fun a => c₁.toFun (param e a)) (T (toC x)) :=
    c₁.holomorphic e he _ hz hTt.1 (by
      show param e (coord e q) ∈ c₁.source
      rw [param_coord e hqe]
      exact hqi)
  have hfd : DifferentiableAt ℝ f (T (toC x)) := by
    refine ((((M.contDiff_chartModel i b).differentiable (by simp)) _).comp _
      (hψ.restrictScalars ℝ)).congr_of_eventuallyEq ?_
    have hp : ∀ᶠ a in 𝓝 (T (toC x)), param e a ∈ c₁.source :=
      ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hTt.1)).eventually
        (c₁.open_source.mem_nhds (by
          show param e (coord e q) ∈ c₁.source
          rw [param_coord e hqe]
          exact hqi))
    filter_upwards [hp] with a ha
    exact (M.model_coord b ha).symm
  have hST : ∀ w, deriv T (toC x) * pulledStructure F (toC x) w =
      pulledStructure f (T (toC x)) (deriv T (toC x) * w) := fun w => by
    rw [pulledStructure_congr hFf]
    rcases eq_or_ne (deriv T (toC x)) 0 with h0 | h0
    · simp [h0]
    · exact pulledStructure_comp hfd hT.hasDerivAt h0 w
  -- the change to the adapted structure and the lift
  set g : ℂ → ℂ := fun a => coord e₁ (param e a)
  have hgd : ContDiffAt ℝ ∞ g (T (toC x)) :=
    (contDiffOn_change (IsManifold.subset_maximalAtlas he) (hC.subset_maximalAtlas he₁)).contDiffAt
      ((isOpen_inner e e₁).mem_nhds ⟨hz, hTt⟩)
  have hgI : ∀ w, fderiv ℝ g (T (toC x)) (pulledStructure f (T (toC x)) w) =
      Complex.I * fderiv ℝ g (T (toC x)) w :=
    fun w => M.data.fderiv_change_pulledStructure hv hreg hC he he₁ hz hTt w
  set z₁ := coord e₁ q with hz₁_def
  have hiff : ∀ r, r ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 2) X _ C ↔
      r ∈ (𝓡∂ 2).boundary X := fun r =>
    @BorderedRiemannSurface.IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  have hz₁ : 0 < z₁.im := (coord_im_nonneg e₁ q).lt_of_ne fun h0 => hqb ((hiff q).1
    ((@coord_im_eq_zero_iff X _ C hC.surface.toIsManifold e₁ he₁ q hqe₁).1 h0.symm))
  have hin : ∀ r ∈ Ω, r ∉ (𝓡∂ 2).boundary X → Φ r ∉ (𝓡∂ 2).boundary X' ∧
      v' (Φ r) = M.data.deform b r := fun r hrΩ hr =>
    ⟨fun h => hr ((hside r hrΩ).1 h), hvΦ r hrΩ fun h => hr (hv.subset_boundary h)⟩
  have hq₁ : param e₁ z₁ = q := param_coord e₁ hqe₁
  set Λ : ℂ → ℂ := fun a => coord e₂ (Φ (param e₁ a))
  have hΛ : DifferentiableAt ℂ Λ z₁ :=
    @IsStripMap.differentiableAt_lift X' _ _ _ _ v' Pm' Pp' X _ C hC.surface h'.isStripMap
      (M.data.deform b) hC.holomorphic Φ Ω hΩ hΦ hinj
      (fun r hrΩ hr => hin r hrΩ fun h => hr ((hiff r).2 h)) e₁ he₁ e₂ he₂ z₁ hz₁
      (coord_mem_half e₁ hqe₁).2 (by rw [hq₁]; exact hxΩ) (by rw [hq₁]; exact hqe₂)
  have hΛs : ContDiffAt ℝ ∞ Λ z₁ := by
    have hWo : IsOpen ({a : ℂ | 0 < a.im} ∩
        (ofComplex ⁻¹' e₁.target ∩ param e₁ ⁻¹' (Ω ∩ Φ ⁻¹' e₂.source))) :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((continuousOn_param e₁).isOpen_inter_preimage (isOpen_preimage_target e₁)
          (hΦ.isOpen_inter_preimage hΩ e₂.open_source))
    refine ((DifferentiableOn.contDiffOn (fun a ha => ?_) hWo).contDiffAt (hWo.mem_nhds
      ⟨hz₁, (coord_mem_half e₁ hqe₁).2, by
        simpa [hq₁] using And.intro hxΩ hqe₂⟩)).restrict_scalars ℝ
    exact (@IsStripMap.differentiableAt_lift X' _ _ _ _ v' Pm' Pp' X _ C hC.surface h'.isStripMap
      (M.data.deform b) hC.holomorphic Φ Ω hΩ hΦ hinj
      (fun r hrΩ hr => hin r hrΩ fun h => hr ((hiff r).2 h)) e₁ he₁ e₂ he₂ a ha.1
      ha.2.1 ha.2.2.1 ha.2.2.2).differentiableWithinAt
  set G : ℂ → ℂ := Λ ∘ g ∘ T
  have hgT : g (T (toC x)) = z₁ := by
    show coord e₁ (param e (coord e q)) = coord e₁ q
    rw [param_coord e hqe]
  have hTs : ContDiffAt ℝ ∞ T (toC x) := by
    have hWo : IsOpen (c₁.region ∩ openStrip ∩ c₁.invFun ⁻¹' e.source) :=
      (c₁.continuousOn_invFun.mono c₁.isOpen_inner.2).isOpen_inter_preimage c₁.isOpen_inner.1
        e.open_source
    refine ((DifferentiableOn.contDiffOn (fun a ha => ?_) hWo).contDiffAt
      (hWo.mem_nhds ⟨hw, hqe⟩)).restrict_scalars ℝ
    exact (c₁.differentiableAt_coord_symm he ha.1 ha.2).differentiableWithinAt
  have hgT' : ContDiffAt ℝ ∞ (g ∘ T) (toC x) := hgd.comp _ hTs
  have hG : ContDiffAt ℝ ∞ G (toC x) := ContDiffAt.comp (g := Λ) (f := g ∘ T) (toC x)
    (by rwa [Function.comp_apply, hgT]) hgT'
  have hTd : ∀ w, fderiv ℝ T (toC x) w = deriv T (toC x) * w := fun w => by
    rw [(hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  have hΛd : ∀ w, fderiv ℝ Λ z₁ w = deriv Λ z₁ * w := fun w => by
    rw [(hΛ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  have hGd : ∀ w, fderiv ℝ G (toC x) w =
      deriv Λ z₁ * fderiv ℝ g (T (toC x)) (deriv T (toC x) * w) := fun w => by
    show fderiv ℝ (Λ ∘ g ∘ T) (toC x) w = _
    rw [fderiv_comp _ (by rw [Function.comp_apply, hgT]; exact hΛs.differentiableAt (by simp))
        (hgT'.differentiableAt (by simp)),
      fderiv_comp _ (hgd.differentiableAt (by simp)) (hTs.differentiableAt (by simp)),
      Function.comp_apply, hgT]
    simp only [ContinuousLinearMap.comp_apply, hTd, hΛd]
  -- the curve in its own chart
  set z₂ := G (toC x) with hz₂_def
  have hz₂q : z₂ = coord e₂ (Φ q) := by
    show Λ (g (T (toC x))) = _
    rw [hgT]
    show coord e₂ (Φ (param e₁ (coord e₁ q))) = _
    rw [param_coord e₁ hqe₁]
  have hp₂ : param e₂ z₂ = Φ q := by rw [hz₂q, param_coord e₂ hqe₂]
  have hz₂ : 0 < z₂.im ∧ ofComplex z₂ ∈ e₂.target := by
    refine ⟨hz₂q ▸ (coord_im_nonneg e₂ _).lt_of_ne fun h0 =>
      (hin q hxΩ hqb).1 ((coord_im_eq_zero_iff he₂ hqe₂).1 h0.symm), ?_⟩
    rw [hz₂q]
    exact (coord_mem_half e₂ hqe₂).2
  obtain ⟨hs₂, -, heq₂⟩ := h'.holomorphic e₂ he₂
  set f₂ : ℝ × ℝ → H.Surface := fun a => (u' ∘ param e₂) (toC a) with hf₂
  set z := Complex.equivRealProdCLM z₂ with hz_def
  have hzC : toC z = z₂ := ContinuousLinearEquiv.symm_apply_apply _ _
  have hopen : IsOpen {a : ℂ | 0 < a.im ∧ ofComplex a ∈ e₂.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e₂)
  have hu₂ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u' ∘ param e₂) z₂ :=
    hs₂.contMDiffAt (hopen.mem_nhds hz₂)
  have hs : (M.data.deform b q).re ∈ Icc (0 : ℝ) 1 := by
    rw [← (hin q hxΩ hqb).2]
    exact h'.strip _ (fun h => (hin q hxΩ hqb).1 (h'.isStripMap.subset_boundary h))
  have hW : v' (param e₂ z₂) = M.data.deform b q := by rw [hp₂]; exact (hin q hxΩ hqb).2
  have hplane : fderiv ℝ (c ∘ f₂) z (1, 0) + CurveBootstrap.chartAlong c
      (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (fun _ => (M.data.deform b q).re)
      (z, c (f₂ z)) (fderiv ℝ (c ∘ f₂) z (0, 1)) = 0 := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u' ∘ param e₂) (toC z) := by
      rw [hzC]; exact hu₂.mdifferentiableAt (by simp)
    refine CurveBootstrap.planar_equation hK.1 hc
      (hmd.comp z toC.differentiableAt.mdifferentiableAt) (by
        show u' (param e₂ (toC z)) ∈ c.source
        rw [hzC, hp₂]; exact hmem) hs ?_
    have hdv : ∀ a, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f₂ z a =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u' ∘ param e₂) (toC z) (toC a) := fun a => by
      rw [show f₂ = (u' ∘ param e₂) ∘ toC from rfl,
        mfderiv_comp z hmd toC.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv]
      rfl
    have h01 : toC ((0 : ℝ), (1 : ℝ)) = Complex.I := by simp [Complex.ext_iff]
    have h10 : toC ((1 : ℝ), (0 : ℝ)) = 1 := by simp [Complex.ext_iff]
    have h3 := (hdv (0, 1)).trans (congrArg _ h01)
    have h4 := (hdv (1, 0)).trans (congrArg _ h10)
    have heq := heq₂ (toC z) (hzC ▸ hz₂)
    rw [← hW, ← hzC]
    exact h3.trans (heq.trans (congrArg _ h4.symm))
  have hUev : U =ᶠ[𝓝 x] (c ∘ f₂) ∘ (Complex.equivRealProdCLM ∘ G ∘ toC) := by
    have hGc : ∀ᶠ a in 𝓝 (toC x), Φ (c₁.invFun a) ∈ e₂.source ∧
        param e (T a) ∈ e₁.source ∧ param e (T a) = c₁.invFun a := by
      have hct := (c₁.continuousOn_invFun.mono c₁.isOpen_inner.2).continuousAt
        (c₁.isOpen_inner.1.mem_nhds hw)
      filter_upwards [hTev,
        (ContinuousAt.comp (g := Φ) (hΦ.continuousAt (hΩ.mem_nhds hxΩ)) hct).eventually
        (e₂.open_source.mem_nhds hqe₂), hct.eventually (e₁.open_source.mem_nhds hqe₁)]
        with a ha h2 h1
      exact ⟨h2, by rw [ha.2.2]; exact h1, ha.2.2⟩
    filter_upwards [toC.continuous.continuousAt.eventually hGc] with a ⟨h2, h1, h0⟩
    show c (u' (Φ (c₁.invFun (toC a)))) = c ((u' ∘ param e₂) (toC (Complex.equivRealProdCLM
      (Λ (g (T (toC a)))))))
    rw [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
    show _ = c (u' (param e₂ (coord e₂ (Φ (param e₁ (coord e₁ (param e (T (toC a)))))))))
    rw [param_coord e₁ h1, h0, param_coord e₂ h2]
  have hcf : ContDiffAt ℝ ∞ (c ∘ f₂) z := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f₂ z :=
      ContMDiffAt.comp (g := u' ∘ param e₂) z (by rwa [hzC]) toC.contDiff.contMDiff.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_source.mem_nhds (by
        show u' (param e₂ (toC z)) ∈ c.source
        rw [hzC, hp₂]; exact hmem))).comp z h1)
  have hin' : ContDiffAt ℝ ∞ (Complex.equivRealProdCLM ∘ G ∘ toC) x :=
    Complex.equivRealProdCLM.contDiff.contDiffAt.comp x (hG.comp x toC.contDiff.contDiffAt)
  have hUs : ContDiffAt ℝ ∞ U x :=
    (hcf.comp x hin').congr_of_eventuallyEq hUev
  refine ⟨hUs, fun w => ?_⟩
  have hUd : ∀ a, fderiv ℝ U x a = fderiv ℝ (c ∘ f₂) z
      (Complex.equivRealProdCLM (fderiv ℝ G (toC x) (toC a))) := fun a => by
    rw [hUev.fderiv_eq, fderiv_comp x (hcf.differentiableAt (by simp))
      (hin'.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    congr 1
    rw [fderiv_comp x Complex.equivRealProdCLM.differentiableAt
        ((hG.comp x toC.contDiff.contDiffAt).differentiableAt (by simp)),
      fderiv_comp x (hG.differentiableAt (by simp)) toC.differentiableAt,
      ContinuousLinearEquiv.fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have hUx : U x = c (f₂ z) := by
    show c (u' (Φ q)) = c (u' (param e₂ (toC z)))
    rw [hzC, hp₂]
  have hFx : F (toC x) = M.data.deform b q := by
    rw [← (M.chartPoint_mem hxs).2]
    exact M.model_coord b hqi
  have hsq : ∀ a, chartCoeff c (fun _ => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
      (F (toC x)).re) (0, U x) (chartCoeff c (fun _ =>
        (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F (toC x)).re) (0, U x) a) = -a :=
    chartCoeff_sq hc (c.map_source hmem) fun a => hK.1.1 _ (hFx ▸ hs) _ a
  have hlin := (deformed_equation_iff (S := Complex.I • ContinuousLinearMap.id ℝ ℂ)
    (M := (fderiv ℝ (c ∘ f₂) z).comp Complex.equivRealProdCLM.toContinuousLinearMap) hsq
    (fun a => by simp [← mul_assoc]) (by simp)).2 (by
      rw [deformedLead_of_standard _ (by simp)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im]
      rw [hUx, hFx]
      exact hplane)
  rw [hUd, hUd, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    hGd, hGd, hST, hgI, ← mul_assoc, mul_comm _ Complex.I, mul_assoc]
  simpa using hlin (deriv Λ z₁ * fderiv ℝ g (T (toC x)) (deriv T (toC x) * w))

include hends in
/-- **The equations of the model at a moved curve.**  At a family whose small readings in a chart
stand for the moved curve on the open part where the cut-off function is not zero, the equation for
the path of the curve vanishes there almost everywhere. -/
theorem ae_jetExpr_eq_zero_of_lift {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hE : E.Finite) (hb : b ∈ M.params) (η : Fin M.cover.size → TR.StripSections 1 p)
    (i : Fin M.cover.size)
    (hη : ∀ x ∈ M.weightPart i, chartPoint (M.cover.chart i) x ∈ Ω →
      let r := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
      ‖CR.rep r x‖ < M.radius ∧ M.point i (chartPoint (M.cover.chart i) x) (CR.rep r x) =
        u' (Φ (chartPoint (M.cover.chart i) x))) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      chartPoint (M.cover.chart i) x ∈ Ω →
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hre : ∀ q ∈ Ω, q ∉ Pm ∪ Pp → (M.data.deform b q).re ∈ Icc (0 : ℝ) 1 := fun q hqΩ hq => by
    rw [← hvΦ q hqΩ hq]
    exact h'.strip _ fun h => hq (h.imp (hends q hqΩ).1.1 (hends q hqΩ).2.1)
  let r := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
  let O := M.weightPart i ∩ chartPoint (M.cover.chart i) ⁻¹' Ω
  have hO : IsOpen O := ((M.cover.chart i).continuousOn_invFun.comp toC.continuous.continuousOn
    fun x hx => mem_target_of_mem_chartPart _ (M.of_mem_offEast hx.1).1)
    |>.isOpen_inter_preimage (M.isOpen_weightPart i) hΩ
  let K' : H.structuresSplitOver V := ⟨K, hK⟩
  have hKs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℂ) =>
      PathCoefficients.coefficients (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x₀ q.2)
      ((univ : Set ℝ) ×ˢ PathSpace.chartDomain ℂ x₀) := fun x₀ =>
    ((contDiffOn_coefficients_structure K') x₀).comp contDiffOn_snd fun _ h => h.2
  let M' := M.withFamily (J' := fun _ : ℝ => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) hKs
    isOpen_univ (mem_univ 0) fun _ _ => hK
  have hξ : ∀ x ∈ O, ‖CR.rep r x‖ < M.radius := fun x hx => (hη x hx.1 hx.2).1
  have hcut : ∀ x ∈ O, M.cutoff i x = 1 := fun x hx =>
    (M.cutoff_eq_one (M.of_mem_offEast hx.1.1).1 hx.1.2).1
  obtain ⟨-, hmem, gs, gt, hs, ht, hLp, hiff⟩ := M'.weak_equation_of_section
    (b := ((0 : ℝ), b)) ⟨mem_univ _, hb⟩ (i := i) r hO (inter_subset_left.trans inter_subset_left)
    hcut
    (fun x hx => hre _ hx.2
      (disjoint_left.1 (M.cover.disjoint_source i) (M.of_mem_offEast hx.1.1).2.1))
    hξ
  let c := M.cover.readingChart i
  let U := fun a => c (u' (Φ (chartPoint (M.cover.chart i) a)))
  have hval : ∀ x ∈ O, M.point i (chartPoint (M.cover.chart i) x) (CR.rep r x) =
      u' (Φ (chartPoint (M.cover.chart i) x)) := fun x hx => (hη x hx.1 hx.2).2
  have hmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    c.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  have hlift := fun x (hx : x ∈ O) => M.contDiffAt_lift_reading hv hK h' hreg hadapt hΩ hΦ hinj
    hside hvΦ hx.1.1 hx.2 hmax (by
      rw [← hval x hx]
      exact M.point_mem (M.of_mem_offEast hx.1.1).2.1 (hξ x hx))
  have hUs : ContDiffOn ℝ 1 U O := fun x hx =>
    ((hlift x hx).1.of_le (by simp)).contDiffWithinAt
  have hae : (fun x => M'.cover.readingChart i
      (M'.point i (chartPoint (M'.cover.chart i) x) (CR.rep r x))) =ᵐ[volume.restrict O] U :=
    (ae_restrict_mem hO.measurableSet).mono fun x hx => congrArg c (hval x hx)
  have h1 := ae_eq_fderiv_of_hasWeakPartial hO hUs (hs.congr hae EventuallyEq.rfl)
    fun S hS hSc => (hLp S hS hSc).1
  have h2 := ae_eq_fderiv_of_hasWeakPartial hO hUs (ht.congr hae EventuallyEq.rfl)
    fun S hS hSc => (hLp S hS hSc).2
  have hzero : ∀ᵐ x ∂volume.restrict O,
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x (b, CR.jet r x) = 0 := by
    filter_upwards [hiff, h1, h2, ae_restrict_mem hO.measurableSet,
      ae_mono (Measure.restrict_mono (fun x hx => (M.of_mem_offEast hx.1.1).1.1) le_rfl)
        (CR.rep_ae_eq r)] with x hx e1 e2 hxO hj
    obtain ⟨hxs, hqi, -⟩ := M.of_mem_offEast hxO.1.1
    rw [← M.jetExpr_withFamily_eq hK hKs hxs (hcut x hxO) b
      (by rw [mem_ball_zero_iff, hj]; exact hξ x hxO)]
    refine hx.1 ?_
    obtain ⟨hS, hq⟩ := pulledStructure_facts
      (f := chartModel M.data M.disc M.scale i b) (z := toC x)
      ((M.regular_chartModel hreg i _).imp_right fun h => h.self_of_nhds)
    have heq := (hlift x hxO).2
    have hFre : (chartModel M.data M.disc M.scale i b (toC x)).re ∈ Icc (0 : ℝ) 1 := by
      rw [← (M.chartPoint_mem hxs).2, M.model_coord b hqi]
      exact hre _ hxO.2 (disjoint_left.1 (M.cover.disjoint_source i) hqi)
    have hUx : c (M.point i (chartPoint (M.cover.chart i) x) (CR.rep r x)) = U x :=
      congrArg c (hval x hxO)
    have hA : ∀ a, chartCoeff c (fun _ => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
        (chartModel M.data M.disc M.scale i b (toC x)).re) (0, U x)
        (chartCoeff c (fun _ => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
        (chartModel M.data M.disc M.scale i b (toC x)).re) (0, U x) a) = -a :=
      chartCoeff_sq hmax (hUx ▸ hmem x hxO) fun a => hK.1.1 _ hFre _ a
    have key := (deformed_equation_iff
      (M := (fderiv ℝ U x).comp Complex.equivRealProdCLM.toContinuousLinearMap) hA hS hq.ne').1 heq
    rw [e1, e2, show M'.cover.readingChart i (M'.point i (chartPoint (M'.cover.chart i) x)
      (CR.rep r x)) = U x from hUx]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im] at key
    exact key
  -- the edges and the punctures are null
  have hnull : ∀ᵐ x ∂volume.restrict strip,
      x ∉ Complex.equivRealProdCLM '' ((M.cover.chart i).toFun '' E) :=
    ae_restrict_of_ae
      (((hE.image _).image _).countable.ae_notMem volume)
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hO.measurableSet).1 hzero),
    ae_restrict_mem_interior, hnull] with x hx hxi hxE hxt hψ hxΩ
  refine hx ⟨⟨⟨⟨hxi, ((M.cover.chart i).target_eq.subset hxt).1⟩, fun hqE => hxE ?_⟩, hψ⟩, hxΩ⟩
  exact ⟨_, ⟨_, hqE, rfl⟩, by
    show Complex.equivRealProdCLM ((M.cover.chart i).toFun ((M.cover.chart i).invFun (toC x))) = x
    rw [(M.cover.chart i).right_inv' hxt, ContinuousLinearEquiv.apply_symm_apply]⟩

end CurveModel

end BorderedFloer.Strips
