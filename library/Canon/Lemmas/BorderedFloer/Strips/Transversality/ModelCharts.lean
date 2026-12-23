/-
The equation of a model at the curve and its derivative in a direction, on the surface.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakEquation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.InteriorCharts
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCovariance
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart

/-!
# A model at its curve

Let a differentiable reading stand, in a chart of a model, for the surface projection of a simple
curve.  The fibre derivative carries the equation of the reading to the expression `dU + j dU` of
the curve in the reading chart.  So the equation vanishes at the structure of the curve, and its
derivative in a direction `Y` of perturbation is carried to `Y J - J Y` on the derivative of the
curve along the strip.

## Main results

* `BorderedFloer.Strips.CurveModel.fderiv_fibre_jetExpr`: the equation on the surface.
* `BorderedFloer.Strips.CurveModel.ae_jetExpr_eq_zero`: the curve is a zero.
* `BorderedFloer.Strips.CurveModel.ae_directionExpr_eq`: the derivative in a direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface
open Complex (I)

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The derivative of a function of a point of the plane along the two axes. -/
private theorem toC_axes : toC ((1, 0) : ℝ × ℝ) = 1 ∧ toC ((0, 1) : ℝ × ℝ) = I := by
  constructor <;> simp [Complex.equivRealProdCLM_symm_apply]

/-- The coefficient of a structure in a chart carries the image of a vector to that of its
image. -/
theorem chartCoeff_mfderiv {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {a : S} (ha : a ∈ φ.source)
    (A : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (z : ℝ × ℝ) (X : ℂ) :
    chartCoeff φ (fun _ => A) (z, φ a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a X) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a (A a X) := by
  have hd : φ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a X) : ℂ) = X :=
    DFunLike.congr_fun (hd.symm_comp_deriv ha) X
  have hmove : ∀ p, p = a → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p (A p X) : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a (A a X) := by
    rintro p rfl
    rfl
  exact (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (φ a))
    (A (φ.symm (φ a)) w) : ℂ)) h1).trans (hmove _ (φ.left_inv ha))

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A point of a chart inside the strip is no puncture at east infinity. -/
theorem mem_weightPart (hE : E ⊆ (𝓡∂ 2).boundary X) {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxi : x ∈ interior strip) (hxt : toC x ∈ (M.cover.chart i).target)
    (hψ : M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0) : x ∈ M.weightPart i := by
  refine ⟨⟨⟨hxi, ((M.cover.chart i).target_eq.subset hxt).1⟩, fun hq => ?_⟩, hψ⟩
  refine ((M.cover.chart i).symm_mem_boundary_iff hxt).1 (hE hq) ?_
  simpa [StripCover.openStrip, complexStrip, Complex.equivRealProdCLM_symm_apply] using
    mem_interior_strip_iff.1 hxi

omit [CompactSpace X] in
/-- The derivative of the point of a reading that stands for the curve. -/
private theorem fderiv_fibre_curve (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    {i : Fin M.cover.size} {ξ : ℝ × ℝ → Fin 1 → ℂ} {x : ℝ × ℝ} (hx : x ∈ M.weightPart i)
    (hξ : DifferentiableAt ℝ ξ x) (hball : ‖ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (ξ y) =
      u (chartPoint (M.cover.chart i) y)) (e : ℝ × ℝ) :
    fderiv ℝ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) (x, ξ x)
        (e, fderiv ℝ ξ x e) =
      scalarEquiv.symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i)
        (u (chartPoint (M.cover.chart i) x))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) (toC e)) : ℂ) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let b := M.cover.readingChart i
  let π := (M.cover.chart i).invFun
  have hcv := h.isSurfaceCurveOn_stripChart hJ (M.cover.chart i)
  have hz : toC x ∈ (M.cover.chart i).region ∩ StripCover.openStrip :=
    ⟨hx.1.1.2, by
      simpa [StripCover.openStrip, complexStrip, Complex.equivRealProdCLM_symm_apply] using
      mem_interior_strip_iff.1 hx.1.1.1⟩
  have hΦ : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) (x, ξ x) :=
    ((M.fibre_facts i).1.contDiffAt (((M.isOpen_offEast i).prod isOpen_ball).mem_nhds
      ⟨hx.1, mem_ball_zero_iff.2 hball⟩)).differentiableAt (by simp)
  have h1 := (hΦ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt)).fderiv
  have hev : (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) ∘ (fun y => (id y, ξ y))
      =ᶠ[𝓝 x] fun y => scalarEquiv.symm (((b : H.Surface → ℂ) ∘ (u ∘ π)) (toC y)) := by
    filter_upwards [(M.isOpen_weightPart i).mem_nhds hx] with y hy
    simp only [Function.comp_apply, fibre, id_eq, hcurve y hy]
    rfl
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ π) (toC x) :=
    ((hcv.smooth _ hz).contMDiffAt (hcv.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hq : u (π (toC x)) ∈ b.source :=
    M.cover.mapsTo_readingChart i (M.cover.mem_nbhd (M.of_mem_offEast hx.1).2.1)
  have hbd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (u (π (toC x))) :=
    ((M.cover.contMDiffOn_readingChart i).1.contMDiffAt
      (b.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hbg : DifferentiableAt ℝ ((b : H.Surface → ℂ) ∘ (u ∘ π)) (toC x) :=
    mdifferentiableAt_iff_differentiableAt.1 (hbd.comp (toC x) hgd)
  have h2 := (scalarEquiv.symm.hasFDerivAt.comp x
    (hbg.hasFDerivAt.comp x toC.hasFDerivAt)).fderiv
  have h3 := DFunLike.congr_fun (h1.symm.trans (hev.fderiv_eq.trans h2)) e
  refine Eq.trans ?_ (h3.trans (congrArg scalarEquiv.symm ?_))
  · simp
  · simp only [← mfderiv_eq_fderiv, mfderiv_comp (toC x) hbd hgd]
    rfl

omit [CompactSpace X] in
/-- **The equation on the surface.**  Where a reading stands for the curve, the fibre derivative
carries the equation at a structure `J c` to that of the curve for `J c`, read in the chart. -/
theorem fderiv_fibre_jetExpr (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    {i : Fin M.cover.size} {ξ : ℝ × ℝ → Fin 1 → ℂ} {x : ℝ × ℝ} (hx : x ∈ M.weightPart i)
    (hξ : DifferentiableAt ℝ ξ x) (hball : ‖ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (ξ y) =
      u (chartPoint (M.cover.chart i) y)) {c : P} (hc : c ∈ U₀) :
    let q := chartPoint (M.cover.chart i) x
    let du : ℂ → ℂ := fun w =>
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) w
    let db : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q)
    fderiv ℝ (M.fibre i x) (ξ x) (TR.jetExpr (M.lead i) (M.zero i) x
        ((c, 0), (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)))) =
      scalarEquiv.symm (db (du 1) + db (J c (v q).re (u q) (du I))) := by
  intro q du db
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let b := M.cover.readingChart i
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hx.1
  have hdom : ((c, 0) : P × M.data.Parameter) ∈ M.domain := ⟨hc, M.isOpen_params.2.2.2⟩
  have hre : (M.data.deform (0 : M.data.Parameter) q).re ∈ Icc (0 : ℝ) 1 := by
    rw [DeformationData.deform_zero]
    exact h.strip q (disjoint_left.1 (M.cover.disjoint_source i) hq)
  obtain ⟨hl, hz⟩ := M.lead_zero_eq (z := ((c, 0), ξ x)) hx.1 (M.cutoff_eq_one hxs hx.2).1 hdom
    hre (mem_ball_zero_iff.2 hball)
  let jl := equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
  let a : TR.Jet 1 := (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))
  have hexpr : TR.jetExpr (M.lead i) (M.zero i) x ((c, 0), a) =
      TR.jetExpr (pullLead (M.fibre i) jl) (pullZero (M.offEast i) (M.fibre i) jl) x
        ((c, 0), a) := by
    simp only [TR.jetExpr, jl, a, hl, hz]
  have key := fderiv_jetExpr (M.isOpen_offEast i) isOpen_ball (M.fibre_facts i).1
    (fun y hy w hw => ((M.fibre_facts i).2 y hy w hw).1) jl hx.1 (j := a)
    (mem_ball_zero_iff.2 hball) ((c, 0) : P × M.data.Parameter)
  rw [show TR.jetExpr (M.lead i) (M.zero i) x ((c, 0), (ξ x, fderiv ℝ ξ x (1, 0),
    fderiv ℝ ξ x (0, 1))) = _ from hexpr]
  refine key.symm.trans ?_
  simp only [a, M.fderiv_fibre_curve hJ h hx hξ hball hcurve, toC_axes]
  have hval : scalarEquiv (M.fibre i x (ξ x)) = b (u q) := by
    rw [M.scalarEquiv_fibre, hcurve x hx]
  have hhol : wirtingerBar (chartModel M.data M.disc M.scale i (0 : M.data.Parameter)) (toC x) =
      0 := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    exacts [(M.flat_data i hi).holomorphic x hxs, (M.east_data i hi).holomorphic x hxs]
  have hmod : chartModel M.data M.disc M.scale i (0 : M.data.Parameter) (toC x) = v q := by
    rw [← (M.chartPoint_mem hxs).2, M.model_coord (0 : M.data.Parameter) hq,
      DeformationData.deform_zero]
  show _ + deformedCoeff b (J c) (chartModel M.data M.disc M.scale i) x
    (0, M.fibre i x (ξ x)) _ = _
  rw [deformedCoeff_of_holomorphic b (J c) hhol, hmod]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hval]
  refine (map_add scalarEquiv.symm _ _).symm.trans
    (congrArg scalarEquiv.symm (congrArg (db (du 1) + ·) ?_))
  exact chartCoeff_mfderiv
    (b.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2)
    (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hq)) (J c (v q).re) 0 (du I)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The jet of a section that is of class `C¹` is classical at almost all points under a chart. -/
private theorem ae_jet_classical {ξ : TR.StripSections 1 p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) strip) (i : Fin M.cover.size) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart i → DifferentiableAt ℝ (CR.rep ξ) x ∧
      CR.jet ξ x =
        (CR.rep ξ x, fderiv ℝ (CR.rep ξ) x (1, 0), fderiv ℝ (CR.rep ξ) x (0, 1)) := by
  filter_upwards [TR.jet_ae_eq_fderiv (hξ.mono TR.openStrip_subset_strip)] with x hx hxw
  exact ⟨(hξ.contDiffAt (mem_interior_iff_mem_nhds.1 hxw.1.1.1)).differentiableAt one_ne_zero,
    hx⟩

omit [CompactSpace X] in
/-- **The curve is a zero.**  At the structure of the curve the equation of a reading that stands
for it vanishes almost everywhere where the cut-off function of the chart is not zero. -/
theorem ae_jetExpr_eq_zero (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    (hJp : J p₀ = Js) {i : Fin M.cover.size} {ξ : TR.StripSections 1 p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) strip) (hball : ∀ x, ‖CR.rep ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (CR.rep ξ y) =
      u (chartPoint (M.cover.chart i) y)) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart i →
      TR.jetExpr (M.lead i) (M.zero i) x (M.base, CR.jet ξ x) = 0 := by
  filter_upwards [M.ae_jet_classical hξ i] with x hx hxw
  obtain ⟨hd, hjet⟩ := hx hxw
  have key := M.fderiv_fibre_jetExpr hJ h hxw hd (hball x) hcurve M.isOpen_params.2.1
  obtain ⟨e, he⟩ := ((M.fibre_facts i).2 x hxw.1 _ (mem_ball_zero_iff.2 (hball x))).1
  refine (map_eq_zero_iff (fderiv ℝ (M.fibre i x) (CR.rep ξ x))
    (he ▸ e.injective)).1 ?_
  rw [hjet, base]
  refine key.trans ?_
  have hcv := h.isSurfaceCurveOn_stripChart hJ (M.cover.chart i)
  have hz : toC x ∈ (M.cover.chart i).region ∩ StripCover.openStrip :=
    ⟨hxw.1.1.2, by
      simpa [StripCover.openStrip, complexStrip, Complex.equivRealProdCLM_symm_apply] using
      mem_interior_strip_iff.1 hxw.1.1.1⟩
  let q := chartPoint (M.cover.chart i) x
  let T : ℂ →L[ℝ] ℂ := Js (v q).re (u q)
  let d1 : ℂ :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) (1 : ℂ)
  have heq : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) I : ℂ) = T d1 :=
    hcv.equation _ hz
  have hsq : T (T d1) = -d1 :=
    hJ.1.1 _ (h.strip q (disjoint_left.1 (M.cover.disjoint_source i)
      (M.of_mem_offEast hxw.1).2.1)) (u q) d1
  refine (map_eq_zero_iff _ scalarEquiv.symm.injective).2 ?_
  refine (map_add _ _ _).symm.trans ((congrArg _ ?_).trans (map_zero _))
  let T₀ : ℂ →L[ℝ] ℂ := J p₀ (v q).re (u q)
  have hT : T₀ = T := by simp only [T₀, T, hJp]; rfl
  show d1 + T₀ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
    (u ∘ (M.cover.chart i).invFun) (toC x) I) = 0
  rw [hT]
  exact (congrArg (fun w : ℂ => d1 + T w) heq).trans (by rw [hsq, add_neg_cancel])

omit [CompactSpace X] in
/-- **The derivative in a direction.**  Where a reading stands for the curve the fibre derivative
carries the derivative in a direction `Y` to `Y K - K Y` on the derivative of the curve along the
strip, read in the chart. -/
theorem ae_directionExpr_eq (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    (K : H.structuresSplitOver V) (hK : K.1 = J p₀) (Y : DirectionOf H V)
    {i : Fin M.cover.size} {ξ : TR.StripSections 1 p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) strip) (hball : ∀ x, ‖CR.rep ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (CR.rep ξ y) =
      u (chartPoint (M.cover.chart i) y)) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart i →
      let q := chartPoint (M.cover.chart i) x
      let dI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) I
      fderiv ℝ (M.fibre i x) (CR.rep ξ x)
          (M.directionExpr Y K i x (0, CR.jet ξ x)) =
        scalarEquiv.symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q)
          (Y.1 (v q).re (u q) (K.1 (v q).re (u q) dI) -
            K.1 (v q).re (u q) (Y.1 (v q).re (u q) dI)) : ℂ) := by
  filter_upwards [M.ae_jet_classical hξ i, ae_restrict_mem CR.measurableSet_strip]
    with x hx hxs hxw
  intro q dI
  obtain ⟨hd, hjet⟩ := hx hxw
  obtain ⟨hU, h0, hK0, -, hsm, -, -⟩ := directionFamily_spec K ![Y]
  let M' := M.withFamily (J' := fun e => (directionFamily K ![Y] e).1) hsm hU h0
    fun e _ => (directionFamily K ![Y] e).2
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let D := fderiv ℝ (M.fibre i x) (CR.rep ξ x)
  let db : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q)
  let d1 : ℂ :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) (1 : ℂ)
  have hs : (v q).re ∈ Icc (0 : ℝ) 1 :=
    h.strip q (disjoint_left.1 (M.cover.disjoint_source i) (M.of_mem_offEast hxw.1).2.1)
  -- the two derivatives of the equation of the family along the direction
  have h1 := M.hasDerivAt_jetExpr_direction K ![Y] e₁ i hxs
    (q := ((0 : M.data.Parameter), CR.jet ξ x)) M.isOpen_params.2.2.2
  have h2 := D.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hev : (fun t : ℝ => D (TR.jetExpr (M.pathLead (directionFamily K ![Y] (t • e₁)).1 i)
        (M.pathZero (directionFamily K ![Y] (t • e₁)).1 i) x (0, CR.jet ξ x))) =ᶠ[𝓝 0]
      fun t => scalarEquiv.symm (db d1 +
        db ((directionFamily K ![Y] (t • e₁)).1 (v q).re (u q) dI)) := by
    filter_upwards [(continuous_id.smul continuous_const).continuousAt.eventually_mem
      (hU.mem_nhds (show (0 : ℝ) • e₁ ∈ directionDomain K ![Y] by rwa [zero_smul]))] with t ht
    refine Eq.trans ?_ (M'.fderiv_fibre_jetExpr hJ h hxw hd (hball x) hcurve ht)
    refine congrArg D ?_
    rw [← hjet]
    show _ = _ + M'.lead i x ((t • e₁, 0), (CR.jet ξ x).1) (CR.jet ξ x).2.2 +
      M'.zero i x ((t • e₁, 0), (CR.jet ξ x).1)
    rw [(M.withFamily_coeff K hK Y i).1, (M.withFamily_coeff K hK Y i).2]
    rfl
  let Λ : (ℂ →L[ℝ] ℂ) →L[ℝ] (Fin 1 → ℂ) := scalarEquiv.symm.toContinuousLinearMap.comp
    (db.comp (ContinuousLinearMap.apply ℝ ℂ dI))
  have h3 : HasDerivAt (fun t : ℝ => scalarEquiv.symm (db d1) +
      Λ ((directionFamily K ![Y] (t • e₁)).1 (v q).re (u q))) _ 0 :=
    (Λ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_directionFamily K ![Y] e₁ hs (u q))).const_add _
  have h4 := (h2.congr_of_eventuallyEq hev.symm).unique
    (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => map_add scalarEquiv.symm _ _))
  refine Eq.trans (congrArg D ?_) (h4.trans ?_)
  · simp [directionExpr, e₁]
  · simp only [Fin.sum_univ_one, e₁, PiLp.single_apply, if_pos, one_smul, Matrix.cons_val_zero,
      commutatorPath]
    refine congrArg scalarEquiv.symm (congrArg db ?_)
    exact DFunLike.congr_fun (add_sub_cancel_left (G := ℂ →L[ℝ] ℂ) _ _) dI

end CurveModel

end BorderedFloer.Strips
