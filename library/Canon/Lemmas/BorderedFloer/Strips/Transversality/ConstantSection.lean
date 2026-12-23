/-
Sections of a model along a component that covers the strip once.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ConstantFrame
import Canon.Lemmas.BorderedFloer.Strips.Transversality.TrivialSurjectivity

/-!
# Sections along a strip component

Let a closed and open part of the source be carried one to one onto the closed strip by the
projection.  Under each chart the coordinate of the strip is then a holomorphic function of that
of the chart, with bounded derivative where the cut-off function is not zero, and functions of the
strip composed with it are bounded in `L^p`.  A smooth map of the strip with compact support,
imaginary on the left edge and real on the right one, gives through the frames of the part a
section of the surface.

## Main definitions

* `BorderedFloer.Strips.CurveModel.componentCoord`: the coordinate of the strip.
* `BorderedFloer.Strips.CurveModel.componentSection`: the family of a map of the strip.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_componentChange`: the change of coordinates.
* `BorderedFloer.Strips.CurveModel.exists_componentCoord_bound`: its bounds.
* `BorderedFloer.Strips.CurveModel.exists_section_component`: the sections.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A smooth map that vanishes outside a compact set decays exponentially with its differential
and is smooth decaying. -/
private theorem decay_of_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f strip) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h0 : ∀ x ∉ K, f x = 0) :
    IsSmoothDecaying f ∧ ∃ C : ℝ, ∀ x ∈ strip, ‖f x‖ ≤ C * Real.exp (-1 * |x.2|) ∧
      ‖fderivWithin ℝ f strip x‖ ≤ C * Real.exp (-1 * |x.2|) := by
  have hd0 : ∀ x ∉ K, fderivWithin ℝ f strip x = 0 := fun x hx => by
    rw [Filter.EventuallyEq.fderivWithin_eq (f := fun _ => (0 : F))
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) h0)) (h0 x hx)]
    simp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hfar : ∀ x : ℝ × ℝ, R < |x.2| → x ∉ K := fun x hx hxK => by
    have := mem_closedBall_zero_iff.1 (hR hxK)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact absurd ((le_max_right _ _).trans this) (not_le.2 hx)
  have hcl : IsClosed (strip : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_univ
  have hc : IsCompact (K ∩ strip) := hK.inter_right hcl
  obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono inter_subset_right)
  obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).mono inter_subset_right)
  refine ⟨⟨hf, fun ε hε => ⟨R + 1, fun x hx hT => ?_⟩⟩,
    max (max C₁ C₂) 0 * Real.exp |R|, fun x hx => ?_⟩
  · have hxK := hfar x (by linarith)
    rw [h0 x hxK, hd0 x hxK]
    simp [hε.le]
  have hnn : 0 ≤ max (max C₁ C₂) 0 := le_max_right _ _
  by_cases hxK : x ∈ K
  · have h2 : |x.2| ≤ |R| := (not_lt.1 fun h => hfar x h hxK).trans (le_abs_self R)
    have hexp : (1 : ℝ) ≤ Real.exp |R| * Real.exp (-1 * |x.2|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hle : max (max C₁ C₂) 0 ≤ max (max C₁ C₂) 0 * Real.exp |R| * Real.exp (-1 * |x.2|) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right hnn hexp
    exact ⟨((hC₁ x ⟨hxK, hx⟩).trans ((le_max_left C₁ C₂).trans (le_max_left _ 0))).trans hle,
      ((hC₂ x ⟨hxK, hx⟩).trans ((le_max_right C₁ C₂).trans (le_max_left _ 0))).trans hle⟩
  · rw [h0 x hxK, hd0 x hxK]
    simp only [norm_zero]
    exact ⟨by positivity, by positivity⟩

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The coordinate of the strip of the point of a coordinate of a chart. -/
def componentCoord (l : Fin M.cover.size) (x : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (v (chartPoint (M.cover.chart l) x))

/-- The derivative of the projection in the coordinate of a chart. -/
def componentSpeed (l : Fin M.cover.size) (x : ℝ × ℝ) : ℂ :=
  deriv (v ∘ (M.cover.chart l).invFun) (toC x)

variable [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp) {S : Set X}
  (hS : IsClopen S) (hSv : BijOn v (S \ (Pm ∪ Pp)) closedStrip)

include hv hS hSv in
/-- **The change of coordinates.**  Over the part the coordinate of the strip is a holomorphic
change of the coordinate of a chart that keeps the strip, and it is the identity or the part of
the chart where the cut-off function is not zero lies in a compact set over the part. -/
theorem exists_componentChange (l : Fin M.cover.size) :
    ∃ T : OpenPartialHomeomorph ℂ ℂ, DifferentiableOn ℂ T T.source ∧
      DifferentiableOn ℂ T.symm T.target ∧
      MapsTo (holoMap T) (toC ⁻¹' T.source ∩ strip) strip ∧
      (∀ x ∈ M.componentDomain S l,
        toC x ∈ T.source ∧ holoMap T x = M.componentCoord l x) ∧
      (EqOn T id T.source ∨ ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ M.componentDomain S l ∧
        M.componentSet S l ⊆ K) := by
  have hne : (S \ (Pm ∪ Pp)).Nonempty := by
    obtain ⟨q, hq, -⟩ := hSv.surjOn (show (0 : ℂ) ∈ closedStrip by simp [closedStrip])
    exact ⟨q, hq⟩
  obtain ⟨c₀, hc₀s, -, hc₀e⟩ := hv.exists_chart hne (hS.isOpen.sdiff hv.finite.isClosed)
    disjoint_sdiff_left hSv.injOn isOpen_univ (by rw [univ_inter]; exact hSv.image_eq)
  set c := M.cover.chart l
  obtain ⟨T, hT, hT', hsrc, hval, hmem, hid⟩ := c.exists_change c₀
  have hcl : ∀ x : ℝ × ℝ, x ∈ strip ↔ toC x ∈ closedStrip := fun x => by
    simp [strip, closedStrip, Complex.equivRealProdCLM_symm_apply]
  refine ⟨T, hT, hT', fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [hcl, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact (hmem _ hx.1).2.2 ((hcl x).1 hx.2)
  · obtain ⟨hq, hco⟩ := M.chartPoint_mem hx.1
    have hq₀ : chartPoint c x ∈ c₀.source :=
      hc₀s ▸ ⟨hx.2, fun hp => disjoint_left.1 (M.cover.disjoint_source l) hq hp⟩
    have hs : toC x ∈ T.source ∩ closedStrip := hsrc.symm.subset ⟨_, ⟨hq, hq₀⟩, hco⟩
    refine ⟨hs.1, ?_⟩
    rw [holoMap, componentCoord]
    refine congrArg _ ?_
    rw [← hc₀e (hc₀s ▸ hq₀ : chartPoint c x ∈ S \ (Pm ∪ Pp)), ← hco]
    exact hval _ ⟨hq, hq₀⟩
  by_cases hd : Disjoint (M.cover.nbhd l) (Pm ∪ Pp)
  · refine .inr ⟨Complex.equivRealProdCLM '' (c.toFun ''
      ((tsupport (M.cover.psi l) ∩ S) ∩ c.source)), ?_, ?_, fun x hx => ?_⟩
    · refine (Metric.isCompact_of_isClosed_isBounded (M.cover.isClosed_image hv l
        ((isClosed_tsupport _).inter hS.isClosed) fun q hq => M.cover.psi_subset l hq.1)
        ((M.cover.region_bounded l hd).subset ?_)).image Complex.equivRealProdCLM.continuous
      rintro _ ⟨q, hq, rfl⟩
      exact (c.mem_region hq.2).1
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨M.coord_mem hq.2, by rw [M.chartPoint_coord hq.2]; exact hq.1.2⟩
    · obtain ⟨hq, hco⟩ := M.chartPoint_mem hx.1.1
      exact ⟨toC x, ⟨_, ⟨⟨subset_tsupport _ hx.2, hx.1.2⟩, hq⟩, hco⟩, by simp⟩
  refine .inl (hid (c.kind.resolve_right fun hsub => ?_) fun q hq => hc₀e (hc₀s ▸ hq))
  obtain ⟨q, hql, hq⟩ := not_disjoint_iff.1 hd
  rcases hq with hq | hq
  · obtain ⟨R, hR⟩ := M.cover.region_bot l ⟨q, hql, hq⟩
    have hmem : ((R - 1 : ℝ) : ℂ) * Complex.I ∈ c.region := by
      rw [hR]
      simp
    simpa [StripCover.openStrip] using hsub hmem
  · obtain ⟨R, hR⟩ := M.cover.region_top l ⟨q, hql, hq⟩
    have hmem : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ c.region := by
      rw [hR]
      simp
    simpa [StripCover.openStrip] using hsub hmem

include hv hS hSv in
/-- Inside the strip the change of coordinates has the derivative of the projection. -/
theorem hasDerivAt_componentChange (l : Fin M.cover.size) {x : ℝ × ℝ}
    (hx : x ∈ M.componentDomain S l) (hxi : x ∈ interior strip) :
    ContDiffAt ℝ ∞ (M.componentCoord l) x ∧
      HasFDerivAt (M.componentCoord l) (planeMul (M.componentSpeed l x)) x := by
  obtain ⟨T, hT, -, -, hcoord, -⟩ := M.exists_componentChange hv hS hSv l
  obtain ⟨hxs, -⟩ := hcoord x hx
  have hTd : HasDerivAt T (deriv T (toC x)) (toC x) :=
    ((hT _ hxs).differentiableAt (T.open_source.mem_nhds hxs)).hasDerivAt
  have hO : IsOpen ((interior strip ∩ chartPart (M.cover.chart l)) ∩
      chartPoint (M.cover.chart l) ⁻¹' S) :=
    ((M.cover.chart l).continuousOn_invFun.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn
      fun y hy => M.mem_target ⟨interior_subset hy.1, hy.2⟩).isOpen_inter_preimage
      (isOpen_interior.inter
        ((M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous))
      hS.isOpen
  have hev : M.componentCoord l =ᶠ[𝓝 x] holoMap T := by
    filter_upwards [hO.mem_nhds ⟨⟨hxi, hx.1.2⟩, hx.2⟩] with y hy
    exact (hcoord y ⟨⟨interior_subset hy.1.1, hy.1.2⟩, hy.2⟩).2.symm
  have hev' : v ∘ (M.cover.chart l).invFun =ᶠ[𝓝 (toC x)] T := by
    have hev2 : ∀ᶠ z in 𝓝 (toC x),
        M.componentCoord l (Complex.equivRealProdCLM z) = holoMap T (Complex.equivRealProdCLM z) :=
      (Complex.equivRealProdCLM.continuous.continuousAt.tendsto).eventually
        (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev)
    filter_upwards [hev2] with z hz
    simp only [componentCoord, holoMap, chartPoint, ContinuousLinearEquiv.symm_apply_apply] at hz
    simpa using Complex.equivRealProdCLM.injective hz
  refine ⟨?_, ?_⟩
  · have hTc : ContDiffAt ℝ ∞ T (toC x) :=
      ((hT.contDiffOn T.open_source).contDiffAt (T.open_source.mem_nhds hxs)).restrict_scalars ℝ
    exact (Complex.equivRealProdCLM.contDiff.contDiffAt.comp x
      (hTc.comp x Complex.equivRealProdCLM.symm.contDiff.contDiffAt)).congr_of_eventuallyEq hev
  · rw [componentSpeed, hev'.deriv_eq]
    exact (hasFDerivAt_holoMap hTd).congr_of_eventuallyEq hev

include hv hS hSv in
/-- Inside the strip the derivative of the projection over the part does not vanish. -/
theorem componentSpeed_ne_zero (l : Fin M.cover.size) {x : ℝ × ℝ}
    (hx : x ∈ M.componentDomain S l) (hxi : x ∈ interior strip) : M.componentSpeed l x ≠ 0 := by
  obtain ⟨T, hT, hT', -, hcoord, -⟩ := M.exists_componentChange hv hS hSv l
  obtain ⟨hxs, -⟩ := hcoord x hx
  intro h0
  have hTd : HasDerivAt T (deriv T (toC x)) (toC x) :=
    ((hT _ hxs).differentiableAt (T.open_source.mem_nhds hxs)).hasDerivAt
  have hO : IsOpen ((interior strip ∩ chartPart (M.cover.chart l)) ∩
      chartPoint (M.cover.chart l) ⁻¹' S) :=
    ((M.cover.chart l).continuousOn_invFun.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn
      fun y hy => M.mem_target ⟨interior_subset hy.1, hy.2⟩).isOpen_inter_preimage
      (isOpen_interior.inter
        ((M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous))
      hS.isOpen
  have h1 : planeMul (M.componentSpeed l x) = planeMul (deriv T (toC x)) :=
    (M.hasDerivAt_componentChange hv hS hSv l hx hxi).2.unique
      ((hasFDerivAt_holoMap hTd).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hO.mem_nhds ⟨⟨hxi, hx.1.2⟩, hx.2⟩) fun y hy =>
          (hcoord y ⟨⟨interior_subset hy.1.1, hy.1.2⟩, hy.2⟩).2.symm))
  have hd0 : deriv T (toC x) = 0 := by
    have h2 := DFunLike.congr_fun h1 (1, 0)
    simpa [planeMul_apply, h0, Complex.ext_iff, eq_comm] using h2
  have h3 := ((hT' _ (T.map_source hxs)).differentiableAt
    (T.open_target.mem_nhds (T.map_source hxs))).hasDerivAt.comp (toC x) hTd
  have h4 := h3.unique ((hasDerivAt_id (toC x)).congr_of_eventuallyEq
    (eventually_of_mem (T.open_source.mem_nhds hxs) fun z hz => T.left_inv hz))
  simp [hd0] at h4

include hv hS hSv in
/-- **The bounds.**  Where the cut-off function is not zero the derivative is bounded and functions
of the strip composed with the coordinate are bounded in `L^p`. -/
theorem exists_componentCoord_bound {p : ℝ≥0∞} (hp' : p ≠ ⊤) (l : Fin M.cover.size) :
    ∃ C : ℝ≥0, (∀ x ∈ M.componentSet S l, x ∈ interior strip → ‖M.componentSpeed l x‖ ≤ C) ∧
      ∀ f : ℝ × ℝ → ℂ, AEStronglyMeasurable f (volume.restrict strip) →
        eLpNorm ((M.componentSet S l).indicator (f ∘ M.componentCoord l)) p
          (volume.restrict strip) ≤ C * eLpNorm f p (volume.restrict strip) := by
  obtain ⟨T, hT, hT', hmaps, hcoord, halt⟩ := M.exists_componentChange hv hS hSv l
  have hspeed : ∀ x ∈ M.componentSet S l, x ∈ interior strip →
      M.componentSpeed l x = deriv T (toC x) := fun x hx hxi => by
    have hTd : HasDerivAt T (deriv T (toC x)) (toC x) :=
      ((hT _ (hcoord x hx.1).1).differentiableAt
        (T.open_source.mem_nhds (hcoord x hx.1).1)).hasDerivAt
    have h1 := (M.hasDerivAt_componentChange hv hS hSv l hx.1 hxi).2
    have hO : IsOpen ((interior strip ∩ chartPart (M.cover.chart l)) ∩
        chartPoint (M.cover.chart l) ⁻¹' S) :=
      ((M.cover.chart l).continuousOn_invFun.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn
        fun y hy => M.mem_target ⟨interior_subset hy.1, hy.2⟩).isOpen_inter_preimage
        (isOpen_interior.inter
          ((M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous))
        hS.isOpen
    have h2 : planeMul (M.componentSpeed l x) = planeMul (deriv T (toC x)) :=
      h1.unique ((hasFDerivAt_holoMap hTd).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hO.mem_nhds ⟨⟨hxi, hx.1.1.2⟩, hx.1.2⟩) fun y hy =>
          (hcoord y ⟨⟨interior_subset hy.1.1, hy.1.2⟩, hy.2⟩).2.symm))
    have h3 := DFunLike.congr_fun h2 (1, 0)
    simp only [planeMul_apply] at h3
    simpa [Complex.ext_iff] using h3
  rcases halt with hid | ⟨K, hK, hKd, hKs⟩
  · refine ⟨1, fun x hx hxi => ?_, fun f _ => ?_⟩
    · rw [hspeed x hx hxi, (eventuallyEq_of_mem (T.open_source.mem_nhds (hcoord x hx.1).1)
        hid).deriv_eq]
      simp
    · refine (eLpNorm_mono fun x => ?_).trans_eq (one_mul _).symm
      by_cases hx : x ∈ M.componentSet S l
      · rw [indicator_of_mem hx, Function.comp_apply, ← (hcoord x hx.1).2, holoMap,
          hid (hcoord x hx.1).1]
        simp
      · simp [indicator_of_notMem hx]
  · obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (f := fun x => deriv T (toC x))
      ((hT.deriv T.open_source).continuousOn.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx => (hcoord x (hKd hx)).1)
    obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_comp_le hT hT' hK
      (fun x hx => ⟨(hcoord x (hKd hx)).1, (hKd hx).1.1⟩)
      (hmaps.mono (fun x hx => ⟨(hcoord x (hKd hx)).1, (hKd hx).1.1⟩) Subset.rfl) hp'
    refine ⟨max C₁.toNNReal C₂, fun x hx hxi => ?_, fun f hf => ?_⟩
    · rw [hspeed x hx hxi]
      exact (hC₁ x (hKs hx)).trans ((Real.le_coe_toNNReal C₁).trans
        (NNReal.coe_le_coe.2 (le_max_left _ _)))
    · refine (eLpNorm_mono fun x => ?_).trans ((hC₂ f hf).trans
        (by gcongr; exact le_max_right _ _))
      by_cases hx : x ∈ M.componentSet S l
      · rw [indicator_of_mem hx, indicator_of_mem (hKs hx), Function.comp_apply,
          Function.comp_apply, (hcoord x hx.1).2]
      · simp [indicator_of_notMem hx]

variable {a : H.Surface} (hu : EqOn u (fun _ => a) S) (hαa : a ∈ H.alphaSet) (hβa : a ∈ H.betaSet)
  {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) (hab : a ∈ b.source)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i))) (hp : 2 < p) (hp' : p ≠ ⊤)
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))
  (hSE : Disjoint S E) (hEb : E ⊆ (𝓡∂ 2).boundary X)

variable (S η b a) in
/-- **The family of a map of the strip**: cut off under each chart and read by the frames. -/
def componentSection (w : ℝ × ℝ → ℂ) (l : Fin M.cover.size) : ℝ × ℝ → Fin 1 → ℂ :=
  (M.componentDomain S l).indicator fun x => M.cover.psi l (chartPoint (M.cover.chart l) x) •
    M.componentFrame hv hbd η b a l x (w (M.componentCoord l x))

include hu hβa hS hSv hη hp' hδ hδr hsmall in
/-- The family is smooth and vanishes outside compact sets. -/
theorem componentSection_smooth {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (l : Fin M.cover.size) :
    ContDiffOn ℝ ∞ (M.componentSection hv S a b hbd η w l) strip ∧
      ∃ K, IsCompact K ∧ ∀ x ∉ K, M.componentSection hv S a b hbd η w l x = 0 := by
  set c := M.cover.chart l
  obtain ⟨T, hT, -, -, hcoord, -⟩ := M.exists_componentChange hv hS hSv l
  have hne : (S \ (Pm ∪ Pp)).Nonempty := by
    obtain ⟨q, hq, -⟩ := hSv.surjOn (show (0 : ℂ) ∈ closedStrip by simp [closedStrip])
    exact ⟨q, hq⟩
  obtain ⟨c₀, hc₀s, hc₀r, hc₀e⟩ := hv.exists_chart hne (hS.isOpen.sdiff hv.finite.isClosed)
    disjoint_sdiff_left hSv.injOn isOpen_univ (by rw [univ_inter]; exact hSv.image_eq)
  -- the support
  set A : Set ℂ := toC '' tsupport w ∩ closedStrip
  have hA : IsCompact A := (hwc.image Complex.equivRealProdCLM.symm.continuous).inter_right
    ((isClosed_Icc.preimage Complex.continuous_re : IsClosed (Complex.re ⁻¹' Icc (0 : ℝ) 1)))
  have hAt : A ⊆ c₀.target := fun z hz => c₀.target_eq.symm.subset ⟨hc₀r ▸ mem_univ z, hz.2⟩
  set Q : Set X := tsupport (M.cover.psi l) ∩ c₀.invFun '' A
  have hQ : IsCompact Q :=
    (hA.image_of_continuousOn (c₀.continuousOn_invFun.mono hAt)).inter_left (isClosed_tsupport _)
  have hQs : Q ⊆ c.source := fun q hq => by
    obtain ⟨z, hz, rfl⟩ := hq.2
    rw [M.cover.source_eq]
    exact ⟨M.cover.psi_subset l hq.1, (hc₀s.subset (c₀.map_target' (hAt hz))).2⟩
  set K := Complex.equivRealProdCLM '' (c.toFun '' Q)
  have hK : IsCompact K :=
    (hQ.image_of_continuousOn (c.continuousOn_toFun.mono hQs)).image
      Complex.equivRealProdCLM.continuous
  have hK0 : ∀ x ∉ K, M.componentSection hv S a b hbd η w l x = 0 := fun x hx => by
    by_cases hxd : x ∈ M.componentDomain S l
    swap
    · exact indicator_of_notMem hxd _
    rw [componentSection, indicator_of_mem hxd]
    obtain ⟨hq, hco⟩ := M.chartPoint_mem hxd.1
    by_contra hne0
    refine hx ⟨toC x,
      ⟨chartPoint c x, ⟨subset_tsupport _ fun h => hne0 (smul_eq_zero_of_left h _), ?_⟩, hco⟩,
      by simp⟩
    have hq₀ : chartPoint c x ∈ S \ (Pm ∪ Pp) :=
      ⟨hxd.2, fun hp => disjoint_left.1 (M.cover.disjoint_source l) hq hp⟩
    refine ⟨v (chartPoint c x), ⟨⟨M.componentCoord l x, subset_tsupport _ fun h =>
      hne0 (by simp [h]), Complex.equivRealProdCLM.symm_apply_apply _⟩, hSv.mapsTo hq₀⟩, ?_⟩
    rw [← hc₀e hq₀]
    exact c₀.left_inv' (hc₀s ▸ hq₀)
  refine ⟨fun x hx => ?_, K, hK, hK0⟩
  by_cases hxK : x ∈ K
  swap
  · exact (contDiffWithinAt_const (c := (0 : Fin 1 → ℂ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) hK0)) (hK0 x hxK)
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hxK
  set x := Complex.equivRealProdCLM (c.toFun q)
  have hqS : q ∈ S := by
    obtain ⟨z, hz, rfl⟩ := hq.2
    exact (hc₀s.subset (c₀.map_target' (hAt hz))).1
  have hxd : x ∈ M.componentDomain S l :=
    ⟨M.coord_mem (hQs hq), by rw [M.chartPoint_coord (hQs hq)]; exact hqS⟩
  have hd := M.disjoint_east_of_const hu hβa (M.cover.mem_nbhd (hQs hq)) hqS
  set W := strip ∩ chartPart c
  have hπ : ContinuousOn (chartPoint c) W :=
    c.continuousOn_invFun.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
      fun y hy => M.mem_target hy
  have hWn : W ∩ chartPoint c ⁻¹' S ∈ 𝓝[strip] x := by
    have h1 : W ∈ 𝓝[strip] x := inter_mem_nhdsWithin _ ((c.open_region.preimage
      Complex.equivRealProdCLM.symm.continuous).mem_nhds hxd.1.2)
    refine inter_mem h1 (nhdsWithin_le_of_mem h1 ?_)
    exact (hπ x hxd.1).preimage_mem_nhdsWithin (hS.isOpen.mem_nhds hxd.2)
  have hdom : W ∩ chartPoint c ⁻¹' S = M.componentDomain S l := rfl
  rw [hdom] at hWn
  have hψ : ContDiffWithinAt ℝ ∞ (fun y => M.cover.psi l (chartPoint c y)) strip x := by
    refine ((contDiffOn_chartField (V := ℝ) hv _ (M.cover.disjoint_source l)
      (M.cover.isClosed_image hv l (isClosed_tsupport (M.cover.psi l)) (M.cover.psi_subset l))
      (fun r hr => image_eq_zero_of_notMem_tsupport hr)
      (M.cover.psi l).contMDiff.contMDiffOn) x hxd.1.1).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hWn] with y hy
      exact (chartField_of_mem _ _ (M.mem_target hy.1)).symm
    · exact (chartField_of_mem _ _ (M.mem_target hxd.1)).symm
  have hΓ : ContDiffWithinAt ℝ ∞ (M.componentFrame hv hbd η b a l) strip x :=
    ((M.contDiffOn_componentFrame hv hbd hη hp' hδ hδr hsmall hd) x hxd.1).mono_of_mem_nhdsWithin
      (mem_of_superset hWn fun y hy => hy.1)
  have hw' : ContDiffWithinAt ℝ ∞ (fun y => w (M.componentCoord l y)) strip x := by
    have hTc : ContDiffAt ℝ ∞ T (toC x) :=
      ((hT.contDiffOn T.open_source).contDiffAt
        (T.open_source.mem_nhds (hcoord x hxd).1)).restrict_scalars ℝ
    refine ((hw.contDiffAt.comp x (Complex.equivRealProdCLM.contDiff.contDiffAt.comp x
      (hTc.comp x Complex.equivRealProdCLM.symm.contDiff.contDiffAt))).contDiffWithinAt
      ).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hWn] with y hy
      exact congrArg w (hcoord y hy).2.symm
    · exact congrArg w (hcoord x hxd).2.symm
  refine (hψ.smul (hΓ.clm_apply hw')).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hWn] with y hy
    exact indicator_of_mem hy _
  · exact indicator_of_mem hxd _

include hu hαa hβa hb hab hδ hδr hsmall hSE in
/-- The family is real on the edges for a map imaginary on the left and real on the right. -/
theorem componentSection_real {w : ℝ × ℝ → ℂ}
    (hw : ∀ t, (w (0, t)).re = 0 ∧ (w (1, t)).im = 0) (l : Fin M.cover.size) {x : ℝ × ℝ}
    (he : x.1 = 0 ∨ x.1 = 1) :
    M.componentSection hv S a b hbd η w l x ∈ CR.realSubspace 1 := by
  by_cases hx : x ∈ M.componentDomain S l
  swap
  · rw [componentSection, indicator_of_notMem hx]
    exact zero_mem _
  rw [componentSection, indicator_of_mem hx]
  refine Submodule.smul_mem _ _ (M.componentFrame_real hu hαa hβa hb hab hv hbd hδ hδr hsmall hSE
    hx ?_)
  obtain ⟨hq, hco⟩ := M.chartPoint_mem hx.1
  have hedge : toC x ∉ StripCover.openStrip := by
    rcases he with h | h <;>
      simp [StripCover.openStrip, Complex.equivRealProdCLM_symm_apply, h]
  have heq : M.componentCoord l x = x := by
    rcases (M.cover.chart l).kind with hk | hk
    · rw [componentCoord, ← hk hq, hco]
      simp
    · exact absurd (hk ((M.cover.chart l).target_eq.subset (M.mem_target hx.1)).1) hedge
  rw [heq]
  rcases he with h | h
  · exact .inr ⟨h, by rw [show x = (0, x.2) from Prod.ext h rfl]; exact (hw x.2).1⟩
  · exact .inl ⟨h, by rw [show x = (1, x.2) from Prod.ext h rfl]; exact (hw x.2).2⟩

include hu hβa hb hab hS hη hp' hδ hδr hsmall hchange hcurve hSE hEb in
/-- The values of the family at a point sum to the value through the frame of any chart. -/
theorem sum_componentSection {w : ℝ × ℝ → ℂ} {l : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart l).source) (hψ : M.cover.psi l q ≠ 0) :
    ∑ j, M.cover.plateau j q • M.cover.frameChange M.centre l j q
        (M.componentSection hv S a b hbd η w j
          (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))) =
      S.indicator (fun q => M.componentFrame hv hbd η b a l
        (Complex.equivRealProdCLM ((M.cover.chart l).toFun q))
          (w (Complex.equivRealProdCLM (v q)))) q := by
  set Γ := M.componentFrame hv hbd η b a l (Complex.equivRealProdCLM ((M.cover.chart l).toFun q))
    (w (Complex.equivRealProdCLM (v q)))
  have hterm : ∀ j, M.cover.plateau j q • M.cover.frameChange M.centre l j q
      (M.componentSection hv S a b hbd η w j
        (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))) =
      (M.cover.plateau j q * M.cover.psi j q) • S.indicator (fun _ => Γ) q := fun j => by
    rcases eq_or_ne (M.cover.plateau j q) 0 with hj | hj
    · simp [hj]
    have hqj := M.cover.mem_source hq (M.cover.plateau_subset j (subset_tsupport _ hj))
    have hcp := M.chartPoint_coord hqj
    rw [componentSection]
    by_cases hqS : q ∈ S
    swap
    · rw [indicator_of_notMem (fun h => hqS (hcp ▸ h.2)), indicator_of_notMem hqS]
      simp
    rw [indicator_of_mem (show _ ∈ M.componentDomain S j from
      ⟨M.coord_mem hqj, by rw [hcp]; exact hqS⟩), indicator_of_mem hqS, hcp, componentCoord, hcp,
      map_smul, smul_smul]
    rcases eq_or_ne (M.cover.psi j q) 0 with hψj | hψj
    · simp [hψj]
    exact congrArg ((M.cover.plateau j q * M.cover.psi j q) • ·) (DFunLike.congr_fun
      (M.componentFrame_change hu hβa hb hab hv hbd hη hp' hδ hδr hsmall hcurve hS hSE hEb hchange
        hqS hqj hq hψj hψ) _)
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul,
    M.cover.sum_plateau_mul_psi, one_smul]
  by_cases hqS : q ∈ S
  · rw [indicator_of_mem hqS, indicator_of_mem hqS]
  · rw [indicator_of_notMem hqS, indicator_of_notMem hqS]

include hu hαa hβa hb hab hS hSv hη hp hp' hδ hδr hsmall hchange hcurve hSE hEb in
/-- **The sections.**  A map of the strip gives a section whose readings are smooth and, where the
cut-off function is not zero, are the map read by the frame over the part and zero elsewhere. -/
theorem exists_section_component {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hwb : ∀ t, (w (0, t)).re = 0 ∧ (w (1, t)).im = 0) :
    ∃ σ : (M.cover.system hv (M.isFrame hbd hv)).sections p, ∀ l,
      ContDiffOn ℝ ∞
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l)) strip ∧
      ∀ x ∈ M.weightPart l,
        CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p σ.1 l) x =
          (M.componentDomain S l).indicator
            (fun x => M.componentFrame hv hbd η b a l x (w (M.componentCoord l x))) x := by
  have hL := M.isFrame hbd hv
  have hsm := fun l => M.componentSection_smooth hv hS hSv hu hβa (b := b) hbd hη hp' hδ hδr
    hsmall hw hwc l
  have hdec := fun l => decay_of_compact (hsm l).1 (hsm l).2.choose_spec.1 (hsm l).2.choose_spec.2
  choose C hC using fun l => (hdec l).2
  have hsum := fun {l : Fin M.cover.size} {q : X} hq hψ =>
    M.sum_componentSection hv hS hu hβa hb hab hbd hη hp' hδ hδr hsmall hchange hcurve hSE hEb
      (w := w) (l := l) (q := q) hq hψ
  obtain ⟨σ, hσ⟩ := (M.cover.system hv hL).exists_section_of_decay hp hp'
    (f := M.componentSection hv S a b hbd η w) (fun l => (hsm l).1.of_le (by simp))
    (fun l t => ⟨M.componentSection_real hv hu hαa hβa hb hab hbd hδ hδr hsmall hSE hwb l
      (.inl rfl), M.componentSection_real hv hu hαa hβa hb hab hbd hδ hδr hsmall hSE hwb l
      (.inr rfl)⟩)
    (K := ∑ l, |C l|) one_pos
    (fun l x hx => by
      have hle : C l ≤ ∑ i, |C i| := (le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ l))
      exact ⟨(hC l x hx).1.trans (by gcongr), (hC l x hx).2.trans (by gcongr)⟩)
    (fun j x hx => by
      by_cases hxt : toC x ∈ (M.cover.chart j).target
      swap
      · refine (Finset.sum_eq_zero fun i _ => ?_).trans (indicator_of_notMem
          (fun h => hxt (M.mem_target h.1)) _).symm
        show (M.cover.transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau j i).mult x
          _ = 0
        rw [M.cover.transfer_mult hv hL _ _ j i hx, chartField_of_notMem _ _ hxt]
        rfl
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (M.cover.chart j).source,
          Complex.equivRealProdCLM ((M.cover.chart j).toFun q) = x :=
        ⟨_, (M.cover.chart j).map_target' hxt, by rw [(M.cover.chart j).right_inv' hxt]; simp⟩
      have hterm : ∀ i, ((M.cover.system hv hL).glue j i).mult
          (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))
          (M.componentSection hv S a b hbd η w i (holoMap ((M.cover.system hv hL).glue j i).map
            (Complex.equivRealProdCLM ((M.cover.chart j).toFun q)))) =
          M.cover.psi j q • M.cover.plateau i q • M.cover.frameChange M.centre j i q
            (M.componentSection hv S a b hbd η w i
              (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))) := fun i => by
        show (M.cover.transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau j i).mult _
          _ = _
        rw [M.cover.transfer_mult hv hL _ _ j i hx, chartField_coord _ _ hq]
        show (M.cover.psi j q * M.cover.plateau i q) •
          M.cover.frameChange M.centre j i q _ = _
        rw [← smul_smul]
        rcases eq_or_ne (M.cover.plateau i q) 0 with hi | hi
        · simp [hi]
        have hqi := M.cover.mem_source hq (M.cover.plateau_subset i (subset_tsupport _ hi))
        rw [show holoMap ((M.cover.system hv hL).glue j i).map _ = _ from
          M.cover.holoMap_transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau hq hqi]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum]
      rcases eq_or_ne (M.cover.psi j q) 0 with hψ | hψ
      · rw [hψ, zero_smul]
        simp only [componentSection, indicator, M.chartPoint_coord hq, hψ, zero_smul]
        simp
      rw [hsum hq hψ, componentSection]
      by_cases hqS : q ∈ S
      · rw [indicator_of_mem hqS, indicator_of_mem (show _ ∈ M.componentDomain S j from
          ⟨M.coord_mem hq, by rw [M.chartPoint_coord hq]; exact hqS⟩), componentCoord,
          M.chartPoint_coord hq]
      · rw [indicator_of_notMem hqS, indicator_of_notMem
          (fun h => hqS (M.chartPoint_coord hq ▸ h.2)), smul_zero])
  have hσd : ∀ i, IsSmoothDecaying (CR.rep (σ.1 i)) := fun i => (hdec i).1.congr fun x hx =>
    hσ i hx
  refine ⟨σ, fun l => ⟨(M.cover.isSmoothDecaying_reading hv hL hp' hσd l).smooth, fun x hx => ?_⟩⟩
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx.1
  set q := chartPoint (M.cover.chart l) x
  have hxq : Complex.equivRealProdCLM ((M.cover.chart l).toFun q) = x := by
    rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
  conv_lhs => rw [← hxq]
  rw [M.patch_eq_rep hv hp' hL σ.1 hq (subset_tsupport _ hx.2), SourceCover.patch]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans ((hsum hq hx.2).trans ?_)
  · rcases eq_or_ne (M.cover.plateau j q) 0 with hj | hj
    · simp [hj]
    rw [hσ j (M.coord_mem (M.cover.mem_source hq
      (M.cover.plateau_subset j (subset_tsupport _ hj)))).1]
  · by_cases hqS : q ∈ S
    · rw [indicator_of_mem hqS, indicator_of_mem (show x ∈ M.componentDomain S l from ⟨hxs, hqS⟩),
        componentCoord, hxq]
    · rw [indicator_of_notMem hqS, indicator_of_notMem (fun h => hqS h.2)]

end CurveModel

end BorderedFloer.Strips
