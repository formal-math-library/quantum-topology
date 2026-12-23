/-
Frames of a model along a part of the source on which the curve is constant.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelOperator
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCharts

/-!
# Frames along a constant part

Let the surface projection of a curve be a point `a` of both curves on a closed and open part of
the source.  A chart of a model that meets this part is away from east infinity.  A flat chart `b`
at `a` gives there a frame for the fibres of every such chart: a tangent vector at `a`, read in
`b`, is carried to the reading chart and pulled back by the fibre derivative at the reading.
These frames are smooth up to the edges, change by the frames of the sections, take the tangent
lines of the two curves to real vectors on the edges and are bounded.

## Main definitions

* `BorderedFloer.Strips.CurveModel.componentFrame`: the frames.

## Main results

* `BorderedFloer.Strips.CurveModel.contDiffOn_componentFrame`: smoothness.
* `BorderedFloer.Strips.CurveModel.componentFrame_change`: changes.
* `BorderedFloer.Strips.CurveModel.componentFrame_real`: the values on the edges.
* `BorderedFloer.Strips.CurveModel.exists_componentFrame_bound`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The change between two smooth charts at a common point is smooth. -/
private theorem contDiffAt_chartTransition {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {c c' : OpenPartialHomeomorph S ℂ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c' c'.source) {a : S} (ha : a ∈ c.source)
    (ha' : a ∈ c'.source) : ContDiffAt ℝ ∞ ((c' : S → ℂ) ∘ c.symm) (c a) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (c a) ?_
    (hc.contMDiffAt (c.open_target.mem_nhds (c.map_source ha))))
  rw [c.left_inv ha]
  exact hc'.contMDiffAt (c'.open_source.mem_nhds ha')

/-- A linear condition on the values along a line passes to the derivative along it. -/
private theorem map_fderiv_eq_zero {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : W → Y} {x e : W} (hf : DifferentiableAt ℝ f x)
    (Lm : Y →L[ℝ] ℝ) (h : ∀ᶠ t : ℝ in 𝓝 0, Lm (f (x + t • e)) = 0) :
    Lm (fderiv ℝ f x e) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h2 := Lm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
  exact (h2.congr_of_eventuallyEq (h.mono fun t ht => ht.symm)).unique (hasDerivAt_const 0 0)

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The strip part under a chart over a part of the source. -/
def componentDomain (S : Set X) (l : Fin M.cover.size) : Set (ℝ × ℝ) :=
  {x ∈ strip ∩ chartPart (M.cover.chart l) | chartPoint (M.cover.chart l) x ∈ S}

/-- Its points at which the cut-off function of the chart is not zero. -/
def componentSet (S : Set X) (l : Fin M.cover.size) : Set (ℝ × ℝ) :=
  {x ∈ M.componentDomain S l | M.cover.psi l (chartPoint (M.cover.chart l) x) ≠ 0}

/-- The differential at `a` of the reading chart of a chart in the chart `b`. -/
def tangentChange (b : OpenPartialHomeomorph H.Surface ℂ) (a : H.Surface) (l : Fin M.cover.size) :
    ℂ →L[ℝ] ℂ :=
  fderiv ℝ ((M.cover.readingChart l : H.Surface → ℂ) ∘ b.symm) (b a)

variable {S : Set X} {a : H.Surface} (hu : EqOn u (fun _ => a) S) (hαa : a ∈ H.alphaSet)
  (hβa : a ∈ H.betaSet)

include hu hβa in
/-- **No constant part reaches a chart at east infinity**, as the circles miss the chart at the
puncture. -/
theorem disjoint_east_of_const {l : Fin M.cover.size} {q : X} (hq : q ∈ M.cover.nbhd l)
    (hqS : q ∈ S) : Disjoint (M.cover.nbhd l) E := by
  by_contra hd
  have h := (M.cover.image_east l (not_disjoint_iff_nonempty_inter.1 hd) hq).1
  rw [show u q = a from hu hqS] at h
  obtain ⟨i, hi⟩ := mem_iUnion.1 hβa
  exact disjoint_left.1 (H.circle_spec.1 i).2 hi h

include hu in
/-- The point lies in the reading chart of every chart over the part. -/
theorem mem_readingSource {l : Fin M.cover.size} {q : X} (hq : q ∈ M.cover.nbhd l) (hqS : q ∈ S) :
    a ∈ (M.cover.readingChart l).source := by
  rw [← show u q = a from hu hqS]
  exact M.cover.mapsTo_readingChart l hq

variable {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) (hab : a ∈ b.source)

include hαa hβa hb hab in
/-- A flat chart at a common point of the two curves is centred there. -/
theorem flat_eq_zero : b a = 0 := by
  apply Complex.ext
  · exact (hb.beta.resolve_left (fun h => disjoint_left.1 h hab hβa) a hab).1 hβa
  · exact (hb.alpha.resolve_left (fun h => disjoint_left.1 h hab hαa) a hab).1 hαa

include hb hab in
/-- The differentials compose. -/
theorem tangentChange_comp {i j : Fin M.cover.size} (hi : a ∈ (M.cover.readingChart i).source)
    (hj : a ∈ (M.cover.readingChart j).source) :
    (fderiv ℝ ((M.cover.readingChart j : H.Surface → ℂ) ∘ (M.cover.readingChart i).symm)
        (M.cover.readingChart i a)).comp (M.tangentChange b a i) = M.tangentChange b a j := by
  set ci := M.cover.readingChart i
  set cj := M.cover.readingChart j
  have h1 := contDiffAt_chartTransition hb.smooth_symm (M.cover.contMDiffOn_readingChart i).1 hab hi
  have h2 := contDiffAt_chartTransition (M.cover.contMDiffOn_readingChart i).2
    (M.cover.contMDiffOn_readingChart j).1 hi hj
  have he : (ci : H.Surface → ℂ) (b.symm (b a)) = ci a := by rw [b.left_inv hab]
  have hev : (cj : H.Surface → ℂ) ∘ b.symm =ᶠ[𝓝 (b a)]
      ((cj : H.Surface → ℂ) ∘ ci.symm) ∘ ((ci : H.Surface → ℂ) ∘ b.symm) := by
    filter_upwards [(b.continuousAt_symm (b.map_source hab)).preimage_mem_nhds
      (ci.open_source.mem_nhds (by rw [b.left_inv hab]; exact hi))] with y hy
    simp only [Function.comp_apply, ci.left_inv hy]
  rw [tangentChange, tangentChange, hev.fderiv_eq, fderiv_comp (b a)
    (by rw [Function.comp_apply, he]; exact h2.differentiableAt (by simp))
    (h1.differentiableAt (by simp)), Function.comp_apply, he]

include hαa hβa hb hab in
/-- The differentials take the tangent lines of the curves to themselves. -/
theorem tangentChange_real {l : Fin M.cover.size} (hl : Disjoint (M.cover.nbhd l) E)
    (hal : a ∈ (M.cover.readingChart l).source) :
    (M.tangentChange b a l 1).im = 0 ∧ (M.tangentChange b a l Complex.I).re = 0 := by
  set c := M.cover.readingChart l
  have hd := (contDiffAt_chartTransition hb.smooth_symm (M.cover.contMDiffOn_readingChart l).1 hab
    hal).differentiableAt (n := ∞) (by simp)
  have h0 := flat_eq_zero hαa hβa hb hab
  have hfl := M.cover.isFlatChart_readingChart hl
  have hα := hfl.alpha.resolve_left fun h => disjoint_left.1 h hal hαa
  have hβ := hfl.beta.resolve_left fun h => disjoint_left.1 h hal hβa
  have hbα := hb.alpha.resolve_left fun h => disjoint_left.1 h hab hαa
  have hbβ := hb.beta.resolve_left fun h => disjoint_left.1 h hab hβa
  have hnear : ∀ e : ℂ, ∀ᶠ t : ℝ in 𝓝 0,
      b a + t • e ∈ b.target ∧ b.symm (b a + t • e) ∈ c.source := fun e => by
    have hc : Tendsto (fun t : ℝ => b a + t • e) (𝓝 0) (𝓝 (b a)) :=
      (Continuous.tendsto (by fun_prop) 0).congr' (Eventually.of_forall fun _ => rfl) |>.trans
        (by simp)
    have h2 : ∀ᶠ y in 𝓝 (b a), y ∈ b.target ∧ b.symm y ∈ c.source :=
      (eventually_mem_set.2 (b.open_target.mem_nhds (b.map_source hab))).and
        ((b.continuousAt_symm (b.map_source hab)).eventually
          (c.open_source.mem_nhds (by rw [b.left_inv hab]; exact hal)))
    exact hc.eventually h2
  constructor
  · refine map_fderiv_eq_zero hd Complex.imCLM ((hnear 1).mono fun t ht => ?_)
    refine (hα _ ht.2).1 ((hbα _ (b.map_target ht.1)).2 ?_)
    rw [b.right_inv ht.1, h0]
    simp
  · refine map_fderiv_eq_zero hd Complex.reCLM ((hnear Complex.I).mono fun t ht => ?_)
    refine (hβ _ ht.2).1 ((hbβ _ (b.map_target ht.1)).2 ?_)
    rw [b.right_inv ht.1, h0]
    simp

/-- The coordinates of the fibre are smooth up to the edges away from east infinity. -/
theorem contDiffOn_fibre_strip {l : Fin M.cover.size} (hl : Disjoint (M.cover.nbhd l) E) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre l q.1 q.2)
      ((strip ∩ chartPart (M.cover.chart l)) ×ˢ ball 0 M.radius) :=
  ((M.flat_data l hl).fibre_facts.1).congr fun _ hq =>
    M.fibre_flat hl hq.1 (mem_ball_zero_iff.1 hq.2)

variable [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The frame** of a chart at its coordinates: tangent vectors at `a`, read in `b`, pulled back
by the fibre derivative at the reading. -/
def componentFrame (η : Fin M.cover.size → TR.StripSections 1 p)
    (b : OpenPartialHomeomorph H.Surface ℂ) (a : H.Surface) (l : Fin M.cover.size) (x : ℝ × ℝ) :
    ℂ →L[ℝ] (Fin 1 → ℂ) :=
  (fderiv ℝ (M.fibre l x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)).inverse.comp
      (scalarEquiv.symm.toContinuousLinearMap.comp (M.tangentChange b a l))

variable {η : Fin M.cover.size → TR.StripSections 1 p}
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i))) (hp' : p ≠ ⊤)
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))
  (hS : IsClopen S) (hSE : Disjoint S E) (hEb : E ⊆ (𝓡∂ 2).boundary X)

include hδ hδr hsmall in
/-- The readings are in the ball. -/
theorem reading_mem_ball (l : Fin M.cover.size) (x : ℝ × ℝ) :
    CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x ∈
      ball (0 : Fin 1 → ℂ) M.radius :=
  mem_ball_zero_iff.2 ((hsmall l x).trans_lt (by linarith))

include hu hβa hδ hδr hsmall hSE in
/-- The fibre derivative is invertible over the part. -/
theorem isInvertible_componentDomain {l : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ M.componentDomain S l) :
    Disjoint (M.cover.nbhd l) E ∧ (fderiv ℝ (M.fibre l x)
      (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)).IsInvertible := by
  have hd := M.disjoint_east_of_const hu hβa
    (M.cover.mem_nbhd (M.chartPoint_mem hx.1).1) hx.2
  exact ⟨hd, (M.isInvertible_fibre hx.1 (disjoint_left.1 hSE hx.2)
    (M.reading_mem_ball hv hbd hδ hδr hsmall l x)).1⟩

include hη hp' hδ hδr hsmall in
/-- **The frames are smooth up to the edges.** -/
theorem contDiffOn_componentFrame {l : Fin M.cover.size} (hl : Disjoint (M.cover.nbhd l) E) :
    ContDiffOn ℝ ∞ (M.componentFrame hv hbd η b a l)
      (strip ∩ chartPart (M.cover.chart l)) := by
  set ξ := CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
  set S' := strip ∩ chartPart (M.cover.chart l)
  have hS' : UniqueDiffOn ℝ S' := TR.uniqueDiffOn_strip.inter
    ((M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous)
  have hξ : ContDiffOn ℝ ∞ ξ S' :=
    ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη l).smooth).mono
      inter_subset_left
  have hmaps : MapsTo (fun x => (x, ξ x)) S' (S' ×ˢ ball (0 : Fin 1 → ℂ) M.radius) := fun x hx =>
    ⟨hx, M.reading_mem_ball hv hbd hδ hδr hsmall l x⟩
  have hΦ := M.contDiffOn_fibre_strip hl
  have hD : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (M.fibre l x) (ξ x)) S' := by
    refine ((((hΦ.fderivWithin (hS'.prod isOpen_ball.uniqueDiffOn) (m := ∞) (by simp)).comp
      (contDiffOn_id.prodMk hξ) hmaps).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 1 → ℂ))))).congr
      fun x hx => ?_
    exact ((fibre_deriv_eq hS' isOpen_ball hΦ hx
      (M.reading_mem_ball hv hbd hδ hδr hsmall l x)).1).fderiv
  intro x hx
  obtain ⟨e, he⟩ : (fderiv ℝ (M.fibre l x) (ξ x)).IsInvertible :=
    (M.isInvertible_fibre hx (disjoint_left.1 hl (M.cover.mem_nbhd (M.chartPoint_mem hx).1))
      (M.reading_mem_ball hv hbd hδ hδr hsmall l x)).1
  have hinv : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → _)
      (fderiv ℝ (M.fibre l x) (ξ x)) := he ▸ contDiffAt_map_inverse e
  exact (hinv.comp_contDiffWithinAt x (hD x hx)).clm_comp (contDiffWithinAt_const
    (c := scalarEquiv.symm.toContinuousLinearMap.comp (M.tangentChange b a l)))

include hu hη hp' hδ hδr hsmall hcurve hS hEb hβa in
/-- Where the cut-off function is not zero the reading stands for `a`, up to the edges. -/
theorem fibre_eq_const {l : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.componentSet S l) :
    M.fibre l x (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x) =
      scalarEquiv.symm (M.cover.readingChart l a) := by
  set ξ := CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
  set S' := strip ∩ chartPart (M.cover.chart l)
  obtain ⟨⟨hxs, hxS⟩, hψ⟩ := hx
  have hl := M.disjoint_east_of_const hu hβa (M.cover.mem_nbhd (M.chartPoint_mem hxs).1) hxS
  have hc : ContinuousWithinAt (fun y => M.fibre l y (ξ y)) S' x :=
    ((M.contDiffOn_fibre_strip hl).continuousOn.comp
      (continuousOn_id.prodMk
        ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη l).smooth.continuousOn.mono
          inter_subset_left))
      fun y hy => ⟨hy, M.reading_mem_ball hv hbd hδ hδr hsmall l y⟩) x hxs
  have hπ : ContinuousOn (chartPoint (M.cover.chart l)) S' :=
    (M.cover.chart l).continuousOn_invFun.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun y hy => M.mem_target hy
  have hgood : ∀ᶠ y in 𝓝[S'] x, chartPoint (M.cover.chart l) y ∈
      S ∩ {q | M.cover.psi l q ≠ 0} :=
    (hπ x hxs).eventually_mem ((hS.isOpen.inter
      (isOpen_ne_fun (M.cover.psi l).contMDiff.continuous continuous_const)).mem_nhds ⟨hxS, hψ⟩)
  have hle : 𝓝[interior strip ∩ S'] x ≤ 𝓝[S'] x := nhdsWithin_mono _ inter_subset_right
  have hcl : x ∈ closure (interior strip ∩ S') := by
    have hW : IsOpen (chartPart (M.cover.chart l)) :=
      (M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous
    have h1 : x ∈ closure (interior strip) := by
      rw [strip, interior_prod_eq, closure_prod_eq, interior_Icc, interior_univ, closure_univ,
        closure_Ioo zero_ne_one]
      exact hxs.1
    refine closure_mono ?_ (hW.inter_closure ⟨hxs.2, h1⟩)
    exact fun y hy => ⟨hy.2, interior_subset hy.2, hy.1⟩
  have : (𝓝[interior strip ∩ S'] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine tendsto_nhds_unique (hc.mono (inter_subset_right : interior strip ∩ S' ⊆ S'))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hle hgood, self_mem_nhdsWithin] with y hy hyS
  have hyw : y ∈ M.weightPart l := M.mem_weightPart hEb hyS.1 (M.mem_target hyS.2) hy.2
  show _ = scalarEquiv.symm (M.cover.readingChart l (M.point l _ (ξ y)))
  rw [hcurve l y hyw, show u _ = a from hu hy.1]

include hu hη hp' hδ hδr hsmall hcurve hS hSE hEb hβa hb hab in
/-- **The frames change by the frames of the sections.** -/
theorem componentFrame_change
    (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
      ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
        M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
    {i j : Fin M.cover.size} {q : X} (hqS : q ∈ S) (hqi : q ∈ (M.cover.chart i).source)
    (hqj : q ∈ (M.cover.chart j).source) (hψi : M.cover.psi i q ≠ 0) (hψj : M.cover.psi j q ≠ 0) :
    (M.cover.frameChange M.centre j i q).comp
        (M.componentFrame hv hbd η b a i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))) =
      M.componentFrame hv hbd η b a j (Complex.equivRealProdCLM ((M.cover.chart j).toFun q)) := by
  have hL := M.isFrame hbd hv
  set L := M.cover.frameChange M.centre j i q
  set xi := Complex.equivRealProdCLM ((M.cover.chart i).toFun q)
  set xj := Complex.equivRealProdCLM ((M.cover.chart j).toFun q)
  set ξi := CR.rep (combine (M.cover.reading hv hL) p η i) xi
  set ξj := CR.rep (combine (M.cover.reading hv hL) p η j) xj
  have hcp : ∀ {l : Fin M.cover.size}, q ∈ (M.cover.chart l).source →
      M.cover.psi l q ≠ 0 →
      Complex.equivRealProdCLM ((M.cover.chart l).toFun q) ∈ M.componentSet S l := fun hl hψ =>
    ⟨⟨M.coord_mem hl, by rwa [M.chartPoint_coord hl]⟩, by rwa [M.chartPoint_coord hl]⟩
  have hξ : ξj = L ξi := by
    simp only [ξi, ξj, xi, xj]
    rw [M.patch_eq_rep hv hp' hL η hqj (subset_tsupport _ hψj),
      M.patch_eq_rep hv hp' hL η hqi (subset_tsupport _ hψi)]
    exact (M.cover.frame_patch hL η hqj hqi).symm
  obtain ⟨hdi, hinvi⟩ := M.isInvertible_componentDomain hu hβa hv hbd hδ hδr hsmall hSE
    (hcp hqi hψi).1
  obtain ⟨hdj, hinvj⟩ := M.isInvertible_componentDomain hu hβa hv hbd hδ hδr hsmall hSE
    (hcp hqj hψj).1
  have hai := M.mem_readingSource hu (M.cover.mem_nbhd hqi) hqS
  have haj := M.mem_readingSource hu (M.cover.mem_nbhd hqj) hqS
  let φ := (M.cover.readingChart j : H.Surface → ℂ) ∘ (M.cover.readingChart i).symm
  have hφ : DifferentiableAt ℝ φ (M.cover.readingChart i a) :=
    (contDiffAt_chartTransition (M.cover.contMDiffOn_readingChart i).2
      (M.cover.contMDiffOn_readingChart j).1 hai haj).differentiableAt (by simp)
  have hS' : ∀ l, UniqueDiffOn ℝ (strip ∩ chartPart (M.cover.chart l)) := fun l =>
    TR.uniqueDiffOn_strip.inter
      ((M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous)
  have hdf : ∀ l, Disjoint (M.cover.nbhd l) E → ∀ x ∈ strip ∩ chartPart (M.cover.chart l),
      ∀ w ∈ ball (0 : Fin 1 → ℂ) M.radius, DifferentiableAt ℝ (M.fibre l x) w :=
    fun l hl x hx w hw =>
      (TR.continuousOn_fibreDeriv (hS' l) isOpen_ball (M.contDiffOn_fibre_strip hl)).2 (x, w)
        ⟨hx, hw⟩
  have hbase : scalarEquiv (M.fibre i xi ξi) = M.cover.readingChart i a := by
    rw [M.fibre_eq_const hu hβa hv hbd hη hp' hδ hδr hsmall hcurve hS hEb (hcp hqi hψi)]
    simp
  have hev : (fun w => M.fibre j xj (L w)) =ᶠ[𝓝 ξi]
      fun w => scalarEquiv.symm (φ (scalarEquiv (M.fibre i xi w))) := by
    filter_upwards [(isOpen_ball (x := (0 : Fin 1 → ℂ)) (ε := δ)).mem_nhds
      (mem_ball_zero_iff.2 ((hsmall i xi).trans_lt (by linarith)))] with w hw
    simp only [φ, Function.comp_apply, fibre, scalarEquiv.apply_symm_apply, xi, xj,
      M.chartPoint_coord hqi, M.chartPoint_coord hqj]
    rw [hchange i j q ⟨hqi, hqj⟩ (disjoint_left.1 hSE hqS) w (mem_ball_zero_iff.1 hw),
      (M.cover.readingChart i).left_inv
        (M.point_mem hqi ((mem_ball_zero_iff.1 hw).trans_le hδr))]
  have hR := M.reading_mem_ball hv hbd hδ hδr hsmall
  have h1 : fderiv ℝ (fun w => M.fibre j xj (L w)) ξi = (fderiv ℝ (M.fibre j xj) ξj).comp L := by
    rw [hξ]
    exact ((hdf j hdj xj (M.coord_mem hqj) _ (hξ ▸ hR j xj)).hasFDerivAt.comp ξi
      L.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun w => scalarEquiv.symm (φ (scalarEquiv (M.fibre i xi w)))) ξi =
      scalarEquiv.symm.toContinuousLinearMap.comp ((fderiv ℝ φ (M.cover.readingChart i a)).comp
        (scalarEquiv.toContinuousLinearMap.comp (fderiv ℝ (M.fibre i xi) ξi))) := by
    have hF : HasFDerivAt (fun w => scalarEquiv (M.fibre i xi w))
        (scalarEquiv.toContinuousLinearMap.comp (fderiv ℝ (M.fibre i xi) ξi)) ξi :=
      scalarEquiv.hasFDerivAt.comp ξi
        (hdf i hdi xi (M.coord_mem hqi) _ (hR i xi)).hasFDerivAt
    have hφ' : HasFDerivAt φ (fderiv ℝ φ (M.cover.readingChart i a))
        ((fun w => scalarEquiv (M.fibre i xi w)) ξi) := by
      simp only [hbase]
      exact hφ.hasFDerivAt
    exact (scalarEquiv.symm.hasFDerivAt.comp ξi (hφ'.comp ξi hF)).fderiv
  have key := h1.symm.trans (hev.fderiv_eq.trans h2)
  refine ContinuousLinearMap.ext fun w => ?_
  refine ((hinvj.inverse_apply_eq).2 ?_).symm
  rw [← ContinuousLinearMap.comp_apply (fderiv ℝ (M.fibre j xj) ξj),
    ← ContinuousLinearMap.comp_assoc,
    key]
  simp only [componentFrame, ContinuousLinearMap.comp_apply, ← M.tangentChange_comp hb hab hai haj]
  rw [hinvi.self_apply_inverse]
  simp [φ]

include hu hαa hβa hb hab hδ hδr hsmall hSE in
/-- **On the edges** the frames take the tangent line of the curve there to real vectors. -/
theorem componentFrame_real {l : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.componentDomain S l)
    {w : ℂ} (hw : x.1 = 1 ∧ w.im = 0 ∨ x.1 = 0 ∧ w.re = 0) :
    M.componentFrame hv hbd η b a l x w ∈ CR.realSubspace 1 := by
  obtain ⟨hl, hinv⟩ := M.isInvertible_componentDomain hu hβa hv hbd hδ hδr hsmall hSE hx
  set q := chartPoint (M.cover.chart l) x
  set ξ := CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l)
  set G := fderiv ℝ (M.fibre l x) (ξ x)
  have hq := (M.chartPoint_mem hx.1).1
  have hal := M.mem_readingSource hu (M.cover.mem_nbhd hq) hx.2
  set c := M.cover.readingChart l
  have hfl := M.cover.isFlatChart_readingChart hl
  have hrad : ∀ y : Fin 1 → ℂ, y ∈ ball (0 : Fin 1 → ℂ) M.radius → frame x.1 * scalarEquiv y ∈
      ball (0 : ℂ) M.radius := fun y hy =>
    mem_ball_zero_iff.2 ((norm_frame_mul _ _).trans_lt (mem_ball_zero_iff.1 hy))
  have he1 : x.1 = 0 ∨ x.1 = 1 := hw.elim (fun h => .inr h.1) fun h => .inl h.1
  have hξr : ξ x ∈ CR.realSubspace 1 := by
    rcases he1 with h | h <;> rw [show x = (x.1, x.2) from rfl, h]
    exacts [CR.rep_mem_left (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x.2,
      CR.rep_mem_right (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x.2]
  set e : Fin 1 → ℂ := fun _ => 1
  have her : e ∈ CR.realSubspace 1 := fun _ => by simp [e]
  have hpt : ∀ y : Fin 1 → ℂ, y ∈ ball (0 : Fin 1 → ℂ) M.radius →
      M.point l q y = c.symm (M.expMap l (c (M.centre q)) (frame x.1 * scalarEquiv y)) :=
    fun y _ => by
    rw [point, if_pos hl, SourceCover.readingFactor, if_pos hl, (M.chartPoint_mem hx.1).2]
    simp [Complex.equivRealProdCLM_symm_apply, c]
  have hspec := fun (y : Fin 1 → ℂ) hy => M.expMap_spec l hl q hq _ (hrad y hy)
  -- the component of the coordinate that vanishes along the real vectors
  obtain ⟨Lm, hLw, hLG, hLsep⟩ : ∃ Lm : ℂ →L[ℝ] ℝ, Lm (M.tangentChange b a l w) = 0 ∧
      Lm (scalarEquiv (G e)) = 0 ∧
      ∀ z z' : ℂ, z ≠ 0 → Lm z = 0 → Lm z' = 0 → ∃ r : ℝ, z' = r • z := by
    have hline : ∀ t : ℝ, ξ x + t • e ∈ CR.realSubspace 1 := fun t =>
      Submodule.add_mem _ hξr (Submodule.smul_mem _ t her)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ξ x + t • e ∈ ball (0 : Fin 1 → ℂ) M.radius := by
      refine (Continuous.tendsto (by fun_prop) 0).eventually_mem (isOpen_ball.mem_nhds ?_)
      rw [zero_smul, add_zero]
      exact M.reading_mem_ball hv hbd hδ hδr hsmall l x
    have hd : DifferentiableAt ℝ (fun y => scalarEquiv (M.fibre l x y)) (ξ x) :=
      scalarEquiv.differentiableAt.comp _ ((TR.continuousOn_fibreDeriv (TR.uniqueDiffOn_strip.inter
        ((M.cover.chart l).open_region.preimage Complex.equivRealProdCLM.symm.continuous))
        isOpen_ball (M.contDiffOn_fibre_strip hl)).2 (x, ξ x)
          ⟨hx.1, M.reading_mem_ball hv hbd hδ hδr hsmall l x⟩)
    have hDe : fderiv ℝ (fun y => scalarEquiv (M.fibre l x y)) (ξ x) e = scalarEquiv (G e) := by
      rw [show (fun y => scalarEquiv (M.fibre l x y)) = scalarEquiv ∘ M.fibre l x from rfl,
        scalarEquiv.comp_fderiv]
      rfl
    obtain ⟨hreal1, hreal0⟩ := M.tangentChange_real hαa hβa hb hab hl hal
    rcases hw with ⟨hx1, hw1⟩ | ⟨hx0, hw0⟩
    · refine ⟨Complex.imCLM, ?_, ?_, fun z z' hz h h' => ⟨z'.re / z.re, ?_⟩⟩
      · rw [show w = w.re • (1 : ℂ) by apply Complex.ext <;> simp [hw1], map_smul, map_smul]
        simp [hreal1]
      · refine hDe ▸ map_fderiv_eq_zero hd Complex.imCLM (hev.mono fun t ht => ?_)
        obtain ⟨-, htgt, -, -, hkeep, -⟩ := hspec _ ht
        have hz : c.symm (M.expMap l (c (M.centre q)) (frame x.1 * scalarEquiv (ξ x + t • e))) ∈
            H.alphaSet := hkeep (M.isCentre.mem_alpha q (by rwa [show u q = a from hu hx.2]))
          (by rw [hx1]; exact (frame_mul_real (hline t)).1)
        show (scalarEquiv (M.fibre l x (ξ x + t • e))).im = 0
        rw [scalarEquiv_fibre, hpt _ ht]
        exact ((hfl.alpha.resolve_left fun hh => disjoint_left.1 hh hal hαa) _
          (c.map_target htgt)).1 hz
      · have hzr : z.re ≠ 0 := fun h0 => hz (Complex.ext h0 h)
        apply Complex.ext
        · simp [hzr]
        · simpa using h'.trans (by rw [show z.im = 0 from h]; simp)
    · refine ⟨Complex.reCLM, ?_, ?_, fun z z' hz h h' => ⟨z'.im / z.im, ?_⟩⟩
      · rw [show w = w.im • Complex.I by apply Complex.ext <;> simp [hw0], map_smul, map_smul]
        simp [hreal0]
      · refine hDe ▸ map_fderiv_eq_zero hd Complex.reCLM (hev.mono fun t ht => ?_)
        obtain ⟨-, htgt, -, -, -, hkeep⟩ := hspec _ ht
        have hz : c.symm (M.expMap l (c (M.centre q)) (frame x.1 * scalarEquiv (ξ x + t • e))) ∈
            H.betaSet := hkeep (M.isCentre.mem_beta q (by rwa [show u q = a from hu hx.2]))
          (by rw [hx0]; exact (frame_mul_real (hline t)).2)
        show (scalarEquiv (M.fibre l x (ξ x + t • e))).re = 0
        rw [scalarEquiv_fibre, hpt _ ht]
        exact ((hfl.beta.resolve_left fun hh => disjoint_left.1 hh hal hβa) _
          (c.map_target htgt)).1 hz
      · have hzi : z.im ≠ 0 := fun h0 => hz (Complex.ext h h0)
        apply Complex.ext
        · simpa using h'.trans (by rw [show z.re = 0 from h]; simp)
        · simp [hzi]
  have hne : scalarEquiv (G e) ≠ 0 := fun h0 => by
    obtain ⟨eG, heG⟩ := hinv
    have h1 : eG e = 0 := by
      rw [← ContinuousLinearEquiv.coe_coe, heG]
      exact scalarEquiv.injective (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrFun (eG.injective (h1.trans (map_zero _).symm)) 0)
  obtain ⟨r, hr⟩ := hLsep _ _ hne hLG hLw
  have hval : M.componentFrame hv hbd η b a l x w = r • e := by
    refine (hinv.inverse_apply_eq).2 ?_
    show scalarEquiv.symm (M.tangentChange b a l w) = G (r • e)
    rw [hr, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  rw [hval]
  exact Submodule.smul_mem _ r her

omit [CompactSpace X] in
include hu hv hS in
/-- Far up and far down under a chart over the part the centre is `a`. -/
theorem exists_componentDomain_tail (l : Fin M.cover.size) :
    ∃ R : ℝ, ∀ x ∈ M.componentDomain S l, R < |x.2| →
      M.centre (chartPoint (M.cover.chart l) x) = a := by
  have him : ∀ x : ℝ × ℝ, (toC x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  by_cases hd : Disjoint (M.cover.nbhd l) (Pm ∪ Pp)
  · obtain ⟨R, hR⟩ := (M.cover.region_bounded l hd).subset_closedBall 0
    refine ⟨R, fun x hx hlt => absurd hlt (not_lt.2 ?_)⟩
    rw [← him]
    exact (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hR hx.1.2))
  obtain ⟨q, hql, hq⟩ := not_disjoint_iff.1 hd
  have hN : {r | M.centre r = u q ∧ (r ∈ S → q ∈ S)} ∈ 𝓝 q := by
    refine inter_mem (M.isCentre.eventually_const q hq) ?_
    by_cases hqS : q ∈ S
    · exact univ_mem' fun r _ => hqS
    · exact mem_of_superset (hS.isClosed.isOpen_compl.mem_nhds hqS) fun r hr h' => absurd h' hr
  have hnb := M.cover.insert_source_mem_nhds hq hql
  have hcv := M.cover.coord_eq l ⟨q, hql, hv.subset_boundary hq⟩
  have hstrip : ∀ x ∈ M.componentDomain S l, toC x ∈ closedStrip := fun x hx => by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1.1.1
  rcases hq with hq | hq
  · obtain ⟨R₀, hR₀⟩ := M.cover.region_bot l ⟨q, hql, hq⟩
    obtain ⟨R, hR⟩ := exists_high_bot hv hq (M.cover.chart l) hnb hcv hN
    refine ⟨|R| + |R₀|, fun x hx hlt => ?_⟩
    have hr : x.2 < R₀ := by
      have h := hx.1.2
      rw [chartPart, mem_preimage, hR₀] at h
      simpa [him] using h
    have hneg : x.2 < R := by
      rcases lt_abs.1 hlt with h | h
      · linarith [le_abs_self R₀, abs_nonneg R]
      · linarith [neg_abs_le R, abs_nonneg R₀]
    obtain ⟨-, hc, hmem⟩ := hR (toC x) (hstrip x hx) (by rwa [him])
    exact hc.trans (hu (hmem hx.2))
  · obtain ⟨R₀, hR₀⟩ := M.cover.region_top l ⟨q, hql, hq⟩
    obtain ⟨R, hR⟩ := exists_high_top hv hq (M.cover.chart l) hnb hcv hN
    refine ⟨|R| + |R₀|, fun x hx hlt => ?_⟩
    have hr : R₀ < x.2 := by
      have h := hx.1.2
      rw [chartPart, mem_preimage, hR₀] at h
      simpa [him] using h
    have hpos : R < x.2 := by
      rcases lt_abs.1 hlt with h | h
      · linarith [le_abs_self R, abs_nonneg R₀]
      · linarith [neg_abs_le R₀, abs_nonneg R]
    obtain ⟨-, hc, hmem⟩ := hR (toC x) (hstrip x hx) (by rwa [him])
    exact hc.trans (hu (hmem hx.2))

include hu hβa hη hp' hδ hδr hsmall hS in
/-- **The frames are bounded** where the cut-off function is not zero. -/
theorem exists_componentFrame_bound (l : Fin M.cover.size) :
    ∃ C : ℝ, ∀ x ∈ M.componentSet S l, ‖M.componentFrame hv hbd η b a l x‖ ≤ C := by
  by_cases hne : M.componentSet S l = ∅
  · exact ⟨0, by simp [hne]⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  have hl := M.disjoint_east_of_const hu hβa
    (M.cover.mem_nbhd (M.chartPoint_mem hx₀.1.1).1) hx₀.1.2
  obtain ⟨R, hR⟩ := M.exists_componentDomain_tail hu hv hS l
  -- the bounded part
  set K := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∩ (Complex.equivRealProdCLM ''
    ((M.cover.chart l).toFun '' (tsupport (M.cover.psi l) ∩ S ∩ (M.cover.chart l).source)))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (Complex.equivRealProdCLM.toHomeomorph.isClosed_image.2
      (M.cover.isClosed_image hv l ((isClosed_tsupport _).inter hS.isClosed)
        fun q hq => M.cover.psi_subset l hq.1))
  have hKsub : K ⊆ strip ∩ chartPart (M.cover.chart l) := by
    rintro x ⟨-, _, ⟨q, hq, rfl⟩, rfl⟩
    exact M.coord_mem hq.2
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((M.contDiffOn_componentFrame (b := b) (a := a) hv hbd hη hp' hδ hδr hsmall
      hl).continuousOn.mono hKsub)
  have hmemK : ∀ x ∈ M.componentSet S l, |x.2| ≤ R → x ∈ K := fun x hx h => by
    obtain ⟨hq, hco⟩ := M.chartPoint_mem hx.1.1
    refine ⟨⟨hx.1.1.1.1, abs_le.1 h⟩, toC x, ⟨_, ⟨⟨subset_tsupport _ hx.2, hx.1.2⟩, hq⟩, hco⟩, ?_⟩
    simp
  -- the tails
  by_cases htail : ∃ x₁ ∈ M.componentSet S l, R < |x₁.2|
  swap
  · push Not at htail
    exact ⟨C₁, fun x hx => hC₁ x (hmemK x hx (htail x hx))⟩
  obtain ⟨x₁, hx₁, hlt₁⟩ := htail
  set α₀ := M.cover.readingChart l a
  obtain ⟨O, K₀, hA, hKO, hEs, hE⟩ := (M.flat_data l hl).exponential
  have hα₀ : α₀ ∈ K₀ := by
    have h : M.cover.readingChart l (M.centre (chartPoint (M.cover.chart l) x₁)) ∈ K₀ :=
      hA hx₁.1.1
    rwa [show M.cover.readingChart l (M.centre (chartPoint (M.cover.chart l) x₁)) = α₀ by
      rw [hR x₁ hx₁.1 hlt₁]] at h
  set Φ : ℝ × ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ) := fibreChart (M.expMap l) fun _ => α₀
  have hΦ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => Φ q.1 q.2)
      (strip ×ˢ ball 0 M.radius) :=
    contDiffOn_fibreChart hEs hKO (fun _ _ => hα₀) contDiffOn_const
  have hDc := (TR.continuousOn_fibreDeriv TR.uniqueDiffOn_strip isOpen_ball hΦ).1
  set Q := (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) ×ˢ closedBall (0 : Fin 1 → ℂ) (δ / 2)
  have hQsub : Q ⊆ strip ×ˢ ball (0 : Fin 1 → ℂ) M.radius := fun q hq =>
    ⟨⟨hq.1.1, trivial⟩, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hq.2).trans_lt (by linarith))⟩
  have hinvc : ContinuousOn (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) =>
      (fderiv ℝ (Φ q.1) q.2).inverse.comp
        (scalarEquiv.symm.toContinuousLinearMap.comp (M.tangentChange b a l))) Q := by
    intro q hq
    obtain ⟨-, hd, -, hi⟩ := hE _ (fibreChart_mem hKO (fun _ _ => hα₀) (hQsub hq).1 (hQsub hq).2)
    obtain ⟨e, he⟩ : (fderiv ℝ (Φ q.1) q.2).IsInvertible :=
      isInvertible_fderiv_fibreChart (A := fun _ => α₀) hd hi
    have h0 : ContinuousAt (ContinuousLinearMap.inverse : ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → _)
        (fderiv ℝ (Φ q.1) q.2) := he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact (h0.comp_continuousWithinAt (f := fun q : (ℝ × ℝ) × (Fin 1 → ℂ) =>
      fderiv ℝ (Φ q.1) q.2) ((hDc.mono hQsub) q hq)).clm_comp continuousWithinAt_const
  obtain ⟨C₂, hC₂⟩ := ((isCompact_Icc.prod isCompact_singleton).prod
    (isCompact_closedBall _ _)).exists_bound_of_continuousOn hinvc
  refine ⟨max C₁ C₂, fun x hx => ?_⟩
  by_cases hlt : R < |x.2|
  · refine le_trans (le_of_eq (congrArg norm ?_))
      ((hC₂ ((x.1, 0), CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)
        ⟨⟨hx.1.1.1.1, rfl⟩, mem_closedBall_zero_iff.2 (hsmall l x)⟩).trans (le_max_right _ _))
    have hev : M.fibre l x =ᶠ[𝓝 (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x)]
        Φ (x.1, 0) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds (M.reading_mem_ball hv hbd hδ hδr hsmall l x))
        fun y hy => (M.fibre_flat hl hx.1.1 (mem_ball_zero_iff.1 hy)).trans (by
          simp only [Φ, fibreChart, map_eq, hR x hx.1 hlt, α₀])
    rw [componentFrame, hev.fderiv_eq]
  · exact (hC₁ x (hmemK x hx (not_lt.1 hlt))).trans (le_max_left _ _)

end CurveModel

end BorderedFloer.Strips
