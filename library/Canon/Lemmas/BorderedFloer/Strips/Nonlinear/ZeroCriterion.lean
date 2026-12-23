/-
When the glued equation of a model vanishes.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.GluedZero
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelChange

/-!
# The criterion for zeros of a model

For parameters and families near a reference, with values glued by the frames of values at the
reference, glued values that are those of the equation of a model where charts overlap vanish
exactly when in every chart they vanish almost everywhere where the cut-off function is not zero:
moved to one chart the equations of the others are there close to that of the chart, uniformly on
the compact overlaps.

## Main results

* `BorderedFloer.Strips.SourceCover.eventually_norm_valueFrame_change_le`: frames of values nearly
  invert the changes of coefficients close to their structures.
* `BorderedFloer.Strips.CurveModel.combineValue_eq_zero_iff`: the criterion for frames of values
  close to the changes of the equation.
* `BorderedFloer.Strips.CurveModel.eventually_combineValue_eq_zero_iff`: near a reference.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

namespace SourceCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}
  (C : SourceCover H u v Pm Pp E r) (hv : IsStripMap v Pm Pp)
  {L : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

include hv in
/-- **Frames of values nearly invert nearby changes.**  Coefficients which at a point of a space of
parameters are a field of fibre structures have near it, on the overlaps of the cut-off functions,
changes that the frames of values built from that field invert up to half. -/
theorem eventually_norm_valueFrame_change_le (hL : C.IsFrame L)
    {K : Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hK : C.IsFibreStructure L K)
    {i j : Fin C.size} (hij : i ≠ j)
    (hO : ∀ q ∈ tsupport (C.psi i) ∩ tsupport (C.psi j),
      q ∈ ((C.chart i).source ∩ (C.chart j).source) \ E)
    {Θ : Type*} [TopologicalSpace Θ] {θ₀ : Θ}
    {a : Θ → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (ha : ∀ q : ↥(tsupport (C.psi i) ∩ tsupport (C.psi j)), ContinuousAt
      (fun w : Θ × ↥(tsupport (C.psi i) ∩ tsupport (C.psi j)) => a w.1 w.2) (θ₀, q))
    (ha₀ : ∀ q ∈ tsupport (C.psi i) ∩ tsupport (C.psi j), a θ₀ q = K j q) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ q ∈ tsupport (C.psi i) ∩ tsupport (C.psi j),
      ‖(C.valueFrame L K i j q).comp
          (((C.changeDeriv j i q).re • ContinuousLinearMap.id ℝ _ -
            (C.changeDeriv j i q).im • a θ q).comp (L j i q)) -
        ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ ≤ 1 / 2 := by
  have hL' := isFrame_valueFrame hv hL hK
  let O := tsupport (C.psi i) ∩ tsupport (C.psi j)
  have : CompactSpace O := isCompact_iff_compactSpace.1
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
  let g : Θ × O → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun w =>
    (C.valueFrame L K i j w.2.1).comp
      (((C.changeDeriv j i w.2.1).re • ContinuousLinearMap.id ℝ _ -
        (C.changeDeriv j i w.2.1).im • a w.1 w.2).comp (L j i w.2.1))
  have hg : ∀ q : O, ContinuousAt g (θ₀, q) := fun q => by
    have hL1 : Continuous fun q : O => C.valueFrame L K i j q.1 :=
      (hL'.smooth i j).continuousOn.comp_continuous continuous_subtype_val
        fun q => ⟨(hO q.1 q.2).1, (hO q.1 q.2).2⟩
    have hL2 : Continuous fun q : O => L j i q.1 :=
      (hL.smooth j i).continuousOn.comp_continuous continuous_subtype_val
        fun q => ⟨⟨(hO q.1 q.2).1.2, (hO q.1 q.2).1.1⟩, (hO q.1 q.2).2⟩
    have hc : Continuous fun q : O => C.changeDeriv j i q.1 :=
      ((C.chartChange_spec j i).1.deriv
        (C.chartChange j i).open_source).continuousOn.comp_continuous
        ((C.chart j).continuousOn_toFun.comp_continuous continuous_subtype_val
          fun q => (hO q.1 q.2).1.2)
        fun q => ((C.chartChange_spec j i).2.2.1 _ ⟨(hO q.1 q.2).1.2, (hO q.1 q.2).1.1⟩).1
    exact (hL1.comp continuous_snd).continuousAt.clm_comp
      ((((Complex.continuous_re.comp (hc.comp continuous_snd)).continuousAt.smul
        continuousAt_const).sub
        ((Complex.continuous_im.comp (hc.comp continuous_snd)).continuousAt.smul (ha q))).clm_comp
          (hL2.comp continuous_snd).continuousAt)
  have hg0 : ∀ q : O, g (θ₀, q) = ContinuousLinearMap.id ℝ _ := fun q => by
    obtain ⟨⟨hqi, hqj⟩, hqE⟩ := hO q.1 q.2
    have h1 : ((C.changeDeriv j i q.1).re • ContinuousLinearMap.id ℝ _ -
        (C.changeDeriv j i q.1).im • a θ₀ q.1).comp (L j i q.1) = C.valueFrame L K j i q.1 := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [ha₀ q.1 q.2, valueFrame_apply hL hqj]
      simp [hK.intertwine j i hij.symm q.1 ⟨⟨hqj, hqi⟩, hqE⟩]
    simp only [g, h1]
    rw [C.frame_comp hL' hqi hqj hqi, hL'.self i q.1 hqi]
  have hev : ∀ᶠ θ in 𝓝 θ₀, ∀ q ∈ (univ : Set O),
      ‖g (θ, q) - ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ ≤ 1 / 2 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun q _ =>
      ((hg q).sub continuousAt_const).norm.eventually (eventually_le_nhds (by
        show ‖g (θ₀, q) - ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ < 1 / 2
        rw [hg0 q, sub_self, norm_zero]
        norm_num))
  filter_upwards [hev] with θ hθ q hq
  exact hθ ⟨q, hq⟩ (mem_univ _)

end SourceCover

namespace CurveModel

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

variable [BorderedRiemannSurface X] [CompactSpace X] [FiniteDimensional ℝ P] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

include hv in
omit [FiniteDimensional ℝ P] in
/-- The value of a family in the frame of a chart is that of its reading on the support of the
cut-off function. -/
theorem patch_eq_rep (hp' : p ≠ ⊤) (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
    (η : Fin M.cover.size → TR.StripSections 1 p) {i : Fin M.cover.size} {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hψ : q ∈ tsupport (M.cover.psi i)) :
    CR.rep (combine (M.cover.reading hv hL) p η i)
        (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) =
      M.cover.patch (M.cover.frameChange M.centre) η i q := by
  rw [M.cover.rep_reading hv hL hp' η i hq,
    (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q hψ).self_of_nhds, one_smul]

omit [FiniteDimensional ℝ P] [BorderedRiemannSurface X] [CompactSpace X] in
/-- Two different charts share no puncture in the supports of their cut-off functions. -/
theorem overlap_mem {i j : Fin M.cover.size} (hij : i ≠ j) {q : X}
    (hi : q ∈ tsupport (M.cover.psi i)) (hj : q ∈ tsupport (M.cover.psi j)) :
    q ∈ ((M.cover.chart i).source ∩ (M.cover.chart j).source) \ E := by
  have hi' := M.cover.psi_subset i hi
  have hj' := M.cover.psi_subset j hj
  have hnp : q ∉ Pm ∪ Pp := fun hp => hij (M.cover.puncture_unique q (.inl hp) i j hi' hj')
  exact ⟨⟨(M.cover.source_eq i).symm.subset ⟨hi', hnp⟩, (M.cover.source_eq j).symm.subset
    ⟨hj', hnp⟩⟩, M.cover.notMem_east hij hi' hj'⟩

omit [FiniteDimensional ℝ P] in
/-- **The criterion for values.**  For readings below a change radius, values that are those of
the equation of the model where charts overlap and frames of values that are close to inverting the
changes of the equation there, the glued values vanish exactly when in every chart they vanish
almost everywhere where the cut-off function is not zero. -/
theorem combineValue_eq_zero_iff (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ)
    (hc : c < δ) :
    ∀ L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
    ∀ hL' : M.cover.IsFrame L',
    ∀ b ∈ M.domain, M.data.IsRegular b.2 →
    (∀ q ∉ Pm ∪ Pp, (M.data.deform b.2 q).re ∈ Icc (0 : ℝ) 1) →
    ∀ η : Fin M.cover.size → TR.StripSections 1 p,
    (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c) →
    (∀ i j, i ≠ j → ∀ q ∈ tsupport (M.cover.psi i) ∩ tsupport (M.cover.psi j),
      ‖(L' i j q).comp (M.changeMap j i b q
          (M.cover.patch (M.cover.frameChange M.centre) η j q)) -
        ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ ≤ 1 / 2) →
    ∀ (F : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip))
      (f : Fin M.cover.size → ℝ × ℝ → Fin 1 → ℂ),
    (∀ i, F i =ᵐ[volume.restrict strip] f i) →
    (∀ i j, i ≠ j → ∀ x, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      f i x = TR.jetExpr (M.lead i) (M.zero i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x)) →
    (combineValue (M.cover.gluing hv hL') p F = 0 ↔
      ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
        M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 → f i x = 0) := by
  classical
  intro L' hL' b hb hreg hre η hη hclose F f hF hagree
  have hL := M.isFrame hbd hv
  let r := combine (M.cover.reading hv hL) p η
  let e := fun (i : Fin M.cover.size) (x : ℝ × ℝ) =>
    TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet (r i) x)
  refine M.cover.combineValue_eq_zero_iff hv hL' hp' hF fun i j hij => ?_
  have hji := M.jetExpr_change_of_point hv hbd hp' hδ.le_radius hδ.point_change hb hreg hre η
    (fun l x _ => (hη l x).trans_lt hc) hij.symm
  let τ := M.cover.reading hv hL i j
  let good := fun y : ℝ × ℝ => toC y ∈ (M.cover.chart j).target →
    M.cover.psi j (chartPoint (M.cover.chart j) y) ≠ 0 →
    M.cover.psi i (chartPoint (M.cover.chart j) y) ≠ 0 →
    e j y = M.changeMap j i b (chartPoint (M.cover.chart j) y)
      (M.cover.patch (M.cover.frameChange M.centre) η j (chartPoint (M.cover.chart j) y))
      (e i (holoMap (M.cover.chartChange j i) y))
  have hgood : (fun y => if good y then (0 : ℝ) else 1) =ᵐ[volume.restrict strip] fun _ => 0 :=
    hji.mono fun y hy => if_pos hy
  filter_upwards [τ.ae_comp_of_mem_region hgood, ae_restrict_mem_interior] with x hx hxi hxt hψi hψj
  set q := chartPoint (M.cover.chart i) x
  have hqi : q ∈ (M.cover.chart i).source := (M.cover.chart i).map_target' hxt
  have hqj : q ∈ (M.cover.chart j).source :=
    M.cover.mem_source hqi (M.cover.psi_subset j (subset_tsupport _ hψj))
  have hone : ∀ {l : Fin M.cover.size}, M.cover.psi l q ≠ 0 → M.cover.plateau l q = 1 :=
    fun {l} h => (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one l) q
      (subset_tsupport _ h)).self_of_nhds
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [show (M.cover.chart i).toFun q = toC x from (M.cover.chart i).right_inv' hxt,
      ContinuousLinearEquiv.apply_symm_apply]
  have hmult : τ.mult x = M.cover.frameChange M.centre i j q := by
    show (M.cover.transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j).mult x = _
    rw [M.cover.transfer_mult hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j
      (interior_subset hxi), chartField_of_mem _ _ hxt]
    show (M.cover.plateau i q * M.cover.plateau j q) • M.cover.frameChange M.centre i j q = _
    rw [hone hψi, hone hψj, one_mul, one_smul]
  have hxr : x ∈ τ.region := τ.mem_region hxi (subset_tsupport _ (by
    rw [Function.mem_support, hmult]
    intro h0
    have h := congrArg (fun T : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => T (fun _ => 1) 0)
      (M.cover.frame_comp hL hqj hqi hqj)
    simp [h0] at h))
  have hmap : τ.map = M.cover.chartChange i j :=
    M.cover.transfer_map hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j
  have hy : holoMap (M.cover.chartChange i j) x =
      Complex.equivRealProdCLM ((M.cover.chart j).toFun q) := by
    rw [← hxq]
    exact M.cover.holoMap_chartChange hqi hqj
  have hyq : chartPoint (M.cover.chart j) (holoMap (M.cover.chartChange i j) x) = q := by
    rw [hy]
    exact M.chartPoint_coord hqj
  have hxy : holoMap (M.cover.chartChange j i) (holoMap (M.cover.chartChange i j) x) = x := by
    rw [hy, M.cover.holoMap_chartChange hqj hqi, hxq]
  have hg : good (holoMap (M.cover.chartChange i j) x) := by
    by_contra h
    have h1 := hx hxr
    rw [hmap] at h1
    simp [h] at h1
  have hyt : toC (holoMap (M.cover.chartChange i j) x) ∈ (M.cover.chart j).target := by
    rw [hy, show toC (Complex.equivRealProdCLM _) = _ from
      ContinuousLinearEquiv.symm_apply_apply _ _]
    exact (M.cover.chart j).map_source' hqj
  have hEq := hg hyt (by rw [hyq]; exact hψj) (by rw [hyq]; exact hψi)
  rw [hyq, hxy] at hEq
  show ‖L' i j q (f j (holoMap (M.cover.chartChange i j) x)) - f i x‖ ≤ ‖f i x‖ / 2
  rw [hagree i j hij x hxt hψi hψj, hagree j i hij.symm _ hyt (by rw [hyq]; exact hψj)
    (by rw [hyq]; exact hψi)]
  show ‖L' i j q (e j (holoMap (M.cover.chartChange i j) x)) - e i x‖ ≤ ‖e i x‖ / 2
  rw [hEq, ← ContinuousLinearMap.comp_apply]
  refine le_trans (le_of_eq ?_) ((ContinuousLinearMap.le_of_opNorm_le _
    (hclose i j hij q ⟨subset_tsupport _ hψi, subset_tsupport _ hψj⟩) (e i x)).trans
      (le_of_eq (by ring)))
  simp

omit [FiniteDimensional ℝ P] in
/-- **Near a reference below a change radius.**  With the values glued by the frames of fibre
structures that are the leading coefficients of the reference on the supports of the cut-off
functions, all nearby parameters and families are in the domain, and there the criterion holds
for all values that are those of the equation of the model where charts overlap. -/
theorem eventually_combineValue_eq_zero_iff (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) :
    ∀ η₀ : Fin M.cover.size → TR.StripSections 1 p,
    (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c) →
    ∀ K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
    ∀ hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K,
    (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) η₀ i q) = K i q) →
    ∀ᶠ z in 𝓝 (M.base, η₀),
      z ∈ gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius) ∧
      ∀ (F : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip))
        (f : Fin M.cover.size → ℝ × ℝ → Fin 1 → ℂ),
      (∀ i, F i =ᵐ[volume.restrict strip] f i) →
      (∀ i j, i ≠ j → ∀ x, toC x ∈ (M.cover.chart i).target →
        M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
        M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
        f i x = TR.jetExpr (M.lead i) (M.zero i) x
          (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x)) →
      (combineValue
          (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)) p F = 0 ↔
        ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
          M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 → f i x = 0) := by
  classical
  intro η₀ hη₀ K hK hKeq
  -- a bound for the nearby readings
  let c' : ℝ := (max c 0 + δ) / 2
  have hc0 : max c 0 < δ := max_lt hc hδ.pos
  have hc' : c' < δ := by simp only [c']; linarith
  have hcc' : max c 0 < c' := by simp only [c']; linarith
  have hL := M.isFrame hbd hv
  have hL' := SourceCover.isFrame_valueFrame hv hL hK
  let L' := M.cover.valueFrame (M.cover.frameChange M.centre) K
  -- the readings as bounded maps of the parameter and the family
  let val := fun (j : Fin M.cover.size)
      (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) =>
    TR.stripEval hp hp' (readAt (M.cover.reading hv hL) j z).2
  have hval : ∀ j, Continuous (val j) := fun j =>
    (TR.stripEval hp hp').continuous.comp
      (continuous_snd.comp (readAt (M.cover.reading hv hL) j).continuous)
  have hsmall : ∀ᶠ z in 𝓝 (M.base, η₀), ∀ j, ‖val j z‖ ≤ c' := by
    refine eventually_all.2 fun j => ((hval j).norm.continuousAt.eventually
      (eventually_le_nhds (lt_of_le_of_lt ?_ hcc')))
    exact (BoundedContinuousFunction.norm_le (le_max_right c 0)).2 fun x =>
      (TR.stripEval_apply hp hp' _ x).symm ▸ (hη₀ j _).trans (le_max_left c 0)
  have hclose : ∀ i j, i ≠ j → ∀ᶠ z in 𝓝 (M.base, η₀),
      ∀ q ∈ tsupport (M.cover.psi i) ∩ tsupport (M.cover.psi j),
        ‖(L' i j q).comp (M.changeMap j i z.1 q
            (M.cover.patch (M.cover.frameChange M.centre) z.2 j q)) -
          ContinuousLinearMap.id ℝ (Fin 1 → ℂ)‖ ≤ 1 / 2 := fun i j hij => by
    let O := tsupport (M.cover.psi i) ∩ tsupport (M.cover.psi j)
    have hO : ∀ q ∈ O, q ∈ ((M.cover.chart i).source ∩ (M.cover.chart j).source) \ E :=
      fun q hq => M.overlap_mem hij hq.1 hq.2
    have hpatch : ∀ z (q : O), val j z (Complex.equivRealProdCLM ((M.cover.chart j).toFun q.1)) =
        M.cover.patch (M.cover.frameChange M.centre) z.2 j q.1 := fun z q => by
      rw [TR.stripEval_apply, TR.stripClamp_of_mem (M.coord_mem (hO q.1 q.2).1.2).1,
        readAt_apply]
      exact M.patch_eq_rep hv hp' hL z.2 (hO q.1 q.2).1.2 q.2.2
    have hco : Continuous fun q : O => Complex.equivRealProdCLM ((M.cover.chart j).toFun q.1) :=
      Complex.equivRealProdCLM.continuous.comp ((M.cover.chart j).continuousOn_toFun.comp_continuous
        continuous_subtype_val fun q => (hO q.1 q.2).1.2)
    have key := M.cover.eventually_norm_valueFrame_change_le hv hL hK hij hO
      (θ₀ := (M.base, η₀))
      (a := fun (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) q =>
        M.lead j (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))
          (z.1, M.cover.patch (M.cover.frameChange M.centre) z.2 j q))
    refine (key (fun q => ?_) fun q hq => hKeq j q (hO q hq).1.2 hq.2 (hO q hq).2).mono
      fun z h q hq => by
        simp only [changeMap]
        exact h q hq
    have hw : ContinuousAt
        (fun w : ((P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) × O =>
          val j w.1 (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)))
        ((M.base, η₀), q) :=
      (continuous_eval.comp (((hval j).comp continuous_fst).prodMk
        (hco.comp continuous_snd))).continuousAt
    let x₀ := Complex.equivRealProdCLM ((M.cover.chart j).toFun q.1)
    have hv0 : val j (M.base, η₀) x₀ ∈ ball (0 : Fin 1 → ℂ) M.radius := by
      rw [mem_ball_zero_iff, TR.stripEval_apply]
      exact (hη₀ j _).trans_lt (hc.trans_le hδ.le_radius)
    have h1 := (M.isSmoothStripCoeff j).contDiffOn_lead.continuousOn (x₀, M.base, _)
      ⟨(M.coord_mem (hO q.1 q.2).1.2).1, M.isOpen_domain.2, hv0⟩
    refine ContinuousAt.congr (f := fun w :
        ((P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) × O =>
      M.lead j (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1))
        (w.1.1, val j w.1 (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)))) ?_
      (Eventually.of_forall fun w => congrArg (fun y => M.lead j
        (Complex.equivRealProdCLM ((M.cover.chart j).toFun w.2.1)) (w.1.1, y)) (hpatch w.1 w.2))
    refine ContinuousWithinAt.tendsto h1 |>.comp (tendsto_nhdsWithin_iff.2
      ⟨((hco.comp continuous_snd).continuousAt.prodMk
        ((continuous_fst.comp continuous_fst).continuousAt.prodMk hw)).tendsto, ?_⟩)
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually_mem
      (M.isOpen_domain.1.mem_nhds M.isOpen_domain.2),
      hw.eventually_mem (isOpen_ball.mem_nhds hv0)] with w h2 h3
    exact ⟨(M.coord_mem (hO w.2.1 w.2.2).1.2).1, h2, h3⟩
  have hdom : ∀ᶠ z in 𝓝 (M.base, η₀), z.1 ∈ M.domain ∧ M.data.IsRegular z.1.2 ∧
      ∀ q ∉ Pm ∪ Pp, (M.data.deform z.1.2 q).re ∈ Icc (0 : ℝ) 1 := by
    refine (continuous_fst.tendsto (M.base, η₀)).eventually ((M.isOpen_domain.1.eventually_mem
      M.isOpen_domain.2).and (continuous_snd.continuousAt.eventually
        (p := fun b => M.data.IsRegular b ∧ ∀ q ∉ Pm ∪ Pp, (M.data.deform b q).re ∈ Icc (0 : ℝ) 1)
        (M.data.eventually_regular.and (M.data.eventually_re_deform_mem hv))))
  filter_upwards [hdom, hsmall, eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_all.2 fun hij : i ≠ j => hclose i j hij] with z ⟨hb, hreg, hre⟩ hsm hcl
  have hb' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv hL) p z.2 i) x‖ ≤ c' := fun i x =>
    (TR.norm_rep_le_stripEval hp hp' _ x).trans (hsm i)
  exact ⟨mem_gluedDomain_of_bound hb (fun _ => hc'.trans_le hδ.le_radius) hb',
    fun F f hF hagree => M.combineValue_eq_zero_iff hv hbd hp' hδ hc' L' hL' z.1 hb hreg hre z.2
      hb' hcl F f hF hagree⟩

end CurveModel

end BorderedFloer.Strips
