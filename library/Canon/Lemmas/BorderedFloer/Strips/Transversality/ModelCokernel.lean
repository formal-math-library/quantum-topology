/-
The cokernel of the derivative of a model along the components of a curve.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.FiniteParameters
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Cokernel
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelTests

/-!
# The cokernel of a model

A functional on glued values vanishes once it kills the classes of the test maps of the parts of
the charts where their cut-off functions are not zero, and so once it kills those of the parts
over each component of the source.  Over a component on which the surface projection of the curve
is not constant it does, if it kills the derivative of the glued equation in the sections and in
every direction of perturbation.  A Fredholm operator whose range is not killed together with the
values in the directions by any functional but zero is completed by finitely many of them.

## Main results

* `BorderedFloer.Strips.exists_directions_complete`: finitely many directions.
* `BorderedFloer.Strips.SourceCover.eq_zero_of_chart_tests`: test maps are enough.
* `BorderedFloer.Strips.CurveModel.eq_zero_of_component`: components that are not constant.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface
open Complex (I)

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- **Finitely many directions.**  A Fredholm operator whose range is killed together with given
values by no functional but zero is completed by finitely many of these values. -/
theorem exists_directions_complete {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace W] [CompleteSpace L] {T : W →L[ℝ] L}
    (hT : T.IsFredholm) {ι : Type*} (B : ι → L)
    (h : ∀ Λ : L →L[ℝ] ℝ, (∀ ξ, Λ (T ξ) = 0) → (∀ i, Λ (B i) = 0) → Λ = 0) :
    ∃ (m : ℕ) (Y : Fin m → ι), ∀ l, ∃ (c : Fin m → ℝ) (ξ : W), T ξ + ∑ i, c i • B (Y i) = l := by
  classical
  obtain ⟨s, hs⟩ := ParametrisedTransversality.exists_directions_at hT
    (Finsupp.linearCombination ℝ B) fun Λ hΛT hΛB =>
    h Λ hΛT fun i => by simpa using hΛB (Finsupp.single i 1)
  let t : Finset ι := s.biUnion fun q => q.support
  refine ⟨t.card, fun i => (t.equivFin.symm i : ι), fun l => ?_⟩
  have hspan : Submodule.span ℝ (Finsupp.linearCombination ℝ B '' (s : Set (ι →₀ ℝ))) ≤
      Submodule.span ℝ (range fun i => B (t.equivFin.symm i : ι)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [Finsupp.linearCombination_apply, SetLike.mem_coe]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨t.equivFin ⟨i, Finset.mem_biUnion.2 ⟨q, hq, hi⟩⟩,
      by simp only [Equiv.symm_apply_apply]⟩
  obtain ⟨y, ⟨ξ, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1
    (show l ∈ (T : W →L[ℝ] L).range ⊔ _ from hs ▸ Submodule.mem_top)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan hz)
  exact ⟨c, ξ, congrArg _ hc⟩

open Linear

namespace SourceCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X}
  {r : ℝ} {d : ℕ} (C : SourceCover H u v Pm Pp E r) (hv : IsStripMap v Pm Pp)
  {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : C.IsFrame L)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

include hv in
/-- A test map of the open strip cut off by a cut-off function is a limit of test maps of the
part where that function is not zero. -/
private theorem exists_tests_near (j : Fin C.size) {Ω : Set ℂ}
    (hΩ : ∀ x ∈ interior strip, toC x ∈ (C.chart j).target →
      C.psi j (chartPoint (C.chart j) x) ≠ 0 → toC x ∈ Ω)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ openStrip) :
    Continuous (fun x => chartField (C.chart j) (C.psi j) x • f x) ∧
      ∀ ε > (0 : ℝ), ∃ g : continuousTests (Fin d → ℂ) Ω, ∀ x ∈ strip,
        ‖chartField (C.chart j) (C.psi j) x • f x - (g : ℂ → Fin d → ℂ) (toC x)‖ ≤ ε * ‖f x‖ := by
  set χ := chartField (C.chart j) (C.psi j)
  have hχ : ContinuousOn χ strip :=
    (contDiffOn_chartField (V := ℝ) hv _ (C.disjoint_source j)
      (C.isClosed_image hv j (isClosed_tsupport (C.psi j)) (C.psi_subset j))
      (fun q hq => image_eq_zero_of_notMem_tsupport hq)
      (C.psi j).contMDiff.contMDiffOn).continuousOn
  have hos : (openStrip : Set (ℝ × ℝ)) = interior strip := by
    show _ = interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    rw [CR.interior_strip]
    rfl
  have hfi : tsupport f ⊆ interior strip := hfs.trans hos.subset
  have hcont : ∀ {φ : ℝ → ℝ}, Continuous φ → Continuous fun x => φ (χ x) • f x := fun {φ} hφ => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport f
    · exact (hφ.continuousAt.comp (hχ.continuousAt (mem_interior_iff_mem_nhds.1 (hfi hx)))).smul
        hf.continuousAt
    · refine continuousAt_const.congr (f := fun _ => (0 : Fin d → ℂ)) ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  refine ⟨hcont continuous_id, fun ε hε => ?_⟩
  have hg := hcont (φ := fun t => max (t - ε) 0) (by fun_prop)
  set K : Set (ℝ × ℝ) := tsupport f ∩ χ ⁻¹' Ici ε
  have hK : IsCompact K := hfc.of_isClosed_subset
    ((hχ.mono (hfi.trans interior_subset)).preimage_isClosed_of_isClosed (isClosed_tsupport f)
      isClosed_Ici) inter_subset_left
  let g : ℂ → Fin d → ℂ := fun z =>
    max (χ (Complex.equivRealProdCLM z) - ε) 0 • f (Complex.equivRealProdCLM z)
  have hsupp : Function.support g ⊆ Complex.equivRealProdCLM ⁻¹' K := fun z hz => by
    refine ⟨subset_tsupport _ fun h0 => hz (by simp only [g, h0, smul_zero]), ?_⟩
    by_contra hlt
    have hlt' : χ (Complex.equivRealProdCLM z) < ε := by simpa using hlt
    exact hz (by simp only [g]; rw [max_eq_right (by linarith), zero_smul])
  have hKc : IsCompact (Complex.equivRealProdCLM ⁻¹' K) :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 hK
  have hts : tsupport g ⊆ Complex.equivRealProdCLM ⁻¹' K := closure_minimal hsupp hKc.isClosed
  have hKΩ : Complex.equivRealProdCLM ⁻¹' K ⊆ Ω := fun z hz => by
    have hne : 0 < χ (Complex.equivRealProdCLM z) := hε.trans_le hz.2
    by_cases hzt : toC (Complex.equivRealProdCLM z) ∈ (C.chart j).target
    · have := hΩ _ (hfi hz.1) hzt (by
        rw [show χ _ = _ from chartField_of_mem _ _ hzt] at hne
        exact hne.ne')
      rwa [show toC (Complex.equivRealProdCLM z) = z from
        ContinuousLinearEquiv.symm_apply_apply _ _] at this
    · rw [show χ _ = _ from chartField_of_notMem _ _ hzt] at hne
      exact absurd hne (lt_irrefl 0)
  refine ⟨⟨g, hg.comp Complex.equivRealProdCLM.continuous,
    hKc.of_isClosed_subset (isClosed_tsupport g) hts, hts.trans hKΩ⟩, fun x _ => ?_⟩
  have hχ0 : 0 ≤ χ x := by
    by_cases hxt : toC x ∈ (C.chart j).target
    · rw [show χ x = _ from chartField_of_mem _ _ hxt]
      exact C.psi.nonneg j _
    · rw [show χ x = _ from chartField_of_notMem _ _ hxt]
  show ‖χ x • f x - g (toC x)‖ ≤ _
  simp only [g, ContinuousLinearEquiv.apply_symm_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
  · rcases le_total (χ x - ε) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · linarith [le_max_left (χ x - ε) 0]

/-- **Test maps are enough.**  A functional that kills the classes of the test maps of the parts
where the cut-off functions are not zero kills all glued values. -/
theorem eq_zero_of_chart_tests (hp : p ≠ ⊤)
    (Λ : (Fin C.size → Lp (Fin d → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    {Ω : Fin C.size → Set ℂ}
    (hΩ : ∀ j, ∀ x ∈ interior strip, toC x ∈ (C.chart j).target →
      C.psi j (chartPoint (C.chart j) x) ≠ 0 → toC x ∈ Ω j)
    (h : ∀ j f, Λ (combineValue (C.system hv hL).glue p (Pi.single j (testValue p (Ω j) f))) = 0)
    {η : Fin C.size → Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hη : η ∈ (C.system hv hL).values p) : Λ η = 0 := by
  have hprod : IsProduct (C.gluing hv hL) (C.reading hv hL) (C.system hv hL).glue :=
    C.isProduct_transfer hv hL C.isWeight_psi C.isWeight_psi C.isWeight_plateau C.isWeight_plateau
      fun q => by simpa only [mul_comm] using C.sum_plateau_mul_psi q
  -- on one chart
  have hone : ∀ j, Λ.comp ((combineValue (C.gluing hv hL) p).comp
      (ContinuousLinearMap.single ℝ
        (fun _ : Fin C.size => Lp (Fin d → ℂ) p (volume.restrict strip)) j)) = 0 := fun j => by
    refine eq_zero_of_openStrip_tests hp fun f hfc hfs hfo hfm => ?_
    obtain ⟨hgc, hnear⟩ := C.exists_tests_near hv j (hΩ j) hfc hfs hfo
    have hgm : MemLp (fun x => chartField (C.chart j) (C.psi j) x • f x) p
        (volume.restrict strip) := (hgc.memLp_of_hasCompactSupport
      (hfs.mono' fun x hx => subset_tsupport _ fun h0 => hx (by simp [h0]))).restrict _
    show Λ (combineValue (C.gluing hv hL) p (Pi.single j (hfm.toLp f))) = 0
    rw [C.gluing_single_eq_glue_single hv hL hp j (G := hgm.toLp _) (by
      filter_upwards [hgm.coeFn_toLp, hfm.coeFn_toLp] with x h1 h2
      rw [h1, h2])]
    set T := Λ.comp ((combineValue (C.system hv hL).glue p).comp
      (ContinuousLinearMap.single ℝ
        (fun _ : Fin C.size => Lp (Fin d → ℂ) p (volume.restrict strip)) j))
    show T (hgm.toLp _) = 0
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨g, hg⟩ := hnear (ε / (‖T‖ * ‖hfm.toLp f‖ + 1)) (by positivity)
    have hTg : T (testValue p (Ω j) g) = 0 := h j g
    have hd : ‖hgm.toLp _ - testValue p (Ω j) g‖ ≤
        ε / (‖T‖ * ‖hfm.toLp f‖ + 1) * ‖hfm.toLp f‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (hgm.toLp _) (testValue p (Ω j) g), hgm.coeFn_toLp,
        coeFn_testValue (p := p) g, hfm.coeFn_toLp, CR.ae_mem_strip] with x h1 h2 h3 h4 hx
      rw [h1, Pi.sub_apply, h2, h3, h4]
      exact hg x hx
    have h1 := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg T))
    rw [map_sub, hTg, sub_zero] at h1
    refine h1.trans ?_
    rw [zero_add, ← mul_assoc, mul_comm ‖T‖, mul_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rw [← ((C.system hv hL).mem_values_iff hp).1 hη, ← combineValue_comp_combineValue hp hprod,
    ContinuousLinearMap.comp_apply, ← Finset.univ_sum_single (combineValue (C.reading hv hL) p η),
    map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ =>
    DFunLike.congr_fun (hone j) (combineValue (C.reading hv hL) p η j)

end SourceCover

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The part of the coordinates of a chart over a component where its cut-off function is not
zero. -/
def componentPart (q₀ : X) (i : Fin M.cover.size) : Set ℂ :=
  Complex.equivRealProdCLM ⁻¹' M.weightPart i ∩
    (M.cover.chart i).invFun ⁻¹' connectedComponent q₀

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- It lies in the region of the chart inside the strip. -/
theorem componentPart_subset (q₀ : X) (i : Fin M.cover.size) :
    M.componentPart q₀ i ⊆ (M.cover.chart i).region ∩ StripCover.openStrip := fun z hz => by
  have h1 : Complex.equivRealProdCLM z ∈ interior strip ∩ chartPart (M.cover.chart i) := hz.1.1.1
  refine ⟨?_, ?_⟩
  · have h2 : toC (Complex.equivRealProdCLM z) ∈ (M.cover.chart i).region := h1.2
    rwa [show toC (Complex.equivRealProdCLM z) = z from
      ContinuousLinearEquiv.symm_apply_apply _ _] at h2
  · simpa [StripCover.openStrip, complexStrip] using mem_interior_strip_iff.1 h1.1

omit [CompactSpace X] in
/-- It is open. -/
theorem isOpen_componentPart (q₀ : X) (i : Fin M.cover.size) : IsOpen (M.componentPart q₀ i) :=
  ((M.cover.chart i).continuousOn_invFun.mono fun z hz => (M.cover.chart i).isOpen_inner.2
      (M.componentPart_subset (((M.cover.chart i).invFun z)) i ⟨hz, mem_connectedComponent⟩)
    ).isOpen_inter_preimage
    ((M.isOpen_weightPart i).preimage Complex.equivRealProdCLM.continuous)
    (BorderedRiemannSurface.isOpen_connectedComponent q₀)

variable {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure η))
  (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
    H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v) (hJp : J p₀ = Js)
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))

include hv hbd hK hp' hδ hδr hsmall in
/-- On a part where the cut-off function is not zero the leading coefficient squares to minus
one. -/
private theorem linLead_sq (q₀ : X) (i : Fin M.cover.size) {z : ℂ}
    (hz : z ∈ M.componentPart q₀ i) (w : Fin 1 → ℂ) :
    TR.linLead (M.lead i) (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
      (Complex.equivRealProdCLM z)
      (TR.linLead (M.lead i) (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
        (Complex.equivRealProdCLM z) w) = -w := by
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hz.1.1
  set q := chartPoint (M.cover.chart i) (Complex.equivRealProdCLM z)
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = Complex.equivRealProdCLM z := by
    rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
  have hpq : CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i)
      (Complex.equivRealProdCLM z) = M.cover.patch (M.cover.frameChange M.centre) η i q := by
    rw [← hxq]
    exact M.patch_eq_rep hv hp' (M.isFrame hbd hv) η hq (subset_tsupport _ hz.1.2)
  have hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius := by
    rw [← hpq]
    exact (hsmall i _).trans_lt (by linarith)
  have hlead : TR.linLead (M.lead i) (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
      (Complex.equivRealProdCLM z) = M.valueStructure η i q := by
    rw [TR.linLead, readAt_apply, hpq, ← hxq]
    exact M.lead_eq_valueStructure hv hq hqE (by rw [hxq]; exact (M.cutoff_eq_one hxs hz.1.2).1) hw
  rw [hlead]
  exact hK.sq i q ⟨hq, hqE⟩ w

include hv hbd hδ hδr hsmall in
/-- The inverse of the fibre derivative along the readings is continuous and onto. -/
private theorem fibreInverse_facts (q₀ : X) (i : Fin M.cover.size) :
    let Φ : ℂ → ℂ →L[ℝ] (Fin 1 → ℂ) := fun z =>
      (fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i)
          (Complex.equivRealProdCLM z))).inverse.comp scalarEquiv.symm.toContinuousLinearMap
    ContinuousOn Φ (M.componentPart q₀ i) ∧
      ∀ z ∈ M.componentPart q₀ i, Function.Surjective (Φ z) ∧
        ∀ c, fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
          (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i)
            (Complex.equivRealProdCLM z)) (Φ z c) = scalarEquiv.symm c := by
  intro Φ
  set ξ := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
  have hball : ∀ x, CR.rep ξ x ∈ ball (0 : Fin 1 → ℂ) M.radius := fun x =>
    mem_ball_zero_iff.2 ((hsmall i x).trans_lt (by linarith))
  have hinv : ∀ z ∈ M.componentPart q₀ i, (fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
      (CR.rep ξ (Complex.equivRealProdCLM z))).IsInvertible := fun z hz =>
    ((M.fibre_facts i).2 _ hz.1.1 _ (hball _)).1
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hD : ContinuousWithinAt (fun z => fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
        (CR.rep ξ (Complex.equivRealProdCLM z))) (M.componentPart q₀ i) z :=
      ((TR.continuousOn_fibreDeriv (M.isOpen_offEast i).uniqueDiffOn isOpen_ball
        (M.fibre_facts i).1).1.comp
          (f := fun z => (Complex.equivRealProdCLM z, CR.rep ξ (Complex.equivRealProdCLM z)))
          (Complex.equivRealProdCLM.continuous.continuousOn.prodMk
            ((CR.continuousOn_rep ξ).comp Complex.equivRealProdCLM.continuous.continuousOn
              fun w hw => interior_subset hw.1.1.1.1))
          fun w hw => ⟨hw.1.1, hball _⟩) z hz
    obtain ⟨e, he⟩ := hinv z hz
    have hinvc : ContinuousAt (ContinuousLinearMap.inverse : ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → _)
        (fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
          (CR.rep ξ (Complex.equivRealProdCLM z))) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact (hinvc.comp_continuousWithinAt (f := fun z => fderiv ℝ
      (M.fibre i (Complex.equivRealProdCLM z)) (CR.rep ξ (Complex.equivRealProdCLM z))) hD).clm_comp
        continuousWithinAt_const
  · have hI := hinv z hz
    have key : ∀ c, fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
        (CR.rep ξ (Complex.equivRealProdCLM z)) (Φ z c) = scalarEquiv.symm c := fun c =>
      hI.self_apply_inverse _
    refine ⟨fun w => ⟨scalarEquiv (fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
      (CR.rep ξ (Complex.equivRealProdCLM z)) w), ?_⟩, key⟩
    show (fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
      (CR.rep ξ (Complex.equivRealProdCLM z))).inverse _ = w
    show (fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
      (CR.rep ξ (Complex.equivRealProdCLM z))).inverse (scalarEquiv.symm (scalarEquiv _)) = w
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hI.inverse_apply_self _

include hv hp' in
/-- The test functionals of two charts have the same zeros at corresponding points. -/
private theorem vanishesNear_transport
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ) (q₀ : X)
    {l : ∀ i, continuousTests (Fin 1 → ℂ) (M.componentPart q₀ i) →ₗ[ℝ] ℝ}
    (hl : ∀ i f, l i f = Λ (combineValue (M.cover.system hv hL').glue p
      (Pi.single i (testValue p (M.componentPart q₀ i) f))))
    {i j : Fin M.cover.size} {z z' : ℂ} (hz : z ∈ M.componentPart q₀ i)
    (hz' : z' ∈ M.componentPart q₀ j)
    (he : (M.cover.chart i).invFun z = (M.cover.chart j).invFun z')
    (h : VanishesNear (l j) z') : VanishesNear (l i) z := by
  classical
  have htgt : ∀ m, ∀ w ∈ M.componentPart q₀ m, w ∈ (M.cover.chart m).target := fun m w hw =>
    (M.cover.chart m).isOpen_inner.2 (M.componentPart_subset q₀ m hw)
  have hcp : ∀ (m : Fin M.cover.size) (w : ℂ),
      chartPoint (M.cover.chart m) (Complex.equivRealProdCLM w) = (M.cover.chart m).invFun w :=
    fun m w => congrArg (M.cover.chart m).invFun (ContinuousLinearEquiv.symm_apply_apply _ _)
  rcases eq_or_ne i j with rfl | hij
  · rwa [(M.cover.chart i).symm.injOn (htgt i z hz) (htgt i z' hz') he]
  set ci := M.cover.chart i
  set cj := M.cover.chart j
  set N : Set X := ci.source ∩ {q | M.cover.psi i q ≠ 0}
  have hN : IsOpen N := ci.open_source.inter
    (isOpen_ne_fun (M.cover.psi i).contMDiff.continuous continuous_const)
  set O : Set ℂ := (M.componentPart q₀ j ∩ cj.invFun ⁻¹' N) ∩ (M.cover.chartChange j i).source
  have hcont : ContinuousOn cj.invFun (M.componentPart q₀ j) :=
    cj.continuousOn_invFun.mono fun w hw => htgt j w hw
  have hO : IsOpen O := (hcont.isOpen_inter_preimage (M.isOpen_componentPart q₀ j) hN).inter
    (M.cover.chartChange j i).open_source
  have hzi : cj.invFun z' ∈ ci.source := he ▸ ci.map_target' (htgt i z hz)
  have hψi : M.cover.psi i (cj.invFun z') ≠ 0 := by
    rw [← he, ← hcp]
    exact hz.1.2
  have hz'O : z' ∈ O := by
    refine ⟨⟨hz', hzi, hψi⟩, ?_⟩
    have := ((M.cover.chartChange_spec j i).2.2.1 _ ⟨cj.map_target' (htgt j z' hz'), hzi⟩).1
    rwa [cj.right_inv' (htgt j z' hz')] at this
  set T := (M.cover.chartChange j i).restrOpen O hO
  have hTs : T.source = O := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact inter_subset_right
  have hTO : ∀ w ∈ O, cj.invFun w ∈ cj.source ∩ ci.source ∧
      T w = ci.toFun (cj.invFun w) := fun w hw => by
    have hwj : cj.invFun w ∈ cj.source := cj.map_target' (htgt j w hw.1.1)
    refine ⟨⟨hwj, hw.1.2.1⟩, ?_⟩
    have := ((M.cover.chartChange_spec j i).2.2.1 _ ⟨hwj, hw.1.2.1⟩).2
    rwa [cj.right_inv' (htgt j w hw.1.1)] at this
  have hTz : T z' = z := by
    rw [(hTO z' hz'O).2, ← he]
    exact ci.right_inv' (htgt i z hz)
  rw [← hTz]
  refine GluingSystem.vanishesNear_of_field (S' := M.cover.system hv hL') hp' Λ.toLinearMap
    (Ω := M.componentPart q₀) hl (T := T) (hTs.subset.trans fun w hw => hw.1.1)
    (M := fun w => L' j i (cj.invFun w)) ?_ (fun k x hx ζ hζ => ?_) (hTs.symm.subset hz'O) h
  · rw [hTs]
    refine ((hL'.smooth j i).continuousOn.comp (hcont.mono fun w hw => hw.1.1) fun w hw => ?_)
    exact ⟨(hTO w hw).1, M.cover.notMem_east hij.symm (M.cover.mem_nbhd (hTO w hw).1.1)
      (M.cover.mem_nbhd (hTO w hw).1.2)⟩
  show (M.cover.transfer hv hL' M.cover.isWeight_psi M.cover.isWeight_plateau k i).mult x _ =
    (M.cover.transfer hv hL' M.cover.isWeight_psi M.cover.isWeight_plateau k j).mult x _
  rw [M.cover.transfer_mult hv hL' _ _ k i hx, M.cover.transfer_mult hv hL' _ _ k j hx]
  simp only [SourceCover.system]
  by_cases hxt : toC x ∈ (M.cover.chart k).target
  swap
  · simp [chartField_of_notMem _ _ hxt]
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (M.cover.chart k).source,
      Complex.equivRealProdCLM ((M.cover.chart k).toFun q) = x :=
    ⟨_, (M.cover.chart k).map_target' hxt, by rw [(M.cover.chart k).right_inv' hxt]; simp⟩
  rw [chartField_coord _ _ hq, chartField_coord _ _ hq]
  -- where either side is not zero the point is over the overlap
  by_cases hqO : q ∈ cj.source ∧ cj.toFun q ∈ O
  · obtain ⟨hqj, hw⟩ := hqO
    obtain ⟨⟨-, hqi⟩, hTw⟩ := hTO _ hw
    rw [cj.left_inv' hqj] at hqi hTw
    have hψj : M.cover.psi j q ≠ 0 := by
      have := hw.1.1.1.2
      rwa [mem_ofPred_eq, hcp, cj.left_inv' hqj] at this
    have hψi' : M.cover.psi i q ≠ 0 := by
      have := hw.1.2.2
      rwa [mem_ofPred_eq, cj.left_inv' hqj] at this
    rw [M.cover.holoMap_transfer hv hL' _ _ hq hqi, M.cover.holoMap_transfer hv hL' _ _ hq hqj,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      indicator_of_mem (hTs.symm.subset hw), hTw, cj.left_inv' hqj]
    show (M.cover.psi k q * M.cover.plateau i q) • L' k i q _ =
      (M.cover.psi k q * M.cover.plateau j q) • L' k j q (L' j i q _)
    rw [(eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q
        (subset_tsupport _ hψi')).self_of_nhds,
      (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one j) q
        (subset_tsupport _ hψj)).self_of_nhds,
      ← ContinuousLinearMap.comp_apply (L' k j q), M.cover.frame_comp hL' hq hqj hqi]
  · rcases eq_or_ne (M.cover.plateau i q) 0 with hi0 | hi0 <;>
      rcases eq_or_ne (M.cover.plateau j q) 0 with hj0 | hj0
    all_goals try have hqi := M.cover.mem_source hq (M.cover.plateau_subset i
      (subset_tsupport _ hi0))
    all_goals try have hqj := M.cover.mem_source hq (M.cover.plateau_subset j
      (subset_tsupport _ hj0))
    all_goals try rw [M.cover.holoMap_transfer hv hL' _ _ hq hqi,
      ContinuousLinearEquiv.symm_apply_apply, hζ (ci.toFun q) fun hmem => by
        obtain ⟨w, hw, hwe⟩ : ci.toFun q ∈ T '' T.source := by
          rwa [T.image_source_eq_target]
        rw [hTs] at hw
        obtain ⟨⟨hwj, hwi⟩, hTw⟩ := hTO w hw
        rw [hTw] at hwe
        have hqw : q = cj.invFun w := ci.injOn hqi hwi hwe.symm
        exact hqO ⟨hqw ▸ hwj, by rw [hqw, cj.right_inv' (htgt j w hw.1.1)]; exact hw⟩]
    all_goals try rw [M.cover.holoMap_transfer hv hL' _ _ hq hqj,
      ContinuousLinearEquiv.symm_apply_apply,
      indicator_of_notMem (fun hw => hqO ⟨hqj, hTs.subset hw⟩)]
    all_goals simp [SourceCover.field, *]

include hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve in
/-- **Components that are not constant.**  A functional that kills the derivative of the glued
equation in the sections and in every direction of perturbation kills the test maps over a
component on which the surface projection of the curve is not constant. -/
theorem eq_zero_of_component [FiniteDimensional ℝ P] (hV : closure V ⊆ H.endChart.source)
    (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    (hΛσ : ∀ σ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      Λ (fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead
        M.zero) (M.base, η) (0, σ.1)) = 0)
    (K : H.structuresSplitOver V) (hKp : K.1 = J p₀)
    (hΛY : ∀ Y : DirectionOf H V, Λ (M.directionValue (M.cover.reading hv (M.isFrame hbd hv))
      (M.cover.gluing hv hL') Y K ((0 : M.data.Parameter), η)) = 0)
    {q₀ : X} (hq₀ : q₀ ∈ Pm) (hne : ¬∀ᶠ q in 𝓝 q₀, u q = u q₀)
    (j : Fin M.cover.size) (f : continuousTests (Fin 1 → ℂ) (M.componentPart q₀ j)) :
    Λ (combineValue (M.cover.system hv hL').glue p
      (Pi.single j (testValue p (M.componentPart q₀ j) f))) = 0 := by
  let T : ∀ _ : Fin M.cover.size, Lp (Fin 1 → ℂ) p (volume.restrict strip) →L[ℝ] ℝ := fun i =>
    Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
      (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) i))
  let l : ∀ i, continuousTests (Fin 1 → ℂ) (M.componentPart q₀ i) →ₗ[ℝ] ℝ := fun i =>
    (T i).toLinearMap.comp (testValue p (M.componentPart q₀ i))
  have hz := M.mem_domain_of_small hv hbd hδ hδr hsmall
  have hΦ := M.fibreInverse_facts hv hbd hδ hδr hsmall q₀
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => h.punctures.2.1 (.inr hq)
  suffices hl0 : l j = 0 from DFunLike.congr_fun hl0 f
  have hpe : ((p.toNNReal : ℝ≥0) : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp'
  refine IsSimpleCurve.eq_zero_of_directions (F := Fin 1 → ℂ) hJ h hV hq₀ hne
    (fun i => M.cover.chart i) (fun i => M.isOpen_componentPart q₀ i)
    (fun i => M.componentPart_subset q₀ i) (fun i z hzi => hzi.2) ?_
    (b := M.cover.readingChart) (fun i => (M.cover.contMDiffOn_readingChart i).1)
    (fun i => (M.cover.contMDiffOn_readingChart i).2)
    (fun i z hzi => M.cover.mapsTo_readingChart i (M.cover.mem_nbhd
      ((M.cover.chart i).map_target' ((M.cover.chart i).isOpen_inner.2
        (M.componentPart_subset q₀ i hzi)))))
    (fun i => (hΦ i).1) (fun i z hzi => ((hΦ i).2 z hzi).1)
    (a := fun i z => TR.linLead (M.lead i)
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
      (Complex.equivRealProdCLM z))
    (B := fun i z => M.operatorZero hv hbd η i (Complex.equivRealProdCLM z))
    (fun i => ?_) (fun i z hzi => M.linLead_sq hv hbd hK hp' hδ hδr hsmall q₀ i hzi) (fun i => ?_)
    (p := p.toNNReal) ?_ (C := fun i => ‖T i‖) (fun i => norm_nonneg _) (l := l) ?_ ?_ ?_ ?_ j
  · -- the charts cover the component
    rintro q ⟨hqc, hqi⟩
    obtain ⟨i, hi⟩ : ∃ i, M.cover.psi i q ≠ 0 := by
      by_contra hall
      push Not at hall
      simpa [hall] using M.cover.sum_plateau_mul_psi q
    have hnb : q ∉ (𝓡∂ 2).boundary X := by
      rw [← (𝓡∂ 2).compl_boundary] at hqi
      exact hqi
    have hqs : q ∈ (M.cover.chart i).source := by
      rw [M.cover.source_eq]
      exact ⟨M.cover.psi_subset i (subset_tsupport _ hi),
        fun hq => hnb (h.punctures.2.1 (.inl hq))⟩
    refine mem_iUnion.2 ⟨i, (M.cover.chart i).toFun q, ⟨?_, ?_⟩, (M.cover.chart i).left_inv' hqs⟩
    · refine M.mem_weightPart hEb ?_ ?_ ?_
      · have hop : (M.cover.chart i).toFun q ∈ StripCover.openStrip := by
          by_contra hno
          exact hnb (((M.cover.chart i).mem_boundary_iff q hqs).2 hno)
        exact mem_interior_strip_iff.2 (by
          simpa [StripCover.openStrip, complexStrip] using hop)
      · rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (M.cover.chart i).map_source' hqs
      · rwa [M.chartPoint_coord hqs]
    · rw [mem_preimage, (M.cover.chart i).left_inv' hqs]
      exact hqc
  · refine (((M.isSmoothStripCoeff i).contDiffOn_lead).comp (f := fun z =>
      (Complex.equivRealProdCLM z, (M.base, CR.rep (combine (M.cover.reading hv
        (M.isFrame hbd hv)) p η i) (Complex.equivRealProdCLM z)))) ?_ fun z hzi =>
      ⟨interior_subset hzi.1.1.1.1, M.isOpen_domain.2,
        mem_ball_zero_iff.2 ((hsmall i _).trans_lt (by linarith))⟩).of_le (by simp)
    exact Complex.equivRealProdCLM.contDiff.contDiffOn.prodMk (contDiffOn_const.prodMk
      ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη i).smooth.comp
        Complex.equivRealProdCLM.contDiff.contDiffOn fun z hzi => interior_subset hzi.1.1.1.1))
  · obtain ⟨hd1, hd2⟩ := M.readingDeriv_facts hv hbd hη hp' i
    obtain ⟨-, hAc, -, -⟩ := (M.isSmoothStripCoeff i).linCoeff_props hp hp' (hz.2 i) hd1 hd2
    exact hAc.comp Complex.equivRealProdCLM.continuous.continuousOn
      fun z hzi => interior_subset hzi.1.1.1.1
  · rw [← ENNReal.coe_le_coe, hpe]
    exact hp.le
  · intro i g
    rw [hpe]
    exact ((T i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_testValue_le g) (norm_nonneg _))
  · intro i ξ hξ hξc hξs g hg
    obtain ⟨σ, hσ⟩ := M.exists_fderiv_eq_test hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall
      hcurve hL' i inter_subset_left hξ hξc hξs g fun z _ => hg z
    exact (congrArg Λ hσ.symm).trans (hΛσ σ)
  · exact fun i₁ i₂ z hz₁ z' hz₂ he => M.vanishesNear_transport hv hp' hL' Λ q₀
      (fun i g => rfl) hz₁ hz₂ he
  · intro i Y g hY hg
    refine (congrArg Λ (M.directionValue_eq_test hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange
      hsmall hcurve hL' K hKp Y i inter_subset_left hY g fun z hzi => ?_).symm).trans (hΛY Y)
    intro π dI
    refine ((congrArg _ (hg z hzi)).trans (((hΦ i).2 z hzi).2 _)).trans ?_
    rw [show (K.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = Js from hKp.trans hJp]

end CurveModel

end BorderedFloer.Strips
