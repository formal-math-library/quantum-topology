/-
Solutions near a branch point.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushOperator
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Mathlib.Analysis.Complex.Conformal

/-!
# Solutions near a branch point

Near a branch point only its chart is seen, so a section that the operator takes to a value
vanishing over a neighbourhood of the branch value solves the equation of the chart there.  It is
smooth by interior regularity, and if the operator of the chart kills the frame of the line its
coordinate in the frame is holomorphic.

## Main results

* `BorderedFloer.Strips.Index.BranchedSystem.eventually_seen`: near a branch point.
* `BorderedFloer.Strips.Index.BranchedSystem.exists_holomorphic_coord`: solutions there.
-/

open scoped ENNReal Manifold ContDiff Topology ComplexConjugate
open Set Filter Function FloerAnalysis HeegaardFloer StripCover MeasureTheory
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} {S S' : GluingSystem ι 1}
  {D : BranchedSystem X g S S'}
  {r : ι → ι → Transfer 1} {ν : ι → Transfer 1} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Jc Ac : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

namespace BranchedSystem

variable (D)

/-- Near a branch point only its chart is seen, with cut-off function and plateau one. -/
theorem eventually_seen {k : ι} (hk : k ∈ D.branched) :
    ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center k)), x ∈ D.toBranchedCharts.dom k ∧
      x ∈ interior strip ∧ D.psi k (D.toBranchedCharts.point k x) = 1 ∧
      D.chi k (D.toBranchedCharts.point k x) = 1 ∧
      ∀ i, i ≠ k → D.toBranchedCharts.point k x ∉ (D.chart i).source := by
  obtain ⟨hsrc, -, ht⟩ := D.toBranchedCharts.proj_center hk
  have hc : equivRealProdCLM (D.center k) ∈ D.toBranchedCharts.dom k := by
    rwa [BranchedCharts.dom, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  have hO := (D.toBranchedCharts.isOpen_dom hk).mem_nhds hc
  have hpt : D.toBranchedCharts.point k (equivRealProdCLM (D.center k)) =
      (D.chart k).invFun (D.center k) := by
    rw [BranchedCharts.point, ContinuousLinearEquiv.symm_apply_apply]
  have hin : equivRealProdCLM (D.center k) ∈ interior strip := by
    rw [mem_interior_strip_iff, ContinuousLinearEquiv.symm_apply_apply]
    exact (D.region_branched k hk).2.1 (D.region_branched k hk).1
  have hcont := (D.toBranchedCharts.continuousOn_point k).continuousAt hO
  rw [ContinuousAt, hpt] at hcont
  filter_upwards [hO, isOpen_interior.mem_nhds hin, hcont.eventually (D.core k hk)]
    with x hx hxi hcore
  exact ⟨hx, hxi, hcore.1, D.chi_eq_one k _ (D.toBranchedCharts.point_notMem hx)
    (subset_tsupport _ (by rw [mem_support, hcore.1]; exact one_ne_zero)), hcore.2⟩

variable {D}

/-- There a reading is the member of the family. -/
theorem IsReading.rep_reading_core (hr : D.IsReading r ν) (hp' : p ≠ ⊤)
    (η : ι → TR.StripSections 1 p) {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (h1 : D.chi k (D.toBranchedCharts.point k x) = 1)
    (honly : ∀ i, i ≠ k → D.toBranchedCharts.point k x ∉ (D.chart i).source) :
    CR.rep (combine r p η k) x = CR.rep (η k) x := by
  classical
  rw [hr.rep_reading D hp' η k hx, Finset.sum_eq_single k (fun i _ hi => if_neg (honly i hi))
    (by simp), if_pos (D.toBranchedCharts.point_mem_source hx), h1, one_mul,
    D.toBranchedCharts.coords_point hx, D.change_self k _ (D.toBranchedCharts.point_mem_source hx)]
  exact one_smul ℝ _

/-- There the glued values are the value of the chart, but at the branch point. -/
theorem sum_glue_core {k : ι} (G : ι → ℝ × ℝ → Fin 1 → ℂ) {x : ℝ × ℝ}
    (hx : x ∈ D.toBranchedCharts.dom k) (hne : equivRealProdCLM.symm x ≠ D.center k)
    (hψ : D.psi k (D.toBranchedCharts.point k x) = 1)
    (hχ : D.chi k (D.toBranchedCharts.point k x) = 1)
    (honly : ∀ i, i ≠ k → D.toBranchedCharts.point k x ∉ (D.chart i).source) :
    ∑ j, (S'.glue k j).mult x (G j (holoMap (S'.glue k j).map x)) = G k x := by
  classical
  have hq := D.toBranchedCharts.point_mem_source hx
  have hxc := D.toBranchedCharts.coords_point hx
  have hxs := D.toBranchedCharts.dom_subset k hx
  have hd : deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x) ≠ 0 :=
    D.toBranchedCharts.deriv_read_ne_zero fun _ => hne
  have hτ : deriv (S'.glue k k).map (equivRealProdCLM.symm x) = 1 := by
    have h' := D.deriv_read_glue hx hq
    rw [hxc] at h'
    exact mul_left_cancel₀ hd (h'.trans (mul_one _).symm)
  rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
  · rw [(D.glue_point hx hq).2, hxc, D.glue_field' k k x hxs, glueField, if_pos ⟨hx, hq⟩,
      hψ, hχ, hτ, D.change_self k _ hq]
    simp [cplxSMul]
  · rw [D.glue_field' k j x hxs, glueField, if_neg fun h => honly j hj h.2, zero_apply]

/-- There the operator is the operator of the chart. -/
theorem IsReading.operator_ae_core (hr : D.IsReading r ν) (hp' : p ≠ ⊤) (η : S.sections p)
    {k : ι} :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      x ∈ D.toBranchedCharts.dom k → D.psi k (D.toBranchedCharts.point k x) = 1 →
        D.chi k (D.toBranchedCharts.point k x) = 1 →
        (∀ i, i ≠ k → D.toBranchedCharts.point k x ∉ (D.chart i).source) →
        (S.operator S' p r ν Jc Ac η).1 k x =
          chartOperator p (Jc k) (Ac k) (combine r p η.1 k) x := by
  classical
  let G : ι → ℝ × ℝ → Fin 1 → ℂ := fun j z => (ν j).mult z
    (chartOperator p (Jc j) (Ac j) (combine r p η.1 j) (holoMap (ν j).map z))
  filter_upwards [operator_ae_glue (ν := ν) hp' η (G := G)
      (fun j => (ν j).coeFn_pullValue hp' _) k,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (Finite.measure_zero (finite_singleton (equivRealProdCLM (D.center k))) volume)),
    ae_restrict_mem CR.measurableSet_strip] with x h hne hxs hx hψ hχ honly
  refine h.trans ((sum_glue_core G hx (fun he => hne <| mem_singleton_iff.2 <| by
    rw [← he, ContinuousLinearEquiv.apply_symm_apply]) hψ hχ honly).trans ?_)
  have hq := D.toBranchedCharts.point_mem_source hx
  have hmap : holoMap (ν k).map x = x := by
    rw [hr.cutoff_map, (D.glue_point hx hq).2, D.toBranchedCharts.coords_point hx]
  have hmult : (ν k).mult x = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
    rw [hr.cutoff_mult k x hxs, if_pos hx, hψ]
    exact one_smul ℝ _
  show (ν k).mult x _ = _
  rw [hmult, hmap]
  rfl

/-- **Solutions near a branch point are holomorphic in the frame.**  If the operator takes a
section to a value that vanishes over a neighbourhood of the branch value and is exact, the
coordinate of the section is holomorphic near the branch point. -/
theorem exists_holomorphic_coord (hex : D.IsExact) (hr : D.IsReading r ν) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hc : D.IsCoeffs Jc Ac) (η : S.sections p) {k : ι}
    (hk : k ∈ D.branched) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hkU : equivRealProdCLM (D.value k) ∈ U)
    (h0 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      holoMap (D.toBranchedCharts.read k) x ∈ U →
        (S.operator S' p r ν Jc Ac η).1 k x = 0) :
    ∃ ρ > 0, ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (Metric.ball (D.center k) ρ) ∧
      ∀ z ∈ Metric.ball (D.center k) ρ,
        CR.rep (η.1 k) (equivRealProdCLM z) = lineFrame (D.lead k (equivRealProdCLM z)) (u z) := by
  set xc := equivRealProdCLM (D.center k)
  have hTc : holoMap (D.toBranchedCharts.read k) xc = equivRealProdCLM (D.value k) := by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, BranchedCharts.read, if_pos hk, powerMap,
      sub_self, zero_pow (by have := (D.nondegenerate k hk).1; omega), mul_zero, add_zero]
  have hUev : ∀ᶠ x in 𝓝 xc, holoMap (D.toBranchedCharts.read k) x ∈ U :=
    (D.toBranchedCharts.contDiff_holoMap_read k).continuous.continuousAt.eventually_mem
      (by rw [hTc]; exact hU.mem_nhds hkU)
  obtain ⟨O, hOmem, hO, hxO⟩ := eventually_nhds_iff.1
    ((D.eventually_seen hk).and (hUev.and (hex k hk)))
  have hOd : O ⊆ D.toBranchedCharts.dom k := fun x hx => (hOmem x hx).1.1
  have hOs : O ⊆ strip := fun x hx => interior_subset (hOmem x hx).1.2.1
  set ζ := combine r p η.1 k
  have hrep : EqOn (CR.rep ζ) (CR.rep (η.1 k)) O := fun x hx =>
    hr.rep_reading_core hp' η.1 (hOmem x hx).1.1 (hOmem x hx).1.2.2.2.1 (hOmem x hx).1.2.2.2.2
  -- the equation
  let gs : ℝ × ℝ → Fin 1 → ℂ := fun x => (CR.jet ζ x).2.1
  let gt : ℝ × ℝ → Fin 1 → ℂ := fun x => (CR.jet ζ x).2.2
  have hle : volume.restrict O ≤ (volume : Measure (ℝ × ℝ)).restrict strip :=
    Measure.restrict_mono hOs le_rfl
  have heq : ∀ᵐ x ∂volume.restrict O, gs x + D.lead k x (gt x) =
      -(D.zeroth k x (CR.rep ζ x)) := by
    filter_upwards [ae_mono hle (hr.operator_ae_core hp' η (k := k)), ae_mono hle h0,
      ae_mono hle (TR.linOperator_ae_eq (hc.coeff k).continuousOn_lead
        (hc.coeff k).continuousOn_zero (hc.coeff k).bound ζ),
      ae_mono hle (CR.rep_ae_eq ζ), ae_restrict_mem hO.measurableSet] with x h1 h2 h3 h4 hx
    obtain ⟨⟨hd, -, hψ, hχ, honly⟩, hU', -⟩ := hOmem x hx
    have h := (h1 hd hψ hχ honly).symm.trans (h2 hU')
    have hψ0 : D.psi k (D.toBranchedCharts.point k x) ≠ 0 := hψ.symm ▸ one_ne_zero
    rw [(hc.agree k x hd hψ0).1, (hc.agree k x hd hψ0).2] at h3
    rw [eq_neg_iff_add_eq_zero, ← h]
    refine Eq.trans ?_ h3.symm
    rw [show CR.rep ζ x = (CR.jet ζ x).1 from h4.symm]
  obtain ⟨⟨hs, ht⟩, -⟩ := ζ.2
  have hval : (fun x => (CR.jet ζ x).1) =ᵐ[volume.restrict strip] CR.rep ζ := CR.rep_ae_eq ζ
  have hmem : ∀ (L : TR.Jet 1 →L[ℝ] (Fin 1 → ℂ)), ∀ K ⊆ O, IsCompact K →
      MemLp (fun x => L (CR.jet ζ x)) p (volume.restrict K) := fun L K hK _ =>
    (L.comp_memLp' (Lp.memLp (CR.jet ζ))).mono_measure
      (Measure.restrict_mono (hK.trans hOs) le_rfl)
  obtain ⟨hsm, hcl⟩ := contDiffOn_of_weak_quasilinear (E := Fin 1 → ℂ) hp hp' hO
    (O := O ×ˢ univ) (hO.prod isOpen_univ) (A := fun q => D.lead k q.1)
    (B := fun q => -(D.zeroth k q.1 q.2))
    (((D.smooth_coeff k).1.mono hOd).comp contDiffOn_fst fun q hq => hq.1)
    ((((D.smooth_coeff k).2.mono hOd).comp contDiffOn_fst fun q hq => hq.1).clm_apply
      contDiffOn_snd).neg
    (fun q hq v => D.lead_sq k q.1 (hOd hq.1) v) ((CR.continuousOn_rep ζ).mono hOs)
    (fun z hz => ⟨hz, mem_univ _⟩)
    (hmem ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    (hmem ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    ((hs.congr hval EventuallyEq.rfl).mono hOs) ((ht.congr hval EventuallyEq.rfl).mono hOs) heq
  -- the coordinate
  let w : ℝ × ℝ → ℂ := fun x => lineCoord (D.lead k x) (CR.rep ζ x)
  have hws : ContDiffOn ℝ ∞ w O := contDiffOn_lineCoord ((D.smooth_coeff k).1.mono hOd) hsm
    fun x hx => D.positive k x (hOd hx)
  have hwv : ∀ x ∈ O, CR.rep ζ x = lineFrame (D.lead k x) (w x) := fun x hx =>
    (lineFrame_lineCoord (D.positive k x (hOd hx)) _).symm
  have hcr : ∀ x ∈ O, fderiv ℝ w x (0, 1) = Complex.I * fderiv ℝ w x (1, 0) := by
    intro x hx
    have hΛ : DifferentiableAt ℝ (fun z => lineFrame (D.lead k z)) x := by
      refine (ContDiffOn.differentiableOn (n := ∞) ?_ (by simp) x hx).differentiableAt
        (hO.mem_nhds hx)
      refine contDiffOn_clm_apply.2 fun a => ?_
      simp only [lineFrame_apply]
      exact contDiffOn_const.add (((D.smooth_coeff k).1.mono hOd).clm_apply contDiffOn_const
        |>.const_smul _)
    have hw : DifferentiableAt ℝ w x :=
      ((hws.differentiableOn (by simp)) x hx).differentiableAt (hO.mem_nhds hx)
    have hd := ((hΛ.hasFDerivAt.clm_apply hw.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hx) hwv)).fderiv
    have hde : ∀ e, fderiv ℝ (CR.rep ζ) x e = lineFrame (D.lead k x) (fderiv ℝ w x e) +
        fderiv ℝ (fun z => lineFrame (D.lead k z)) x e (w x) := fun e => by
      rw [hd]
      simp
    have h := hcl x hx
    beta_reduce at h
    rw [hde, hde, map_add, apply_lineFrame (D.lead_sq k x (hOd hx)), hwv x hx] at h
    have h' : lineFrame (D.lead k x)
        (fderiv ℝ w x (1, 0) + Complex.I * fderiv ℝ w x (0, 1)) = 0 := by
      rw [map_add]
      linear_combination (norm := abel) h - (hOmem x hx).2.2 (w x)
    have h'' := congrArg (lineCoord (D.lead k x)) h'
    rw [lineCoord_lineFrame (D.positive k x (hOd hx))] at h''
    simp only [lineCoord, Pi.zero_apply, Complex.zero_re, Complex.zero_im, zero_div, zero_mul,
      sub_zero, Complex.ofReal_zero, zero_mul, add_zero] at h''
    linear_combination (-Complex.I) * h'' + fderiv ℝ w x (0, 1) * Complex.I_mul_I
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO))
  refine ⟨ρ, hρ, fun z => w (equivRealProdCLM z), fun z hz => ?_, fun z hz => ?_⟩
  · have hzO : equivRealProdCLM z ∈ O := hball hz
    have hw : DifferentiableAt ℝ w (equivRealProdCLM z) :=
      ((hws.differentiableOn (by simp)) _ hzO).differentiableAt (hO.mem_nhds hzO)
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hw.comp z equivRealProdCLM.differentiableAt, ?_⟩).differentiableWithinAt
    rw [fderiv_comp z hw equivRealProdCLM.differentiableAt, equivRealProdCLM.fderiv]
    simpa [Complex.equivRealProdCLM_apply, smul_eq_mul] using hcr _ hzO
  · exact (hrep (hball hz)).symm.trans (hwv _ (hball hz))

end BranchedSystem

end BorderedFloer.Strips.Index
