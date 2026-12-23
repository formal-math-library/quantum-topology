/-
The variations of a disc in a holomorphic family with one parameter, and the linearised equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.NICE.RegularLinearised
import Canon.Lemmas.FloerAnalysis.NICE.VariationFamily
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Holomorphic variations with one parameter

Let `u` be a disc for the complex structure of a manifold and `F ζ z` a family of points,
holomorphic in `ζ` and in the parameter `z`, with `F ζ 0 = u ζ`.  In a chart family along `u` the
derivative of `F` in the parameter carries the Cauchy-Riemann operator of a function to the
linearised equation.

## Main results

* `FloerAnalysis.GenericCurves.isAlmostComplexPath_complexStructurePath`: the complex structure of
  a complex manifold is a smooth path.
* `FloerAnalysis.GenericCurves.contDiffAt_variation`: the variations are smooth.
* `FloerAnalysis.GenericCurves.linearExpr_variation`: the linearised equation of a variation.
-/

open Set Metric Filter Complex HeegaardFloer FloerAnalysis.TR
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p} {F : ℂ → ℂ → X}
  {q : ℝ × ℝ}

/-- The point of the strip and the parameter as a point of a complex space. -/
private def planeMap : (ℝ × ℝ) × ℂ →L[ℝ] ℂ × ℂ :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap).prodMap (ContinuousLinearMap.id ℝ ℂ)

private lemma planeMap_apply (a : (ℝ × ℝ) × ℂ) : planeMap a = (planePoint a.1, a.2) :=
  Prod.ext (Complex.equivRealProdCLM_symm_apply a.1) rfl

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- The complex structure of a complex manifold is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_complexStructurePath :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) := by
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s _ x v => ?_) fun x₀ =>
    (contDiffOn_const (c := (I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ)).congr
      fun a ha => ContinuousLinearMap.ext fun v => ?_
  · have h2 : ∀ w : Fin d → ℂ, I • I • w = -w := fun w => by
      rw [smul_smul, I_mul_I, neg_one_smul]
    exact h2 v
  · have hsrc : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm a.2 ∈ (chartAt (Fin d → ℂ) x₀).source := by
      rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
      exact (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_target ha.2
    have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) ha.2
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h1
    refine (ModuliTransport.mfderiv_real_smul_I
      (mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) x₀) hsrc) _).trans ?_
    exact congrArg (fun w : Fin d → ℂ => I • w) (ContinuousLinearMap.ext_iff.1 h1 v)

/-- A holomorphic family is smooth for the real structures. -/
private lemma contMDiffAt_family
    (hF : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun a : ℂ × ℂ => F a.1 a.2)
      (planePoint q, 0)) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a => F (planePoint a.1) a.2) (q, 0) := by
  set ec := chartAt (Fin d → ℂ) (F (planePoint q) 0)
  have hsrc : F (planePoint q) 0 ∈ ec.source := mem_chart_source _ _
  have hg : ContDiffAt ℂ ω (fun a : ℂ × ℂ => ec (F a.1 a.2)) (planeMap (q, 0)) := by
    rw [planeMap_apply]
    exact (((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).contMDiffAt
      (ec.open_source.mem_nhds hsrc)).comp (planePoint q, (0 : ℂ)) hF).contDiffAt
  have hgr := ((hg.of_le (m := ∞) le_top).restrict_scalars ℝ).comp (q, (0 : ℂ))
    planeMap.contDiff.contDiffAt
  have hsymm := (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
    (x := F (planePoint q) 0)).contMDiffAt (ec.open_target.mem_nhds (ec.map_source hsrc))
  have hcon : ContinuousAt (fun a => F (planeMap a).1 (planeMap a).2) (q, 0) :=
    hF.continuousAt.comp_of_eq planeMap.continuous.continuousAt (planeMap_apply _)
  refine (hsymm.comp_of_eq hgr.contMDiffAt (by simp [planeMap_apply])).congr_of_eventuallyEq ?_
  filter_upwards [hcon.preimage_mem_nhds (ec.open_source.mem_nhds
    (show F (planeMap (q, 0)).1 (planeMap (q, 0)).2 ∈ ec.source by
      rw [planeMap_apply]; exact hsrc))] with a ha
  rw [mem_preimage, planeMap_apply] at ha
  simp only [Function.comp_apply, planeMap_apply]
  exact (ec.left_inv ha).symm

/-- A holomorphic family near a disc in the inverse chart family. -/
private lemma contDiffAt_inverse_family (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hq : q ∈ openStrip)
    (hF : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun a : ℂ × ℂ => F a.1 a.2)
      (planePoint q, 0))
    (hF0 : ∀ᶠ q' in 𝓝 q, F (planePoint q') 0 = stripForm u q') :
    ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => Ψ (a.1, F (planePoint a.1) a.2)) (q, 0) ∧
      ContDiffAt ℝ ∞ (CR.rep ξ) q ∧ (q, F (planePoint q) 0) ∈ W := by
  have hqW : (q, F (planePoint q) 0) ∈ W := by
    rw [hF0.self_of_nhds]
    exact (hξ.eq_inverse h ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩).1
  have hG : ContDiffAt ℝ ∞
      (fun a : (ℝ × ℝ) × ℂ => Ψ (a.1, F (planePoint a.1) a.2)) (q, 0) :=
    ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hqW)).comp (q, (0 : ℂ))
      (contDiff_fst.contDiffAt.contMDiffAt.prodMk (contMDiffAt_family hF))).contDiffAt
  refine ⟨hG, ?_, hqW⟩
  refine (hG.comp q (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_openStrip.mem_nhds hq, hF0] with q' hq' hF'
  simp only [Function.comp_apply, id]
  rw [hF']
  exact ((hξ.eq_inverse h ⟨Ioo_subset_Icc_self hq'.1, mem_univ _⟩).2).symm

/-- The derivative of a holomorphic family at a disc, in the inverse chart family, is smooth over
the open strip. -/
theorem contDiffAt_variation (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    (hq : q ∈ openStrip)
    (hF : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun a : ℂ × ℂ => F a.1 a.2)
      (planePoint q, 0))
    (hF0 : ∀ᶠ q' in 𝓝 q, F (planePoint q') 0 = stripForm u q') :
    ContDiffAt ℝ ∞ (fun a => fderiv ℝ (fun z => Ψ (a, F (planePoint a) z)) 0) q :=
  ContDiffAt.fderiv (f := fun a z => Ψ (a, F (planePoint a) z)) (g := fun _ => (0 : ℂ))
    (contDiffAt_inverse_family h hξ hq hF hF0).1 contDiffAt_const le_rfl

/-- In a holomorphic coordinate of the manifold the variations are complex linear and depend
holomorphically on the point of the strip. -/
private lemma exists_coordinate_variation (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hq : q ∈ openStrip)
    (hF : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun a : ℂ × ℂ => F a.1 a.2)
      (planePoint q, 0))
    (hF0 : ∀ᶠ q' in 𝓝 q, F (planePoint q') 0 = stripForm u q') :
    ∃ T : ℂ → ℂ →L[ℂ] (Fin d → ℂ), DifferentiableAt ℂ T (planePoint q) ∧
      ∀ᶠ q' in 𝓝 q, ∀ m, fderiv ℝ (chartAt (Fin d → ℂ) (stripForm u q) ∘ Φ) (q', CR.rep ξ q')
        (0, fderiv ℝ (fun z => Ψ (q', F (planePoint q') z)) 0 m) = T (planePoint q') m := by
  set x₀ := stripForm u q with hx₀
  have hFq : F (planePoint q) 0 = x₀ := hF0.self_of_nhds
  set ec := chartAt (Fin d → ℂ) x₀
  set g : ℂ × ℂ → Fin d → ℂ := fun a => ec (F a.1 a.2) with hg
  have hsrc : F (planePoint q) 0 ∈ ec.source := by rw [hFq]; exact mem_chart_source _ x₀
  have hgω : ContDiffAt ℂ ω g (planePoint q, 0) :=
    (((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).contMDiffAt
      (ec.open_source.mem_nhds hsrc)).comp (planePoint q, (0 : ℂ)) hF).contDiffAt
  set T : ℂ → ℂ →L[ℂ] (Fin d → ℂ) :=
    fun w => (fderiv ℂ g (w, 0)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) with hT
  refine ⟨T, DifferentiableAt.clm_comp ?_ (differentiableAt_const _), ?_⟩
  · exact ((hgω.fderiv_right (m := 1) le_top).differentiableAt one_ne_zero).comp (planePoint q)
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))
  obtain ⟨hG, hξd, hqW⟩ := contDiffAt_inverse_family h hξ hq hF hF0
  set H : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := ec ∘ Φ with hH
  have hqV : (q, CR.rep ξ q) ∈ V :=
    h.subset_source ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, hξ.mem_ball q⟩
  have hΦsrc : Φ (q, CR.rep ξ q) ∈ ec.source := by
    rw [← hξ.2 q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]; exact mem_chart_source _ x₀
  have hHd : ContDiffAt ℝ 1 H (q, CR.rep ξ q) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      (ec.open_source.mem_nhds hΦsrc)).comp (q, CR.rep ξ q)
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV))).contDiffAt.of_le (by simp)
  have hc : Tendsto (fun q' : ℝ × ℝ => (q', (0 : ℂ))) (𝓝 q) (𝓝 (q, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto q
  have h1 : ∀ᶠ a in 𝓝 (q, (0 : ℂ)), (a.1, F (planePoint a.1) a.2) ∈ W :=
    (continuousAt_fst.prodMk (contMDiffAt_family hF).continuousAt).preimage_mem_nhds
      (h.isOpen_target.mem_nhds hqW)
  have h2 : ∀ᶠ a in 𝓝 (q, (0 : ℂ)), DifferentiableAt ℂ g (planeMap a) :=
    planeMap.continuous.continuousAt.eventually
      (show ∀ᶠ b in 𝓝 (planeMap (q, 0)), DifferentiableAt ℂ g b by
        rw [planeMap_apply]
        exact ((hgω.of_le (m := 1) le_top).eventually (by simp)).mono fun b hb =>
          hb.differentiableAt one_ne_zero)
  filter_upwards [hc.eventually h1.eventually_nhds, hc.eventually h2,
    hc.eventually (((hG.of_le (m := 1) (by simp)).eventually (by simp))),
    (continuousAt_id.prodMk hξd.continuousAt).eventually (hHd.eventually (by simp)),
    isOpen_openStrip.mem_nhds hq, hF0] with q' hW' hg' hG' hH' hq' hF' m
  set G : (ℝ × ℝ) × ℂ → Fin d → ℂ := fun a => Ψ (a.1, F (planePoint a.1) a.2)
  have hG0 : G (q', 0) = CR.rep ξ q' := by
    simp only [G]
    rw [hF']
    exact (hξ.eq_inverse h ⟨Ioo_subset_Icc_self hq'.1, mem_univ _⟩).2
  have hi : HasFDerivAt (fun z : ℂ => (q', z)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ) 0 :=
    hasFDerivAt_prodMk_right q' 0
  have hz : HasFDerivAt (fun z => G (q', z))
      (fderiv ℝ (fun z => Ψ (q', F (planePoint q') z)) 0) 0 :=
    ((hG'.differentiableAt one_ne_zero).hasFDerivAt.comp 0 hi).differentiableAt.hasFDerivAt
  have hHG : DifferentiableAt ℝ H (q', G (q', 0)) := by
    rw [hG0]; exact hH'.differentiableAt one_ne_zero
  have e1 := hHG.hasFDerivAt.comp 0 ((hasFDerivAt_const q' (0 : ℂ)).prodMk hz)
  have e2 := (hg'.hasFDerivAt.restrictScalars ℝ).comp 0
    ((planeMap.hasFDerivAt (x := (q', (0 : ℂ)))).comp 0 hi)
  have hev : (fun z => H (q', G (q', z))) =ᶠ[𝓝 0] fun z => g (planeMap (q', z)) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0 : ℂ)).eventually hW']
      with z hz'
    simp only [hH, G, Function.comp_apply, hg, planeMap_apply]
    exact congrArg ec (h.right_inv _ hz').2
  have he := DFunLike.congr_fun ((e1.congr_of_eventuallyEq hev.symm).unique e2) m
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_restrictScalars', hG0,
    planeMap_apply] at he
  rw [he, hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  simp [planePoint]

/-- **The linearised equation of a variation.**  The derivative of a holomorphic family at a disc
carries the Cauchy-Riemann operator of a function to the linearised equation. -/
theorem linearExpr_variation (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (hsol : fderiv ℝ (CR.rep ξ) q (1, 0) +
      GLUB.chartA Φ (complexStructurePath X) (q, CR.rep ξ q) (fderiv ℝ (CR.rep ξ) q (0, 1)) +
        GLUB.chartB Φ (complexStructurePath X) (q, CR.rep ξ q) = 0)
    {F : ℂ → ℂ → X}
    (hF : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun a : ℂ × ℂ => F a.1 a.2)
      (planePoint q, 0))
    (hF0 : ∀ᶠ q' in 𝓝 q, F (planePoint q') 0 = stripForm u q') {M : ℝ × ℝ → ℂ}
    (hM : DifferentiableAt ℝ M q) :
    linearExpr Φ (complexStructurePath X) (CR.rep ξ)
        (fun a => fderiv ℝ (fun z => Ψ (a, F (planePoint a) z)) 0 (M a)) q =
      fderiv ℝ (fun z => Ψ (q, F (planePoint q) z)) 0
        (fderiv ℝ M q (1, 0) + I * fderiv ℝ M q (0, 1)) := by
  obtain ⟨T, hTd, hkey⟩ := exists_coordinate_variation h hξ hq hF hF0
  have hTs := contDiffAt_variation h hξ hq hF hF0
  obtain ⟨-, hξd, -⟩ := contDiffAt_inverse_family h hξ hq hF hF0
  set x₀ := stripForm u q
  set v₀ := CR.rep ξ q
  have hqV : (q, v₀) ∈ V := h.subset_source ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, hξ.mem_ball q⟩
  set ec := chartAt (Fin d → ℂ) x₀
  have hΦsrc : Φ (q, v₀) ∈ ec.source := by
    rw [← hξ.2 q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]; exact mem_chart_source _ x₀
  set H : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := ec ∘ Φ with hH
  have hHd : ContDiffAt ℝ 2 H (q, v₀) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      (ec.open_source.mem_nhds hΦsrc)).comp (q, v₀)
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV))).contDiffAt.of_le
        (ENat.LEInfty.out)
  have hsm := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible
    (isAlmostComplexPath_complexStructurePath (X := X))
  have hnhd : V ∩ {a : (ℝ × ℝ) × (Fin d → ℂ) | a.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (q, v₀) :=
    mem_of_superset ((h.isOpen_source.inter (isOpen_Ioo.preimage
      (continuous_fst.comp continuous_fst))).mem_nhds ⟨hqV, hq.1⟩)
      fun c hc => ⟨hc.1, Ioo_subset_Icc_self hc.2⟩
  have hin : DifferentiableAt ℝ (fun v : Fin d → ℂ => (q, v)) v₀ := by fun_prop
  have hnv : ∀ᶠ v in 𝓝 v₀, (q, v) ∈ V ∧ Φ (q, v) ∈ ec.source :=
    ((continuous_const.prodMk continuous_id).tendsto v₀).eventually
      ((h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source ec.open_source).mem_nhds
        (show (q, v₀) ∈ V ∩ Φ ⁻¹' ec.source from ⟨hqV, hΦsrc⟩))
  have hid : ∀ᶠ v in 𝓝 v₀, _ ∧ _ := hnv.mono fun v hv =>
    fibreDeriv_chartA_smulI (Φ := Φ) (q := (q, v)) (e := ec)
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hv.1)).mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) x₀) hv.2) (h.isInvertible _ hv.1)
  have key := dbar_fderiv_comp (H := H) (ξ := CR.rep ξ)
    (δ := fun a => fderiv ℝ (fun z => Ψ (a, F (planePoint a) z)) 0 (M a)) hHd
    (hid.mono fun v hv => hv.1) (hid.mono fun v hv => hv.2)
    (((hsm.1.contDiffAt hnhd).differentiableAt (by simp)).comp v₀ hin)
    (((hsm.2.contDiffAt hnhd).differentiableAt (by simp)).comp v₀ hin)
    (hξd.differentiableAt (by simp)) ((hTs.differentiableAt (by simp)).clm_apply hM) hsol
  set P : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hP : ∀ a : ℝ × ℝ, P a = planePoint a := fun a => Complex.equivRealProdCLM_symm_apply a
  have hT' := hTd.hasFDerivAt.restrictScalars ℝ
  rw [← hP q] at hT'
  have hTy := ((ContinuousLinearMap.restrictScalarsL ℂ ℂ (Fin d → ℂ) ℝ ℝ).hasFDerivAt.comp
    (P q) hT').comp q P.hasFDerivAt
  simp only [Function.comp_def, hP] at hTy
  have hη := (hTy.clm_apply hM.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun a => fderiv ℝ H (a, CR.rep ξ a)
      (0, fderiv ℝ (fun z => Ψ (a, F (planePoint a) z)) 0 (M a)))
    (hkey.mono fun a ha => ha (M a))
  rw [hη.fderiv] at key
  have hG : Function.Injective fun w => fderiv ℝ H (q, v₀) (0, w) := by
    intro w w' hww
    have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, v₀) :=
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp)
    have hc := fun z => GLUB.fderiv_extChartAt_comp hmd hΦsrc (0, z)
    have hinv := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (x := x₀)
      (y := Φ (q, v₀)) (by rw [extChartAt_source]; exact hΦsrc)).bijective.1
    have heq : H = extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ := by simp [hH, ec]
    simp only [heq, hc] at hww
    exact (h.isInvertible _ hqV).bijective.1 (hinv hww)
  have hR : ∀ (B : ℂ →L[ℂ] (Fin d → ℂ)) (v : ℂ),
      ContinuousLinearMap.restrictScalarsL ℂ ℂ (Fin d → ℂ) ℝ ℝ B v = B v := fun _ _ => rfl
  rw [← smul_eq_mul I]
  apply hG
  refine Eq.trans key.symm ?_
  beta_reduce
  rw [hkey.self_of_nhds]
  have e1 : P ((1 : ℝ), (0 : ℝ)) = 1 := by simp [hP, planePoint]
  have e2 : P ((0 : ℝ), (1 : ℝ)) = I := by simp [hP, planePoint]
  have e3 : fderiv ℂ T (planePoint q) I = I • fderiv ℂ T (planePoint q) 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_restrictScalars', hR, smul_apply, ContinuousLinearMap.id_apply, e1, e2,
    e3, map_add, map_smul, smul_smul, I_mul_I, neg_smul, one_smul]
  abel

end FloerAnalysis.GenericCurves
