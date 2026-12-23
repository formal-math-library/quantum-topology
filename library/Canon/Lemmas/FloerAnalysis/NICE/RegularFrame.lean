/-
Regularity of a disc of the product structure from a holomorphic family of variations.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularCriterion
import Canon.Lemmas.FloerAnalysis.NICE.RegularLinearised
import Canon.Lemmas.FloerAnalysis.NICE.RegularTest
import Canon.Lemmas.FloerAnalysis.NICE.VariationFamily
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence

/-!
# Regularity from a family of variations

Let `u` be a disc for the complex structure of a manifold and `W ζ z` a family, holomorphic in the
point `ζ` of the open strip and in `z`, with `W ζ 0 = u ζ` and injective derivative at `z = 0`.
In a chart family along `u` the derivative `T` of the family carries the Cauchy-Riemann operator of
functions to the linearised equation.  When `T` extends to the edges, is real there and grows at
the ends at most like `1 + exp (-π t)`, the test functions have bounded preimages that are real on
the edges, so the linearised equation is onto as soon as its range is closed.

## Main results

* `FloerAnalysis.NICE.isRegularDisc_of_isVariationFamily`: such a disc is regular.
-/

open Set Metric Filter Complex MeasureTheory
open HeegaardFloer
open FloerAnalysis.TR (IsDiscChart IsSectionOf StripSections)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Bookkeeping for this folder: the derivative of the variations in the inverse chart family. -/
def variation (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (W : ℂ → (Fin d → ℂ) → X) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fderiv ℝ (fun z => Ψ (q, W (planePoint q) z)) 0

variable {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {O : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
  {W : ℂ → (Fin d → ℂ) → X} {ξ : StripSections d p}

/-- The derivative of a map into the manifold followed by the inverse chart at a fixed point of
the strip. -/
theorem fderiv_inverse_comp [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : G → X} {a : G} {q : ℝ × ℝ} (hq : (q, g a) ∈ O)
    (hg : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) g a) :
    fderiv ℝ (fun z => Ψ (q, g z)) a =
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z => Ψ (q, z)) (g a)).comp
        (GLUB.flatDeriv g a) := by
  have hΨ : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z => Ψ (q, z)) (g a) :=
    ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hq)).comp (g a)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have := mfderiv_comp (I := 𝓘(ℝ, G)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ)) a hΨ hg
  rw [mfderiv_eq_fderiv] at this
  exact this

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- A family of variations is smooth for the real structures near the zero parameter over the open
strip. -/
theorem contMDiffAt_family (hW : IsVariationFamily Tα Tβ x y u W) {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a => W (planePoint a.1) a.2) (q, 0) := by
  set L : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] ℂ × (Fin d → ℂ) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ (Fin d → ℂ))
  have hLa : ∀ a, L a = (planePoint a.1, a.2) := fun a =>
    Prod.ext (Complex.equivRealProdCLM_symm_apply a.1) rfl
  have hWcm := hW.holomorphic (planePoint q) (by simpa using hq.1)
  set ec := chartAt (Fin d → ℂ) (W (planePoint q) 0)
  have hsrc : W (planePoint q) 0 ∈ ec.source := mem_chart_source _ _
  have hg : ContDiffAt ℂ ω (fun a : ℂ × (Fin d → ℂ) => ec (W a.1 a.2)) (L (q, 0)) := by
    rw [hLa]
    exact (((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).contMDiffAt
      (ec.open_source.mem_nhds hsrc)).comp (planePoint q, (0 : Fin d → ℂ)) hWcm).contDiffAt
  have hgr := ((hg.of_le (m := ∞) le_top).restrict_scalars ℝ).comp (q, (0 : Fin d → ℂ))
    L.contDiff.contDiffAt
  have hsymm := (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
    (x := W (planePoint q) 0)).contMDiffAt (ec.open_target.mem_nhds (ec.map_source hsrc))
  have hcon : ContinuousAt (fun a => W (L a).1 (L a).2) (q, 0) :=
    hWcm.continuousAt.comp_of_eq L.continuous.continuousAt (hLa _)
  refine (hsymm.comp_of_eq hgr.contMDiffAt (by simp [hLa])).congr_of_eventuallyEq ?_
  filter_upwards [hcon.preimage_mem_nhds (ec.open_source.mem_nhds
    (show W (L (q, 0)).1 (L (q, 0)).2 ∈ ec.source by rw [hLa]; exact hsrc))] with a ha
  rw [mem_preimage, hLa] at ha
  simp only [Function.comp_apply, hLa]
  exact (ec.left_inv ha).symm

/-- The variations in the inverse chart family are smooth over the open strip. -/
theorem contDiffAt_inverse_family (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hW : IsVariationFamily Tα Tβ x y u W) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) :
    ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Ψ (a.1, W (planePoint a.1) a.2)) (q, 0) ∧
      ContDiffAt ℝ ∞ (variation Ψ W) q ∧
      ContDiffAt ℝ ∞ (CR.rep ξ) q ∧ (q, W (planePoint q) 0) ∈ O := by
  have hW0 : W (planePoint q) 0 = stripForm u q := by
    rw [hW.value _ (by simpa using hq.1)]; simp
  have hqW : (q, W (planePoint q) 0) ∈ O := by
    rw [hW0]; exact (hξ.eq_inverse h ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩).1
  have hF : ContDiffAt ℝ ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Ψ (a.1, W (planePoint a.1) a.2)) (q, 0) :=
    ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hqW)).comp (q, (0 : Fin d → ℂ))
      (contDiff_fst.contDiffAt.contMDiffAt.prodMk (contMDiffAt_family hW hq))).contDiffAt
  refine ⟨hF, ?_, ?_, hqW⟩
  · exact ContDiffAt.fderiv (f := fun y z => Ψ (y, W (planePoint y) z))
      (g := fun _ => (0 : Fin d → ℂ)) hF contDiffAt_const le_rfl
  · refine (hF.comp q (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_openStrip.mem_nhds hq] with y hys
    simp only [Function.comp_apply, id]
    rw [hW.value _ (by simpa using hys.1)]
    simpa using ((hξ.eq_inverse h ⟨Ioo_subset_Icc_self hys.1, mem_univ _⟩).2).symm

/-- In a holomorphic coordinate of the manifold the variations are a holomorphic family of
injective complex linear maps. -/
theorem exists_coordinate_variation (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hW : IsVariationFamily Tα Tβ x y u W) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) :
    ∃ T : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), DifferentiableAt ℂ T (planePoint q) ∧
      Function.Injective (T (planePoint q)) ∧
      ∀ᶠ y in 𝓝 q, ∀ v, fderiv ℝ (chartAt (Fin d → ℂ) (stripForm u q) ∘ Φ) (y, CR.rep ξ y)
        (0, variation Ψ W y v) = T (planePoint y) v := by
  have hζI : (planePoint q).re ∈ Ioo (0 : ℝ) 1 := by simpa using hq.1
  set x₀ := stripForm u q with hx₀
  have hW0 : W (planePoint q) 0 = x₀ := by rw [hW.value _ hζI]; simp [hx₀]
  set ec := chartAt (Fin d → ℂ) x₀
  set g : ℂ × (Fin d → ℂ) → Fin d → ℂ := fun a => ec (W a.1 a.2) with hg
  have hsrc : W (planePoint q) 0 ∈ ec.source := by rw [hW0]; exact mem_chart_source _ x₀
  have hgω : ContDiffAt ℂ ω g (planePoint q, 0) :=
    (((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).contMDiffAt
      (ec.open_source.mem_nhds hsrc)).comp (planePoint q, (0 : Fin d → ℂ))
      (hW.holomorphic _ hζI)).contDiffAt
  set T : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    fun w => (fderiv ℂ g (w, 0)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ)) with hT
  refine ⟨T, DifferentiableAt.clm_comp ?_ (differentiableAt_const _), ?_, ?_⟩
  · exact ((hgω.fderiv_right (m := 1) le_top).differentiableAt one_ne_zero).comp (planePoint q)
      (differentiableAt_id.prodMk (differentiableAt_const (0 : Fin d → ℂ)))
  · -- injectivity
    have hmd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (W (planePoint q)) 0 :=
      ((contMDiffAt_family hW hq).comp (0 : Fin d → ℂ)
        (contDiff_prodMk_right q).contDiffAt.contMDiffAt).mdifferentiableAt (by simp)
    have hec : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ec (W (planePoint q) 0) :=
      mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) x₀) hsrc
    have hinv := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (x := x₀)
      (y := W (planePoint q) 0) (by rw [extChartAt_source]; exact hsrc)).bijective.1
    have hchain := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) (0 : Fin d → ℂ) hec hmd
    rw [mfderiv_eq_fderiv] at hchain
    have hd : DifferentiableAt ℂ g (planePoint q, 0) := hgω.differentiableAt (by simp)
    have hTd : HasFDerivAt (ec ∘ W (planePoint q)) ((T (planePoint q)).restrictScalars ℝ) 0 :=
      (hd.hasFDerivAt.comp (0 : Fin d → ℂ) (hasFDerivAt_prodMk_right (planePoint q) 0)
        ).restrictScalars ℝ
    rw [hTd.fderiv] at hchain
    intro v w hvw
    refine hW.injective _ hζI (hinv ?_)
    exact (DFunLike.congr_fun hchain v).symm.trans (hvw.trans (DFunLike.congr_fun hchain w))
  -- the identity
  obtain ⟨hF, -, hξd, hqW⟩ := contDiffAt_inverse_family h hW hξ hq
  set L : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] ℂ × (Fin d → ℂ) :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ (Fin d → ℂ))
  have hLa : ∀ a, L a = (planePoint a.1, a.2) := fun a =>
    Prod.ext (Complex.equivRealProdCLM_symm_apply a.1) rfl
  set H : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := ec ∘ Φ with hH
  have hqV : (q, CR.rep ξ q) ∈ V :=
    h.subset_source ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, hξ.mem_ball q⟩
  have hΦsrc : Φ (q, CR.rep ξ q) ∈ ec.source := by
    rw [← hξ.2 q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]; exact mem_chart_source _ x₀
  have hHd : ContDiffAt ℝ 1 H (q, CR.rep ξ q) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      (ec.open_source.mem_nhds hΦsrc)).comp (q, CR.rep ξ q)
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV))).contDiffAt.of_le (by simp)
  have hc : Tendsto (fun y : ℝ × ℝ => (y, (0 : Fin d → ℂ))) (𝓝 q) (𝓝 (q, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto q
  have h1 : ∀ᶠ a in 𝓝 (q, (0 : Fin d → ℂ)), (a.1, W (planePoint a.1) a.2) ∈ O :=
    (continuousAt_fst.prodMk (contMDiffAt_family hW hq).continuousAt).preimage_mem_nhds
      (h.isOpen_target.mem_nhds hqW)
  have h2 : ∀ᶠ a in 𝓝 (q, (0 : Fin d → ℂ)), DifferentiableAt ℂ g (L a) :=
    L.continuous.continuousAt.eventually (show ∀ᶠ b in 𝓝 (L (q, 0)), DifferentiableAt ℂ g b by
      rw [hLa]
      exact ((hgω.of_le (m := 1) le_top).eventually (by simp)).mono fun b hb =>
        hb.differentiableAt one_ne_zero)
  filter_upwards [hc.eventually h1.eventually_nhds, hc.eventually h2,
    hc.eventually (((hF.of_le (m := 1) (by simp)).eventually (by simp))),
    (continuousAt_id.prodMk hξd.continuousAt).eventually (hHd.eventually (by simp)),
    isOpen_openStrip.mem_nhds hq] with y hy hgy hFy hHy hys v
  set F : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun a => Ψ (a.1, W (planePoint a.1) a.2)
  have hF0 : F (y, 0) = CR.rep ξ y := by
    simp only [F]
    rw [hW.value _ (by simpa using hys.1)]
    simpa using (hξ.eq_inverse h ⟨Ioo_subset_Icc_self hys.1, mem_univ _⟩).2
  have hi : HasFDerivAt (fun z : Fin d → ℂ => (y, z))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) 0 := hasFDerivAt_prodMk_right y 0
  have hz : HasFDerivAt (fun z => F (y, z)) (variation Ψ W y) 0 :=
    ((hFy.differentiableAt one_ne_zero).hasFDerivAt.comp 0 hi).differentiableAt.hasFDerivAt
  have hHy' : DifferentiableAt ℝ H (y, F (y, 0)) := by
    rw [hF0]; exact hHy.differentiableAt one_ne_zero
  have e1 := hHy'.hasFDerivAt.comp 0 ((hasFDerivAt_const y (0 : Fin d → ℂ)).prodMk hz)
  have e2 := (hgy.hasFDerivAt.restrictScalars ℝ).comp 0
    ((L.hasFDerivAt (x := (y, (0 : Fin d → ℂ)))).comp 0 hi)
  have hev : (fun z => H (y, F (y, z))) =ᶠ[𝓝 0] fun z => g (L (y, z)) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0 : Fin d → ℂ)).eventually hy]
      with z hz'
    simp only [hH, F, Function.comp_apply, hg, hLa]
    exact congrArg ec (h.right_inv _ hz').2
  have he := DFunLike.congr_fun ((e1.congr_of_eventuallyEq hev.symm).unique e2) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_restrictScalars', hF0, hLa] at he
  rw [he, hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  simp [planePoint]

/-- **The linearised equation of a variation.**  In the open strip the derivative of a family of
variations is injective, smooth and carries the Cauchy-Riemann operator of a function to the
linearised equation. -/
theorem linearised_variation (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hW : IsVariationFamily Tα Tβ x y u W) (hξ : IsSectionOf Φ ρ ξ u)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (StandardDisk.smulI (E := Fin d → ℂ) (X := X)))
    {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (hsol : fderiv ℝ (CR.rep ξ) q (1, 0) +
      GLUB.chartA Φ StandardDisk.smulI (q, CR.rep ξ q) (fderiv ℝ (CR.rep ξ) q (0, 1)) +
        GLUB.chartB Φ StandardDisk.smulI (q, CR.rep ξ q) = 0) :
    Function.Injective (variation Ψ W q) ∧ ContDiffAt ℝ ∞ (variation Ψ W) q ∧
      ∀ M : ℝ × ℝ → Fin d → ℂ, DifferentiableAt ℝ M q →
        fderiv ℝ (fun a => variation Ψ W a (M a)) q (1, 0) +
          GLUB.chartA Φ StandardDisk.smulI (q, CR.rep ξ q)
            (fderiv ℝ (fun a => variation Ψ W a (M a)) q (0, 1)) +
          fderiv ℝ (fun v => GLUB.chartA Φ StandardDisk.smulI (q, v)) (CR.rep ξ q)
            (variation Ψ W q (M q)) (fderiv ℝ (CR.rep ξ) q (0, 1)) +
          fderiv ℝ (fun v => GLUB.chartB Φ StandardDisk.smulI (q, v)) (CR.rep ξ q)
            (variation Ψ W q (M q)) =
        variation Ψ W q (fderiv ℝ M q (1, 0) + I • fderiv ℝ M q (0, 1)) := by
  obtain ⟨T, hTd, hinj, hkey⟩ := exists_coordinate_variation h hW hξ hq
  obtain ⟨-, hTs, hξd, -⟩ := contDiffAt_inverse_family h hW hξ hq
  set x₀ := stripForm u q
  set v₀ := CR.rep ξ q
  have hqV : (q, v₀) ∈ V := h.subset_source ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, hξ.mem_ball q⟩
  set ec := chartAt (Fin d → ℂ) x₀
  have hΦsrc : Φ (q, v₀) ∈ ec.source := by
    rw [← hξ.2 q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]; exact mem_chart_source _ x₀
  refine ⟨fun v w hvw => hinj ?_, hTs, fun M hM => ?_⟩
  · rw [← hkey.self_of_nhds v, hvw, hkey.self_of_nhds w]
  set H : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := ec ∘ Φ with hH
  have hHd : ContDiffAt ℝ 2 H (q, v₀) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      (ec.open_source.mem_nhds hΦsrc)).comp (q, v₀)
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV))).contDiffAt.of_le
        (ENat.LEInfty.out)
  have hsm := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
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
  have key := dbar_fderiv_comp (H := H) (ξ := CR.rep ξ) (δ := fun y => variation Ψ W y (M y)) hHd
    (hid.mono fun v hv => hv.1) (hid.mono fun v hv => hv.2)
    (((hsm.1.contDiffAt hnhd).differentiableAt (by simp)).comp v₀ hin)
    (((hsm.2.contDiffAt hnhd).differentiableAt (by simp)).comp v₀ hin)
    (hξd.differentiableAt (by simp)) ((hTs.differentiableAt (by simp)).clm_apply hM) hsol
  set P : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hP : ∀ y : ℝ × ℝ, P y = planePoint y := fun y => Complex.equivRealProdCLM_symm_apply y
  have hT' := hTd.hasFDerivAt.restrictScalars ℝ
  rw [← hP q] at hT'
  have hTy := ((ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).hasFDerivAt.comp
    (P q) hT').comp q P.hasFDerivAt
  simp only [Function.comp_def, hP] at hTy
  have hη := (hTy.clm_apply hM.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun y => fderiv ℝ H (y, CR.rep ξ y) (0, variation Ψ W y (M y)))
    (hkey.mono fun y hy => hy (M y))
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
  have hR : ∀ (B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (v : Fin d → ℂ),
      ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ B v = B v := fun _ _ => rfl
  apply hG
  refine Eq.trans key.symm ?_
  beta_reduce
  rw [hkey.self_of_nhds]
  have e1 : P ((1 : ℝ), (0 : ℝ)) = 1 := by simp [hP, planePoint]
  have e2 : P ((0 : ℝ), (1 : ℝ)) = I := by simp [hP, planePoint]
  have e3 : fderiv ℂ T (planePoint q) I = I • fderiv ℂ T (planePoint q) 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_restrictScalars', hR,
    smul_apply, ContinuousLinearMap.id_apply, e1, e2, e3, map_add, map_smul, smul_smul,
    I_mul_I, neg_smul, one_smul]
  abel

/-- The values of a disc near the two ends of the strip. -/
theorem exists_forall_stripForm_mem {z : X} {N : Set X} (hN : N ∈ 𝓝 z) :
    (u StripPath.topPoint = z → ∃ T : ℝ, ∀ q ∈ strip, T ≤ q.2 → stripForm u q ∈ N) ∧
      (u StripPath.bottomPoint = z → ∃ T : ℝ, ∀ q ∈ strip, q.2 ≤ T → stripForm u q ∈ N) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨T, hT⟩ := StripPath.exists_forall_mem_top
      (u.continuous.continuousAt.preimage_mem_nhds (hz.symm ▸ hN))
    refine ⟨T, fun q hq ht => ?_⟩
    have := hT (q.2, ⟨q.1, hq.1⟩) ht
    rwa [mem_preimage, ← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm] at this
  · obtain ⟨T, hT⟩ := StripPath.exists_forall_mem_bottom
      (u.continuous.continuousAt.preimage_mem_nhds (hz.symm ▸ hN))
    refine ⟨T, fun q hq ht => ?_⟩
    have := hT (q.2, ⟨q.1, hq.1⟩) ht
    rwa [mem_preimage, ← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm] at this

/-- Near a point `c` where the inverse chart at a fixed time is defined, the variations are
controlled by their coordinates in the chart of `c`. -/
theorem exists_norm_variation_le (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hW : IsVariationFamily Tα Tβ x y u W) {c : X} {t₀ : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), c) ∈ O) :
    ∃ N ∈ 𝓝 c, ∃ C : ℝ, ∀ q ∈ openStrip, stripForm u q ∈ N →
      (∀ᶠ z in 𝓝 (stripForm u q), Ψ (q, z) = Ψ ((q.1, t₀), z)) →
      ‖variation Ψ W q‖ ≤ C *
        ‖fderiv ℝ (fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) c (W (planePoint q) z)) 0‖ := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) c with he
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × (Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun a : ℝ × (Fin d → ℂ) => ((a.1, t₀), e.symm a.2)) (univ ×ˢ e.target) :=
    (((contDiff_fst.prodMk contDiff_const).contMDiff).contMDiffOn).prodMk
      ((contMDiffOn_extChartAt_symm c).comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
  set U : Set (ℝ × (Fin d → ℂ)) := (univ ×ˢ e.target) ∩
    (fun a : ℝ × (Fin d → ℂ) => ((a.1, t₀), e.symm a.2)) ⁻¹' O
  have hU : IsOpen U := hsm.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (isOpen_extChartAt_target c)) h.isOpen_target
  set g : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun a => Ψ ((a.1, t₀), e.symm a.2)
  have hg : ContDiffOn ℝ ∞ g U :=
    (h.contMDiffOn_inverse.comp (hsm.mono inter_subset_left) inter_subset_right).contDiffOn
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, Icc (0 : ℝ) 1 ×ˢ closedBall (e c) r ⊆ U := by
    have hev : ∀ᶠ a in 𝓝 (e c), ∀ s ∈ Icc (0 : ℝ) 1, (s, a) ∈ U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      refine ((continuous_snd.prodMk continuous_fst).tendsto (e c, s)).eventually (hU.mem_nhds ?_)
      exact ⟨⟨mem_univ _, mem_extChartAt_target c⟩,
        by rw [mem_preimage, extChartAt_to_inv]; exact hc s hs⟩
    obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.1 hev
    exact ⟨r, hr, fun a ha => hb ha.2 a.1 ha.1⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (e c) r)).exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU)
  refine ⟨e.source ∩ e ⁻¹' closedBall (e c) r, inter_mem (extChartAt_source_mem_nhds c)
    ((continuousAt_extChartAt c).preimage_mem_nhds (closedBall_mem_nhds _ hr)), C,
    fun q hq hqN hloc => ?_⟩
  set w := fun z => e (W (planePoint q) z)
  have hW0 : W (planePoint q) 0 = stripForm u q := by
    rw [hW.value _ (by simpa using hq.1)]; simp
  have hWm : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (W (planePoint q)) 0 :=
    (contMDiffAt_family hW hq).comp (0 : Fin d → ℂ) (contDiff_prodMk_right q).contDiffAt.contMDiffAt
  have hw : DifferentiableAt ℝ w 0 := by
    refine ((ContMDiffAt.comp (0 : Fin d → ℂ) ?_ hWm).contDiffAt).differentiableAt (by simp)
    rw [hW0]
    exact contMDiffAt_extChartAt' (extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) c ▸ hqN.1)
  have hmem : ((q.1, w 0) : ℝ × (Fin d → ℂ)) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (e c) r :=
    ⟨Ioo_subset_Icc_self hq.1, by simp only [w, hW0]; exact hqN.2⟩
  have hgd : DifferentiableAt ℝ g (q.1, w 0) :=
    ((hg.contDiffAt (hU.mem_nhds (hrU hmem))).differentiableAt (by simp))
  have hev : (fun z => Ψ (q, W (planePoint q) z)) =ᶠ[𝓝 0] g ∘ fun z => (q.1, w z) := by
    have hsrc : W (planePoint q) 0 ∈ e.source := by rw [hW0]; exact hqN.1
    filter_upwards [hWm.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source c).mem_nhds hsrc),
      hWm.continuousAt.eventually (by rw [hW0]; exact hloc)] with z hz hz'
    simp only [g, w, Function.comp_apply]
    rw [e.left_inv hz, hz']
  rw [variation, hev.fderiv_eq, (hgd.hasFDerivAt.comp 0
    ((hasFDerivAt_const q.1 (0 : Fin d → ℂ)).prodMk hw.hasFDerivAt)).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ((norm_nonneg _).trans (hC _ hmem)) (norm_nonneg _)) fun v => ?_
  refine ((fderiv ℝ g (q.1, w 0)).le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (hC _ hmem) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC _ hmem))
  simpa [Prod.norm_def] using (fderiv ℝ w 0).le_opNorm v

/-- At the two ends the variations grow at most like `1 + exp (-π t)`. -/
theorem exists_norm_variation_le_ends (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hu : IsWhitneyDisk Tα Tβ x y u) (hW : IsVariationFamily Tα Tβ x y u W) :
    ∃ T C : ℝ, ∀ q ∈ openStrip, T ≤ |q.2| →
      ‖variation Ψ W q‖ ≤ C * (1 + Real.exp (-(π * q.2))) := by
  obtain ⟨N₁, hN₁, C₁, h₁⟩ := exists_norm_variation_le h hW (c := y) (t₀ := R + 1)
    fun s hs => (h.inverse_top hs (by linarith)).1
  obtain ⟨N₂, hN₂, C₂, h₂⟩ := exists_norm_variation_le h hW (c := x) (t₀ := -(R + 1))
    fun s hs => (h.inverse_bottom hs (by linarith)).1
  obtain ⟨T₁, hT₁⟩ := (exists_forall_stripForm_mem (u := u) hN₁).1 (hu.2.1 _ rfl)
  obtain ⟨T₂, hT₂⟩ := (exists_forall_stripForm_mem (u := u) hN₂).2 (hu.1 _ rfl)
  obtain ⟨R₁, D₁, hD₁⟩ := hW.end_top
  obtain ⟨R₂, D₂, hD₂⟩ := hW.end_bottom
  have hO : ∀ q ∈ openStrip, ∀ t₀ : ℝ, ((q.1, t₀), stripForm u q) ∈ O →
      ∀ᶠ z in 𝓝 (stripForm u q), ((q.1, t₀), z) ∈ O := fun q _ t₀ hm =>
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (h.isOpen_target.mem_nhds hm)
  obtain ⟨T₁', hT₁'⟩ := (exists_forall_stripForm_mem (u := u) (z := y)
    (N := {z | ∀ s ∈ Icc (0 : ℝ) 1, ((s, R + 1), z) ∈ O})
    (isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (h.isOpen_target.preimage (by fun_prop :
        Continuous fun z : X × ℝ => ((z.2, R + 1), z.1))).mem_nhds
          (h.inverse_top hs (by linarith)).1)).1 (hu.2.1 _ rfl)
  obtain ⟨T₂', hT₂'⟩ := (exists_forall_stripForm_mem (u := u) (z := x)
    (N := {z | ∀ s ∈ Icc (0 : ℝ) 1, ((s, -(R + 1)), z) ∈ O})
    (isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (h.isOpen_target.preimage (by fun_prop :
        Continuous fun z : X × ℝ => ((z.2, -(R + 1)), z.1))).mem_nhds
          (h.inverse_bottom hs (by linarith)).1)).2 (hu.1 _ rfl)
  refine ⟨|T₁| + |T₂| + |T₁'| + |T₂'| + |R₁| + |R₂| + |R| + 1,
    |C₁| * |D₁| + |C₂| * |D₂|, fun q hq ht => ?_⟩
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hpos : 0 ≤ 1 + Real.exp (-(π * q.2)) := by positivity
  have key : ∀ {C D m : ℝ}, ‖variation Ψ W q‖ ≤ C * m → 0 ≤ m →
      m ≤ D * (1 + Real.exp (-(π * q.2))) →
      ‖variation Ψ W q‖ ≤ |C| * |D| * (1 + Real.exp (-(π * q.2))) := fun {C D m} hv hm hmD =>
    hv.trans ((mul_le_mul (le_abs_self C) (hmD.trans (mul_le_mul_of_nonneg_right (le_abs_self D)
      hpos)) hm (abs_nonneg C)).trans (le_of_eq (mul_assoc _ _ _).symm))
  have hnn : ∀ {a : ℝ}, 0 ≤ |a| := fun {a} => abs_nonneg a
  rcases le_total 0 q.2 with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    have hT : T₁ ≤ q.2 ∧ T₁' ≤ q.2 ∧ R₁ ≤ q.2 ∧ R < q.2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [le_abs_self T₁, le_abs_self T₁', le_abs_self R₁, le_abs_self R,
          abs_nonneg T₁, abs_nonneg T₂, abs_nonneg T₁', abs_nonneg T₂', abs_nonneg R₁,
          abs_nonneg R₂, abs_nonneg R]
    refine (key (h₁ q hq (hT₁ q hqs hT.1) ?_) (norm_nonneg _) (hD₁ q hq hT.2.2.1)).trans ?_
    · filter_upwards [hO q hq _ (hT₁' q hqs hT.2.1 q.1 hqs.1)] with z hz
      exact (h.inverse_static_pos (t' := q.2) hz (by linarith) hT.2.2.2).2
    · exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C₂, abs_nonneg D₂]) hpos
  · rw [abs_of_nonpos h0] at ht
    have hT : q.2 ≤ T₂ ∧ q.2 ≤ T₂' ∧ q.2 ≤ R₂ ∧ q.2 < -R := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [neg_le_abs T₂, neg_le_abs T₂', neg_le_abs R₂, le_abs_self R,
          abs_nonneg T₁, abs_nonneg T₂, abs_nonneg T₁', abs_nonneg T₂', abs_nonneg R₁,
          abs_nonneg R₂, abs_nonneg R]
    refine (key (h₂ q hq (hT₂ q hqs hT.1) ?_) (norm_nonneg _) (hD₂ q hq hT.2.2.1)).trans ?_
    · filter_upwards [hO q hq _ (hT₂' q hqs hT.2.1 q.1 hqs.1)] with z hz
      exact (h.inverse_static_neg (t' := q.2) hz (by linarith) hT.2.2.2).2
    · exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C₁, abs_nonneg D₁]) hpos

/-- Near a point of an edge the variations extend smoothly, and the extension is real at the
point. -/
theorem exists_edge_extension (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hW : IsVariationFamily Tα Tβ x y u W) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ}
    (hq : q ∈ strip) (hqe : q ∉ openStrip) :
    ∃ ε > 0, ∃ T₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ 1 T₀ (ball q ε ∩ strip) ∧
      EqOn T₀ (variation Ψ W) (ball q ε ∩ openStrip) ∧
      ∀ v ∈ realVectors d, T₀ q v ∈ CR.realSubspace d := by
  obtain ⟨N, hN, r, hr, Q, hQ, hQ0, hQW, hQv⟩ := hW.edge q hq hqe
  obtain ⟨ε₁, hε₁, hεN⟩ := Metric.mem_nhdsWithin_iff.1 hN
  have hqN : q ∈ N := hεN ⟨mem_ball_self hε₁, hq⟩
  obtain ⟨hqO, hΨq⟩ := hξ.eq_inverse h hq
  -- a small window on which the inverse chart is defined
  have hcont : ContinuousWithinAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, Q a.1 a.2))
      (N ×ˢ ball 0 r) (q, 0) :=
    continuousWithinAt_fst.prodMk (hQ.continuousOn (q, 0) ⟨hqN, mem_ball_self hr⟩)
  obtain ⟨ε₂, hε₂, hεO⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.preimage_mem_nhdsWithin
    (h.isOpen_target.mem_nhds (show (q, Q q 0) ∈ O by rw [hQ0 q hqN]; exact hqO)))
  set ε := min ε₁ ε₂
  set r' := min r ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hr' : 0 < r' := lt_min hr hε₂
  set B := ball q ε ∩ strip
  have hBN : B ⊆ N := fun a ha => hεN ⟨ball_subset_ball (min_le_left _ _) ha.1, ha.2⟩
  have hsub : B ×ˢ ball (0 : Fin d → ℂ) r' ⊆ N ×ˢ ball 0 r :=
    prod_mono hBN (ball_subset_ball (min_le_left _ _))
  have hmap : ∀ a ∈ B ×ˢ ball (0 : Fin d → ℂ) r', (a.1, Q a.1 a.2) ∈ O := fun a ha => by
    refine hεO ⟨?_, hsub ha⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.1 ha.1.1).trans_le (min_le_right _ _),
      (mem_ball.1 ha.2).trans_le (min_le_right _ _)⟩
  set G : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun a => Ψ (a.1, Q a.1 a.2)
  have hG : ContDiffOn ℝ ∞ G (B ×ˢ ball 0 r') :=
    (h.contMDiffOn_inverse.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk (hQ.mono hsub))
      hmap).contDiffOn
  have hBu : UniqueDiffOn ℝ B := by
    refine uniqueDiffOn_convex ((convex_ball q ε).inter ((convex_Icc 0 1).prod convex_univ)) ?_
    have hq1 := hq.1
    set δ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
    rw [interior_inter, isOpen_ball.interior_eq, strip, interior_prod_eq, interior_Icc,
      interior_univ]
    refine ⟨(if q.1 ≤ 1 / 2 then q.1 + δ else q.1 - δ, q.2), mem_ball.2 ?_, ?_, mem_univ _⟩
    · rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
      refine ⟨?_, hε⟩
      split_ifs
      · rw [add_sub_cancel_left, abs_of_pos hδ]; linarith
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith
    · show (if q.1 ≤ 1 / 2 then q.1 + δ else q.1 - δ) ∈ Ioo (0 : ℝ) 1
      split_ifs with hle <;> constructor <;> linarith [hq1.1, hq1.2]
  have hu' : UniqueDiffOn ℝ (B ×ˢ ball (0 : Fin d → ℂ) r') := hBu.prod isOpen_ball.uniqueDiffOn
  set T₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    (fderivWithin ℝ G (B ×ˢ ball 0 r') (a, 0)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hT : ∀ a ∈ B, T₀ a = fderiv ℝ (fun z => Ψ (a, Q a z)) 0 := fun a ha => by
    have h1 := ((hG (a, 0) ⟨ha, mem_ball_self hr'⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp (0 : Fin d → ℂ)
      ((hasFDerivAt_prodMk_right a (0 : Fin d → ℂ)).hasFDerivWithinAt (s := ball 0 r'))
      fun z hz => ⟨ha, hz⟩
    exact ((h1.hasFDerivAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).fderiv).symm
  refine ⟨ε, hε, T₀, ?_, fun a ha => ?_, fun v hv => ?_⟩
  · exact ((hG.fderivWithin hu' (m := 1) (WithTop.coe_le_coe.2 le_top)).comp
      (contDiff_prodMk_left (0 : Fin d → ℂ)).contDiffOn fun a ha => ⟨ha, mem_ball_self hr'⟩
      ).clm_comp contDiffOn_const
  · have haB : a ∈ B := ⟨ha.1, Ioo_subset_Icc_self ha.2.1, mem_univ _⟩
    have hQm : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Q a) 0 := by
      refine ((hQ.comp (s := ball 0 r') (contDiff_prodMk_right a).contMDiff.contMDiffOn
        fun z hz => hsub (⟨haB, ball_subset_ball le_rfl hz⟩ : (a, z) ∈ B ×ˢ ball 0 r')
          ).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).mdifferentiableAt (by simp)
    obtain ⟨-, -, -, hWO⟩ := contDiffAt_inverse_family h hW hξ ha.2
    rw [hT a haB, variation, fderiv_inverse_comp h (hmap (a, 0) ⟨haB, mem_ball_self hr'⟩) hQm,
      fderiv_inverse_comp h hWO (((contMDiffAt_family hW ha.2).comp (0 : Fin d → ℂ)
        (contDiff_prodMk_right a).contDiffAt.contMDiffAt).mdifferentiableAt (by simp)),
      hQW a ⟨hBN haB, ha.2⟩]
    have h0 : Q a 0 = W (planePoint a) 0 := by
      rw [hQ0 a (hBN haB), hW.value _ (by simpa using ha.2.1)]; simp
    rw [h0]
  · have hqB : q ∈ B := ⟨mem_ball_self hε, hq⟩
    obtain ⟨γ, hγ, hγ0, hγT, hγd⟩ := hQv v hv
    have hQm : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Q q) 0 := by
      refine ((hQ.comp (s := ball 0 r') (contDiff_prodMk_right q).contMDiff.contMDiffOn
        fun z hz => hsub (⟨hqB, hz⟩ : (q, z) ∈ B ×ˢ ball 0 r')
          ).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).mdifferentiableAt (by simp)
    have hγO : (q, γ 0) ∈ O := by rw [hγ0]; exact hqO
    rw [hT q hqB, fderiv_inverse_comp h (hmap (q, 0) ⟨hqB, mem_ball_self hr'⟩) hQm,
      ContinuousLinearMap.comp_apply, ← hγd, hQ0 q (hBN hqB), ← hγ0,
      ← ContinuousLinearMap.comp_apply, ← fderiv_inverse_comp h hγO hγ]
    set k : ℝ → Fin d → ℂ := fun ε => Ψ (q, γ ε)
    have hk : DifferentiableAt ℝ k 0 :=
      (((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hγO)).mdifferentiableAt
        (by simp)).comp (0 : ℝ) (mdifferentiableAt_const.prodMk hγ)).differentiableAt
    have hball : ∀ᶠ ε in 𝓝 (0 : ℝ), (q, γ ε) ∈ O ∧ k ε ∈ ball (0 : Fin d → ℂ) ρ := by
      refine ((continuousAt_const.prodMk hγ.continuousAt).eventually
        (h.isOpen_target.mem_nhds hγO)).and (hk.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds ?_))
      simp only [k, hγ0, hΨq]
      exact hξ.mem_ball q
    have hreal : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, (k ε i).im = 0 := by
      filter_upwards [hγT, hball] with ε hεT hεb
      have hΦ : Φ (q, k ε) = γ ε := (h.right_inv _ hεb.1).2
      have he : q.1 = 0 ∨ q.1 = 1 := by
        rcases eq_or_lt_of_le hq.1.1 with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (le_antisymm hq.1.2 (not_lt.1 fun h2 => hqe ⟨⟨h', h2⟩, mem_univ _⟩))
      rcases he with he | he
      · have := (h.edge_zero q.2 _ hεb.2).1
        rw [show ((0 : ℝ), q.2) = q from Prod.ext he.symm rfl] at this
        exact this (hΦ ▸ hεT.1 he)
      · have := (h.edge_one q.2 _ hεb.2).1
        rw [show ((1 : ℝ), q.2) = q from Prod.ext he.symm rfl] at this
        exact this (hΦ ▸ hεT.2 he)
    intro i
    have h1 := (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℂ) i)).hasFDerivAt.comp (0 : ℝ) hk.hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hreal.mono fun ε hε' => hε' i))
    exact DFunLike.congr_fun h2 1

/-- The variations extend to the closed strip, real on the edges, growing at most like
`1 + exp (-π t)`. -/
theorem exists_extension_variation (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hu : IsWhitneyDisk Tα Tβ x y u) (hW : IsVariationFamily Tα Tβ x y u W)
    (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ 1 T strip ∧
      EqOn T (variation Ψ W) openStrip ∧
      (∀ q ∈ strip, q ∉ openStrip → ∀ v ∈ realVectors d, T q v ∈ CR.realSubspace d) ∧
      ∃ C : ℝ, ∀ q ∈ strip, ‖T q‖ ≤ C * (1 + Real.exp (-(π * q.2))) := by
  classical
  set T := extendFrom openStrip (variation Ψ W)
  have hcl : strip ⊆ closure openStrip := by
    rw [openStrip, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ), closure_univ]
    exact Subset.rfl
  have hsmooth : ∀ q ∈ openStrip, ContDiffAt ℝ 1 (variation Ψ W) q := fun q hq =>
    (contDiffAt_inverse_family h hW hξ hq).2.1.of_le (by simp)
  have hTi : EqOn T (variation Ψ W) openStrip := fun q hq =>
    extendFrom_eq (subset_closure hq) ((hsmooth q hq).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  have hloc : ∀ q ∈ strip, q ∉ openStrip → ∃ ε > 0, ∃ T₀, ContDiffOn ℝ 1 T₀ (ball q ε ∩ strip) ∧
      EqOn T T₀ (ball q ε ∩ strip) ∧ ∀ v ∈ realVectors d, T₀ q v ∈ CR.realSubspace d := by
    intro q hq hqe
    obtain ⟨ε, hε, T₀, hT₀, heq, hreal⟩ := exists_edge_extension h hW hξ hq hqe
    refine ⟨ε, hε, T₀, hT₀, fun a ha => ?_, hreal⟩
    refine extendFrom_eq (hcl ha.2) ?_
    have hc : Tendsto T₀ (𝓝[ball q ε ∩ openStrip] a) (𝓝 (T₀ a)) :=
      ((hT₀.continuousOn a ha).mono (inter_subset_inter_right _ fun b hb =>
        ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩)).tendsto
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha.1))]
    rw [inter_comm] at hc
    exact hc.congr' (eventually_nhdsWithin_of_forall fun b hb => heq ⟨hb.2, hb.1⟩)
  have hTd : ContDiffOn ℝ 1 T strip := by
    intro q hq
    by_cases hqo : q ∈ openStrip
    · exact ((hsmooth q hqo).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_openStrip.mem_nhds hqo) hTi)).contDiffWithinAt
    · obtain ⟨ε, hε, T₀, hT₀, heq, -⟩ := hloc q hq hqo
      exact ((hT₀ q ⟨mem_ball_self hε, hq⟩).congr heq
        (heq ⟨mem_ball_self hε, hq⟩)).mono_of_mem_nhdsWithin
        (inter_comm strip _ ▸ inter_mem_nhdsWithin strip (ball_mem_nhds q hε))
  refine ⟨T, hTd, hTi, fun q hq hqe v hv => ?_, ?_⟩
  · obtain ⟨ε, hε, T₀, -, heq, hreal⟩ := hloc q hq hqe
    rw [heq ⟨mem_ball_self hε, hq⟩]
    exact hreal v hv
  obtain ⟨S, C, hC⟩ := exists_norm_variation_le_ends h hu hW
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(|S| + 1)) (b := |S| + 1))).exists_bound_of_continuousOn
    (hTd.continuousOn.mono (prod_mono_right (subset_univ _)))
  refine ⟨|C| + |M|, fun q hq => ?_⟩
  have hpos : 0 < Real.exp (-(π * q.2)) := Real.exp_pos _
  rcases le_or_gt |q.2| (|S| + 1) with hle | hlt
  · refine (hM q ⟨hq.1, abs_le.1 hle⟩).trans ((le_abs_self M).trans ?_)
    nlinarith [abs_nonneg C, abs_nonneg M]
  · have hev : ∀ᶠ a in 𝓝[openStrip] q,
        ‖T a‖ ≤ |C| * (1 + Real.exp (-(π * a.2))) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hlt))] with a ha ha'
      rw [hTi ha]
      exact (hC a ha (by linarith [le_abs_self S])).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have : (𝓝[openStrip] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hq)
    have h1 : Tendsto (fun a => ‖T a‖) (𝓝[openStrip] q) (𝓝 ‖T q‖) :=
      ((hTd.continuousOn q hq).mono fun b hb => ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩).norm
    have h2 : Tendsto (fun a : ℝ × ℝ => |C| * (1 + Real.exp (-(π * a.2)))) (𝓝[openStrip] q)
        (𝓝 (|C| * (1 + Real.exp (-(π * q.2))))) :=
      ((by fun_prop : Continuous fun a : ℝ × ℝ => |C| * (1 + Real.exp (-(π * a.2)))).tendsto q
        ).mono_left nhdsWithin_le_nhds
    refine (le_of_tendsto_of_tendsto h1 h2 hev).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg M)) (by positivity)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The section of a disc is smooth up to the edges and its derivative tends to zero at the
ends. -/
theorem section_smooth_and_decay (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) :
    ContDiffOn ℝ ∞ (CR.rep ξ) strip ∧
      ∀ ε > 0, ∃ T, ∀ q ∈ strip, T ≤ |q.2| →
        ‖fderivWithin ℝ (CR.rep ξ) strip q (0, 1)‖ ≤ ε := by
  set f : ℝ × ℝ → Fin d → ℂ := fun q => Ψ (q, stripForm u q)
  have hsv := TR.contMDiffOn_stripForm_of_smooth hsm
  have hfd : ContDiffOn ℝ ∞ f strip := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsv) fun q hq => (hξ.eq_inverse h hq).1)
  have hneg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => stripForm u (q.1, -q.2)) strip :=
    hsv.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨R₁, C₁, δ₁, hR₁, hδ₁, h₁⟩ := TR.exists_coordinates_decay h hends.2 hsv (t₀ := R + 1)
    (fun s hs => h.inverse_top hs (by linarith)) (R + 1)
  obtain ⟨R₂, C₂, δ₂, hR₂, hδ₂, h₂⟩ := TR.exists_coordinates_decay h hends.1 hneg
    (t₀ := -(R + 1)) (fun s hs => h.inverse_bottom hs (by linarith)) (R + 1)
  obtain ⟨-, C, δ, hδ, hdec⟩ : GLUB.HasDecayingJet f :=
    GLUB.hasDecayingJet_of_ends (hfd.of_le (by exact_mod_cast le_top)) hδ₁ hδ₂
      (ζ₁ := fun q => Ψ ((q.1, R + 1), stripForm u q))
      (ζ₂ := fun q => Ψ ((q.1, -(R + 1)), stripForm u (q.1, -q.2)))
      (fun q hq => (h.inverse_static_pos (t' := q.2) (h₁ q hq).1 (by linarith)
        (by linarith [show R₁ ≤ q.2 from hq.2])).2)
      (fun q hq => (h.inverse_static_neg (t' := -q.2) (h₂ q hq).1 (by linarith)
        (by linarith [show R₂ ≤ q.2 from hq.2])).2)
      (fun q hq => (h₁ q hq).2) fun q hq => (h₂ q hq).2
  have heq : EqOn (CR.rep ξ) f strip := fun q hq => (hξ.eq_inverse h hq).2.symm
  refine ⟨hfd.congr heq, fun ε hε => ?_⟩
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (eventually_le_nhds hε))
  refine ⟨T, fun q hq ht => ?_⟩
  rw [fderivWithin_congr heq (heq hq)]
  refine ((fderivWithin ℝ f strip q).le_opNorm _).trans ?_
  rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
  exact ((hdec q hq).2).trans (hT _ ht)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- In the open strip the coefficient of order zero of the linearised equation at a section is
made of the derivatives of the coefficients of the equation along the fibre. -/
theorem linZero_chart_apply (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (StandardDisk.smulI (E := Fin d → ℂ) (X := X)))
    (hξ : IsSectionOf Φ ρ ξ u) (ζ : ℝ × ℝ → Fin d → ℂ) {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (v : Fin d → ℂ) :
    TR.linZero (TR.chartLead Φ fun _ => StandardDisk.smulI (E := Fin d → ℂ) (X := X))
        (TR.chartZero Φ fun _ => StandardDisk.smulI (E := Fin d → ℂ) (X := X))
        ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ζ q v =
      fderiv ℝ (fun w => GLUB.chartA Φ StandardDisk.smulI (q, w)) (CR.rep ξ q) v (ζ q) +
        fderiv ℝ (fun w => GLUB.chartB Φ StandardDisk.smulI (q, w)) (CR.rep ξ q) v := by
  set J₀ := StandardDisk.smulI (E := Fin d → ℂ) (X := X) with hJ₀
  set a := TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) with ha
  set b := TR.chartZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) with hb
  have hqI : q.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq.1
  have hqV : (q, CR.rep ξ q) ∈ V :=
    h.subset_source ⟨⟨hqI, mem_univ _⟩, hξ.mem_ball q⟩
  have hsmc := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  have hnhd : V ∩ {c : (ℝ × ℝ) × (Fin d → ℂ) | c.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (q, CR.rep ξ q) :=
    mem_of_superset ((h.isOpen_source.inter (isOpen_Ioo.preimage
      (continuous_fst.comp continuous_fst))).mem_nhds ⟨hqV, hq.1⟩)
      fun c hc => ⟨hc.1, Ioo_subset_Icc_self hc.2⟩
  have hin : DifferentiableAt ℝ (fun v : Fin d → ℂ => (q, v)) (CR.rep ξ q) := by fun_prop
  have hda : HasFDerivAt (fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => a q c)
      ((fderiv ℝ (fun v => GLUB.chartA Φ J₀ (q, v)) (CR.rep ξ q)).comp
        (ContinuousLinearMap.snd ℝ _ _)) ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q) := by
    have h₁ : DifferentiableAt ℝ (fun v => GLUB.chartA Φ J₀ (q, v)) (CR.rep ξ q) :=
      ((hsmc.1.contDiffAt hnhd).differentiableAt (by simp)).comp _ hin
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q))
    exact h₁.hasFDerivAt.comp ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q) h₂
  have hdb : HasFDerivAt (fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => b q c)
      ((fderiv ℝ (fun v => GLUB.chartB Φ J₀ (q, v)) (CR.rep ξ q)).comp
        (ContinuousLinearMap.snd ℝ _ _)) ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q) := by
    have h₁ : DifferentiableAt ℝ (fun v => GLUB.chartB Φ J₀ (q, v)) (CR.rep ξ q) :=
      ((hsmc.2.contDiffAt hnhd).differentiableAt (by simp)).comp _ hin
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q))
    exact h₁.hasFDerivAt.comp ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q) h₂
  rw [TR.linZero_apply, hda.fderiv, hdb.fderiv]
  rfl

/-- For fields of linear maps that are invertible inside, real on the edges and grow at most like
`1 + exp (-π t)`, every test function is the image of the Cauchy-Riemann operator of a map whose
images are bounded and real on the edges. -/
theorem exists_bounded_preimage {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C : ℝ}
    (hinv : ∀ q ∈ openStrip, (T q).IsInvertible)
    (hTs : ∀ q ∈ openStrip, ContDiffAt ℝ ∞ T q)
    (hTe : ∀ q ∈ strip, q ∉ openStrip → ∀ v ∈ realVectors d, T q v ∈ CR.realSubspace d)
    (hC : ∀ q ∈ strip, ‖T q‖ ≤ C * (1 + Real.exp (-(π * q.2))))
    {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ openStrip) :
    ∃ M : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ M ∧
      (∀ t : ℝ, T (0, t) (M (0, t)) ∈ CR.realSubspace d ∧
        T (1, t) (M (1, t)) ∈ CR.realSubspace d) ∧
      (∃ B, ∀ q ∈ strip, ‖T q (M q)‖ ≤ B) ∧
      ∀ q ∈ openStrip, T q (fderiv ℝ M q (1, 0) + I • fderiv ℝ M q (0, 1)) = f q := by
  classical
  set F : ℝ × ℝ → Fin d → ℂ := fun q => (T q).inverse (f q) with hF
  have hF0 : ∀ q, q ∉ tsupport f → F q = 0 := fun q hq => by
    simp [hF, image_eq_zero_of_notMem_tsupport hq]
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ tsupport f
    · exact (((hinv q (hfs hq)).contDiffAt_map_inverse).comp q (hTs q (hfs hq))).clm_apply
        hf.contDiffAt
    · exact (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hq) hF0)
  have hFts : tsupport F ⊆ tsupport f :=
    closure_minimal (fun q hq => by_contra fun hq' => hq (hF0 q hq')) (isClosed_tsupport f)
  have hk : ∀ k, ∃ M : ℝ × ℝ → ℂ, ContDiff ℝ ∞ M ∧
      (∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 →
        fderiv ℝ M q (1, 0) + I * fderiv ℝ M q (0, 1) = F q k) ∧
      (∀ t : ℝ, (M (0, t)).im = 0 ∧ (M (1, t)).im = 0) ∧
      ∃ C : ℝ, ∀ q : ℝ × ℝ, ‖M q‖ * (1 + Real.exp (-(π * q.2))) ≤ C := fun k => by
    have hs : tsupport (fun q => F q k) ⊆ tsupport F :=
      closure_mono fun q hq hq' => hq (congrFun hq' k)
    exact exists_strip_dbar_eq (contDiff_pi.1 hFs k)
      (hfc.of_isClosed_subset (isClosed_tsupport _) (hs.trans hFts)) (hs.trans (hFts.trans hfs))
  choose M hMs hMeq hMr CM hCM using hk
  set Mv : ℝ × ℝ → Fin d → ℂ := fun q k => M k q
  have hMd : ContDiff ℝ ∞ Mv := contDiff_pi.2 hMs
  refine ⟨Mv, hMd, fun t => ?_, ⟨|C| * ∑ k, |CM k|, fun q hq => ?_⟩, fun q hq => ?_⟩
  · exact ⟨hTe (0, t) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (fun h => lt_irrefl _ h.1.1) _
        fun k => (hMr k t).1,
      hTe (1, t) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ (fun h => lt_irrefl _ h.1.2) _
        fun k => (hMr k t).2⟩
  · have hpos : 0 < 1 + Real.exp (-(π * q.2)) := by positivity
    have hMb : ‖Mv q‖ ≤ (∑ k, |CM k|) / (1 + Real.exp (-(π * q.2))) := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)
        hpos.le)).2 fun k => ?_
      rw [le_div_iff₀ hpos]
      exact (hCM k q).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |CM k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))
    calc ‖T q (Mv q)‖ ≤ ‖T q‖ * ‖Mv q‖ := (T q).le_opNorm _
      _ ≤ |C| * (1 + Real.exp (-(π * q.2))) *
            ((∑ k, |CM k|) / (1 + Real.exp (-(π * q.2)))) :=
          mul_le_mul ((hC q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpos.le)) hMb
            (norm_nonneg _) (mul_nonneg (abs_nonneg _) hpos.le)
      _ = |C| * ∑ k, |CM k| := by field_simp
  · have hMq : fderiv ℝ Mv q (1, 0) + I • fderiv ℝ Mv q (0, 1) = F q := by
      funext k
      rw [fderiv_pi fun k => (hMs k).differentiable (by simp) q]
      simpa using hMeq k q (Ioo_subset_Icc_self hq.1)
    rw [hMq]
    exact (hinv q hq).self_apply_inverse _

/-- A disc whose linearised equation has closed range and that has a family of variations is
regular. -/
theorem isRegularDisc_of_isVariationFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R)
    (hcoeff : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => StandardDisk.smulI (E := Fin d → ℂ) (X := X))
      (TR.chartZero Φ fun _ => StandardDisk.smulI (E := Fin d → ℂ) (X := X)))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (StandardDisk.smulI (E := Fin d → ℂ) (X := X)))
    (hWd : IsWhitneyDisk Tα Tβ x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hclosed : IsClosed
      (range (TR.linearisation Φ (StandardDisk.smulI (E := Fin d → ℂ) (X := X)) ξ)))
    (hW : IsVariationFamily Tα Tβ x y u W) :
    TR.IsRegularDisc p (StandardDisk.smulI (E := Fin d → ℂ) (X := X)) Tα Tβ x y u := by
  classical
  refine ⟨Φ, Ψ, V, O, ρ, R, h, ξ, hξ, ?_⟩
  set J₀ := StandardDisk.smulI (E := Fin d → ℂ) (X := X) with hJ₀
  set a := TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) with ha
  set b := TR.chartZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) with hb
  obtain ⟨hξs, hξ0⟩ := section_smooth_and_decay h hsm hends hξ
  have hξ1 : ContDiffOn ℝ 1 (CR.rep ξ) strip := hξs.of_le (by simp)
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => fderivWithin ℝ (CR.rep ξ) strip q (0, 1)
  have hζc : ContinuousOn ζ strip :=
    (hξ1.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl).clm_apply continuousOn_const
  set z : EuclideanSpace ℝ (Fin 0) × StripSections d p := (0, ξ)
  have hz : z ∈ TR.stripDomain univ ρ := ⟨mem_univ _, hξ.1⟩
  have hlin := TR.fderiv_stripMap_comp_inr hcoeff hp hp' hz hζc hξ0 (TR.jet_snd_snd_ae_eq hξ1)
  obtain ⟨hJc, hAc, ⟨C, hC⟩, -⟩ := TR.linCoeff_props hcoeff hp hp' hz hζc hξ0
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp.le
  unfold TR.IsRegularZero
  rw [show TR.linearisation Φ J₀ ξ = _ from hlin] at hclosed
  rw [hlin]
  obtain ⟨T, hTd, hTi, hTe, CT, hCT⟩ := exists_extension_variation h hWd hW hξ
  obtain ⟨-, hsd, -, heq⟩ := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hu fun q hq => (hξ.eq_inverse h hq).1
  have hnh : ∀ q ∈ openStrip, strip ∈ 𝓝 q := fun q hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) fun b hb =>
      ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  have hsol : ∀ q ∈ openStrip, fderiv ℝ (CR.rep ξ) q (1, 0) +
      GLUB.chartA Φ J₀ (q, CR.rep ξ q) (fderiv ℝ (CR.rep ξ) q (0, 1)) +
        GLUB.chartB Φ J₀ (q, CR.rep ξ q) = 0 := fun q hq => by
    have hev : CR.rep ξ =ᶠ[𝓝 q] fun a => Ψ (a, stripForm u a) :=
      Filter.eventually_of_mem (hnh q hq) fun a ha => (hξ.eq_inverse h ha).2.symm
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact heq q hq.1
  have hinv : ∀ q ∈ openStrip, (variation Ψ W q).IsInvertible := fun q hq =>
    ⟨(LinearEquiv.ofInjectiveEndo (variation Ψ W q).toLinearMap
      (linearised_variation h hW hξ hJ hq (hsol q hq)).1).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  refine ⟨TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
    h hJ.1 hu hξ, ?_⟩
  refine surjective_linOperator_of_bounded_preimages hp1 hp' hJc hAc hC hclosed
    fun f hf hfc hfs => ?_
  obtain ⟨M, hMd, hMr, hMb, hMeq⟩ := exists_bounded_preimage
    (fun q hq => by rw [hTi hq]; exact hinv q hq)
    (fun q hq => (linearised_variation h hW hξ hJ hq (hsol q hq)).2.1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_openStrip.mem_nhds hq) hTi))
    hTe hCT hf hfc hfs
  refine ⟨fun q => T q (M q), hTd.clm_apply ((hMd.of_le (by simp)).contDiffOn), hMr, hMb,
    fun q hq => ?_⟩
  have hev : (fun a => T a (M a)) =ᶠ[𝓝 q] fun a => variation Ψ W a (M a) :=
    Filter.eventually_of_mem (isOpen_openStrip.mem_nhds hq) fun a ha => by
      show T a (M a) = _; rw [hTi ha]
  obtain ⟨-, -, hlinq⟩ := linearised_variation h hW hξ hJ hq (hsol q hq)
  have hfq : variation Ψ W q (fderiv ℝ M q (1, 0) + I • fderiv ℝ M q (0, 1)) = f q := by
    rw [← hTi hq]; exact hMeq q hq
  have key := hlinq M (hMd.differentiable (by simp) q)
  rw [hfq] at key
  refine Eq.trans ?_ key
  have hζq : ζ q = fderiv ℝ (CR.rep ξ) q (0, 1) := by
    simp only [ζ, fderivWithin_of_mem_nhds (hnh q hq)]
  beta_reduce
  rw [hev.fderiv_eq, hTi hq, linZero_chart_apply h hJ hξ ζ hq, hζq,
    show TR.linLead a z q = GLUB.chartA Φ J₀ (q, CR.rep ξ q) from rfl]
  abel

end NICE

end FloerAnalysis
