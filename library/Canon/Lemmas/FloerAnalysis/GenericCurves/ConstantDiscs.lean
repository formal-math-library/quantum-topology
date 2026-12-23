/-
The linearised equation of a constant disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LinearFrame
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeans

/-!
# Constant discs

In a frame that does not depend on the time, neither does the potential of a constant disc: it is
the logarithmic derivative of the frame along the interval.

## Main result

* `FloerAnalysis.GenericCurves.gaugePotential_const`: the potential of a constant disc.
-/

open Complex Filter FloerAnalysis.Orientation FloerAnalysis.TR HeegaardFloer Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y z : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ξ : StripSections d p} {q : ℝ × ℝ}

/-- **The potential of a constant disc**, in a complex linear frame that does not depend on the
time. -/
theorem gaugePotential_const (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) (.const _ z))
    (hξ : IsSectionOf Φ ρ ξ (.const _ z)) {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G strip) (hGu : ∀ q ∈ strip, Function.Bijective (G q))
    (hGI : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q (I • v)) =
      I • GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v))
    {E : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hE : ContDiffOn ℝ ∞ E (Icc 0 1))
    (hGE : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v) = E q.1 v)
    (hq : q ∈ openStrip) :
    gaugePotential (Transverse.chartRep Φ (complexStructurePath X) (CR.rep ξ)) G q =
      Ring.inverse (E q.1) * deriv E q.1 := by
  have hnh : strip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hq) fun b hb =>
    ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  have hqs : q ∈ strip := mem_of_mem_nhds hnh
  have hV (a : ℝ × ℝ) (ha : a ∈ strip) : (a, CR.rep ξ a) ∈ V := h.subset_source ⟨ha, hξ.mem_ball a⟩
  have hz (a : ℝ × ℝ) (ha : a ∈ strip) : Φ (a, CR.rep ξ a) = z :=
    (hξ.2 a ha).symm.trans (stripForm_const z a)
  have hJ := isAlmostComplexPath_complexStructurePath (d := d) (X := X)
  obtain ⟨-, hsm, -, heq⟩ := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hhol fun q hq => (hξ.eq_inverse h hq).1
  have hev : CR.rep ξ =ᶠ[𝓝 q] fun a => Ψ (a, stripForm (.const _ z) a) :=
    eventually_of_mem hnh fun a ha => (hξ.eq_inverse h ha).2.symm
  have hξd : DifferentiableAt ℝ (CR.rep ξ) q :=
    ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).congr_of_eventuallyEq hev).differentiableAt
      (by simp)
  -- the coordinates near the disc
  let e := chartAt (Fin d → ℂ) z
  have hO : V ∩ Φ ⁻¹' e.source ∈ 𝓝 (q, CR.rep ξ q) :=
    (h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source e.open_source).mem_nhds
      ⟨hV q hqs, by rw [mem_preimage, hz q hqs]; exact mem_chart_source _ z⟩
  have hin : ContinuousAt (fun v : Fin d → ℂ => (q, v)) (CR.rep ξ q) := by fun_prop
  have hid : ∀ᶠ v in 𝓝 (CR.rep ξ q), _ ∧ _ := (hin.eventually hO).mono fun v hv =>
    fibreDeriv_chartA_smulI (Φ := Φ) (q := (q, v)) (e := e)
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hv.1)).mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) z) hv.2) (h.isInvertible _ hv.1)
  have hAB := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  have hV' : V ∩ {a : (ℝ × ℝ) × (Fin d → ℂ) | a.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (q, CR.rep ξ q) :=
    inter_mem (mem_of_superset hO inter_subset_left)
      ((continuous_fst.comp continuous_fst).continuousAt (Icc_mem_nhds hq.1.1 hq.1.2))
  have hH : ContDiffAt ℝ 2 (e ∘ Φ) (q, CR.rep ξ q) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds (mem_of_mem_nhds hO).2)).comp (q, CR.rep ξ q)
        (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds (hV q hqs)))).contDiffAt.of_le
          ENat.LEInfty.out
  refine ContinuousLinearMap.ext fun v => ?_
  have hGd : DifferentiableAt ℝ (fun a => G a v) q :=
    ((hG.contDiffAt hnh).differentiableAt (by simp)).clm_apply (differentiableAt_const v)
  have key := dbar_fderiv_comp (H := e ∘ Φ) (ξ := CR.rep ξ) (δ := fun a => G a v) hH
    (hid.mono fun v hv => hv.1) (hid.mono fun v hv => hv.2)
    (((hAB.1.contDiffAt hV').differentiableAt (by simp)).comp _ (by fun_prop))
    (((hAB.2.contDiffAt hV').differentiableAt (by simp)).comp _ (by fun_prop)) hξd hGd (by
      rw [hev.fderiv_eq, hev.eq_of_nhds]
      exact heq q hq.1)
  have hM (a : ℝ × ℝ) (ha : a ∈ strip) (w : Fin d → ℂ) :
      fderiv ℝ (e ∘ Φ) (a, CR.rep ξ a) (0, w) = GLUB.fibreDeriv Φ (a, CR.rep ξ a) w := by
    have h1 := Transverse.frameInChart_chartRep (J := complexStructurePath X) h (hV a ha) (z := z)
      (by rw [hz a ha]; exact mem_chart_source _ z)
    rw [frameInChart_eq, Transverse.map_chartRep, hz a ha, chartDeriv_self] at h1
    exact (DFunLike.congr_fun h1 w).symm
  have h1 : (fun a => fderiv ℝ (e ∘ Φ) (a, CR.rep ξ a) (0, G a v)) =ᶠ[𝓝 q] fun a => E a.1 v := by
    filter_upwards [hnh] with a ha using (hM a ha _).trans (hGE a ha v)
  have h2 : HasDerivAt (fun s => E s v) (deriv E q.1 v) q.1 := by
    have h3 := ((hE.contDiffAt (Icc_mem_nhds hq.1.1 hq.1.2)).differentiableAt
      (by simp)).hasDerivAt.clm_apply (hasDerivAt_const q.1 v)
    simpa using h3
  have h3 := h2.hasFDerivAt.comp (f := Prod.fst) q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [h1.fderiv_eq, show fderiv ℝ (fun a : ℝ × ℝ => E a.1 v) q = _ from h3.fderiv] at key
  have h4 := linearExpr_frame (Φ := Φ) (ξ := CR.rep ξ) hG hGu hGI
    (fun a ha => h.isInvertible _ (hV a ha)) (b := fun _ => v) contDiff_const hnh
  have h5 : E q.1 (gaugePotential (Transverse.chartRep Φ (complexStructurePath X) (CR.rep ξ))
      G q v) = deriv E q.1 v := by
    have h6 : GLUB.fibreDeriv Φ (q, CR.rep ξ q)
        (linearExpr Φ (complexStructurePath X) (CR.rep ξ) (fun a => G a v) q) = deriv E q.1 v :=
      (hM q hqs _).symm.trans (key.symm.trans (by simp))
    rw [h4, hGE q hqs] at h6
    simpa using h6
  have h6 : IsUnit (E q.1) := by
    have h7 : GLUB.fibreDeriv Φ (q, CR.rep ξ q) ∘ G q = E q.1 := funext (hGE q hqs)
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      (h7 ▸ (h.isInvertible _ (hV q hqs)).bijective.comp (hGu q hqs))
  rw [mul_apply_eq_comp, ← h5]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ h6) _).symm

end FloerAnalysis.GenericCurves
