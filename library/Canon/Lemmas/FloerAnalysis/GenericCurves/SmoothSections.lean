/-
The linearised equation of a disc at smooth fields with compact support.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.StaticChart
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.NICE.RegularFrame
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# The linearised equation at smooth fields

A field along a disc that is smooth up to the edges, real there and zero near the ends is a section
of class `W^{1,p}`, and the linearised equation at it is the classical expression.

## Main results

* `FloerAnalysis.GenericCurves.exists_section_of_eq_zero`: smooth fields are sections.
* `FloerAnalysis.GenericCurves.linearisation_ae_eq`: the linearised equation at smooth fields.
* `FloerAnalysis.GenericCurves.apply_linearExpr_eq_zero`: functionals that annihilate it at the
  sections that vanish near a point.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A field on the strip that is continuously differentiable up to the edges, real there and zero
near the ends is a section. -/
theorem exists_section_of_eq_zero (hp' : p ≠ ⊤) {σ : ℝ × ℝ → Fin d → ℂ}
    (hσ : ContDiffOn ℝ 1 σ strip) {T : ℝ} (hT : ∀ q ∈ strip, T ≤ |q.2| → σ q = 0)
    (hr : ∀ t : ℝ, σ (0, t) ∈ CR.realSubspace d ∧ σ (1, t) ∈ CR.realSubspace d) :
    ∃ η : StripSections d p, EqOn (CR.rep η) σ strip := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(|T| + 1)) (b := |T| + 1))).exists_bound_of_continuousOn
    (f := fun q => ‖σ q‖ + ‖fderivWithin ℝ σ strip q‖)
    ((hσ.continuousOn.norm.add (hσ.continuousOn_fderivWithin TR.uniqueDiffOn_strip
      le_rfl).norm).mono (prod_mono_right (subset_univ _)))
  -- beyond the time `|T| + 1` field and derivative vanish
  have hout : ∀ q ∈ strip, |T| + 1 < |q.2| → σ q = 0 ∧ fderivWithin ℝ σ strip q = 0 :=
    fun q hq hqT => by
      have hev : σ =ᶠ[𝓝[strip] q] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hqT))] with q' hq' hqT'
        exact hT q' hq' (by linarith [le_abs_self T, abs_nonneg T])
      have h0 := hT q hq (by linarith [le_abs_self T])
      exact ⟨h0, by rw [hev.fderivWithin_eq h0, fderivWithin_const_apply]⟩
  have hbd : ∀ q ∈ strip, ‖σ q‖ ≤ |B| * Real.exp (|T| + 1) * Real.exp (-1 * |q.2|) ∧
      ‖fderivWithin ℝ σ strip q‖ ≤ |B| * Real.exp (|T| + 1) * Real.exp (-1 * |q.2|) :=
    fun q hq => by
      rcases lt_or_ge (|T| + 1) |q.2| with hqT | hqT
      · rw [(hout q hq hqT).1, (hout q hq hqT).2, norm_zero, norm_zero]
        exact ⟨by positivity, by positivity⟩
      · have h1 := hB q ⟨hq.1, abs_le.1 hqT⟩
        rw [Real.norm_of_nonneg (by positivity)] at h1
        have h2 : |B| ≤ |B| * Real.exp (|T| + 1) * Real.exp (-1 * |q.2|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp (by linarith))
        exact ⟨by linarith [le_abs_self B, norm_nonneg (fderivWithin ℝ σ strip q)],
          by linarith [le_abs_self B, norm_nonneg (σ q)]⟩
  obtain ⟨η, hη⟩ := TR.exists_section_of_decay (p := p) hp' hσ hr one_pos hbd
  exact ⟨η, CR.rep_eqOn η hσ.continuousOn (hη.mono fun q hq => congrArg Prod.fst hq)⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- At a section with a smooth representative the linearisation is the classical expression. -/
theorem linearisation_ae_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    {η : StripSections d p} {σ : ℝ × ℝ → Fin d → ℂ} (hσ : ContDiffOn ℝ 1 σ openStrip)
    (hη : EqOn (CR.rep η) σ strip) :
    linearisation Φ (complexStructurePath X) ξ η =ᵐ[volume.restrict strip]
      linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ := by
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hcoeff := FloerTheory.BorderedUniqueness.isSmoothStripCoeff_chart h
    (P := EuclideanSpace ℝ (Fin 0)) hJ
  obtain ⟨hξs, hξ0⟩ := NICE.section_smooth_and_decay h hsm hends hξ
  have hξ1 : ContDiffOn ℝ 1 (CR.rep ξ) strip := hξs.of_le (by simp)
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => fderivWithin ℝ (CR.rep ξ) strip q (0, 1) with hζ
  have hζc : ContinuousOn ζ strip :=
    (hξ1.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl).clm_apply continuousOn_const
  set z : EuclideanSpace ℝ (Fin 0) × StripSections d p := (0, ξ)
  have hz : z ∈ TR.stripDomain univ ρ := ⟨mem_univ _, hξ.1⟩
  have hlin : linearisation Φ (complexStructurePath X) ξ = _ :=
    hcoeff.fderiv_stripMap_comp_inr hp hp' hz hζc hξ0 (TR.jet_snd_snd_ae_eq hξ1)
  obtain ⟨hJc, hAc, hC, -⟩ := hcoeff.linCoeff_props hp hp' hz hζc hξ0
  rw [hlin]
  refine (TR.linOperator_ae_eq hJc hAc hC η).trans ?_
  have hint : interior strip = openStrip := by
    rw [strip, interior_prod_eq, interior_univ, interior_Icc, openStrip]
  have hjet := jet_ae_eq_of_interior η (f := σ) (hint ▸ hσ) fun q hq => hη (interior_subset hq)
  have hae : ∀ᵐ q ∂(volume.restrict strip), q ∈ openStrip := by
    rw [← restrict_interior_strip, ← hint]
    exact ae_restrict_mem isOpen_interior.measurableSet
  filter_upwards [hjet, hae] with q hq hqo
  rw [hq, linearExpr]
  simp only
  have hζq : ζ q = fderiv ℝ (CR.rep ξ) q (0, 1) := by
    rw [hζ]
    simp only [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hqo)
      (hint ▸ interior_subset))]
  have h1 := NICE.linZero_chart_apply h hJ hξ ζ hqo (σ q)
  rw [hζq] at h1
  rw [add_assoc (_ + _)]
  exact congrArg₂ HAdd.hAdd rfl h1

/-- A functional that kills the linearised equation of the sections that vanish near a point kills
the classical expression for fields that are smooth up to the edges, real there, zero near the
ends and zero near the point. -/
theorem apply_linearExpr_eq_zero (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath X) ξ η) = 0)
    {σ : ℝ × ℝ → Fin d → ℂ} (hσ : ContDiffOn ℝ 1 σ strip) {T : ℝ}
    (hT : ∀ q ∈ strip, T ≤ |q.2| → σ q = 0)
    (hr : ∀ t : ℝ, σ (0, t) ∈ CR.realSubspace d ∧ σ (1, t) ∈ CR.realSubspace d)
    (h0 : ∀ᶠ q in 𝓝[strip] q₀, σ q = 0) :
    ∃ hm : MemLp (linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ) p (volume.restrict strip),
      l (hm.toLp _) = 0 := by
  obtain ⟨η, hη⟩ := exists_section_of_eq_zero (p := p) hp' hσ hT hr
  have hae := linearisation_ae_eq h hp hp' hsm hends hξ
    (hσ.mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩) hη
  have hm := (memLp_congr_ae hae).1 (Lp.memLp _)
  refine ⟨hm, (congrArg l (Lp.ext (hm.coeFn_toLp.trans hae.symm))).trans (hl η ?_)⟩
  filter_upwards [h0, self_mem_nhdsWithin] with q hq hqs
  rw [hη hqs, hq]

end FloerAnalysis.GenericCurves
