/-
The adjoint of the linearised equation at a regular disc has no solutions.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointSolutions
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The adjoint equation at a regular disc

A field of linear forms along a regular disc, of moderate growth, that is orthogonal to the
linearised equation of all smooth fields with compact support tangent to the tori is zero.

## Main results

* `FloerAnalysis.GenericCurves.exists_linearisation_eq_linOperator`: the linearised equation has
  coefficients with bounded derivatives.
* `FloerAnalysis.GenericCurves.ae_eq_zero_of_forall_linearExpr`: there are no solutions.
-/

open Set MeasureTheory HeegaardFloer Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : TR.StripSections d p}

/-- The coefficients of the linearised equation at a disc that is smooth up to the edges with
exponential ends. -/
theorem exists_linearisation_eq_linOperator (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : TR.IsSectionOf Φ ρ ξ u) :
    ∃ A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip ∧
      HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip ∧ (∀ q ∈ strip, ∀ v, A q (A q v) = -v) ∧
      (∃ k : ℝ, ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
        ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A q v)‖)) ∧
      TR.linearisation Φ J ξ = TR.linOperator A B ∧ ∀ η, ∀ q ∈ openStrip,
        linearExpr Φ J (CR.rep ξ) η q =
          fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q) := by
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hb := (Transverse.exists_bounds_section h hsm hends hξ).1
  have hfr : ∀ q ∈ strip, ‖CR.rep ξ q‖ ≤ r := fun q _ => hr q
  refine ⟨fun q => GLUB.chartA Φ J (q, CR.rep ξ q), Transverse.chartPotential Φ J (CR.rep ξ),
    Transverse.hasUniformDerivBounds_comp_section (R := R + 1) hr0 hrρ
      (Transverse.contDiffOn_chartPotential h hJ).1
      (fun s hs t ht v hv =>
        (hab.static_pos s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
      (fun s hs t ht v hv =>
        (hab.static_neg s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
      hb hfr,
    Transverse.hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb hfr,
    fun q hq v => hab.sq_lead q hq ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q)
      ⟨mem_univ _, mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)⟩ v,
    Transverse.exists_edge_bound hab (add_nonneg h.time_nonneg zero_le_one) hrρ hfr
      fun q _ he => Transverse.rep_mem_realVectors ξ he,
    Transverse.linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ, fun η q hq => ?_⟩
  have hd : fderivWithin ℝ (CR.rep ξ) strip q = fderiv ℝ (CR.rep ξ) q :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_openStrip.mem_nhds hq)
      Transverse.openStrip_subset_strip)
  simp only [linearExpr, Transverse.chartPotential, hd, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, add_assoc]

/-- **No solutions of the adjoint equation.** If the linearised equation is onto at a disc that is
smooth up to the edges with exponential ends, a field of linear forms of moderate growth that is
orthogonal to its values at the smooth sections with compact support is zero. -/
theorem ae_eq_zero_of_forall_linearExpr (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective (TR.linearisation Φ J ξ)) {w : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hw : ∀ δ > 0, IntegrableOn (fun q => Real.exp (-δ * |q.2|) • w q) strip)
    (h0 : ∀ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) →
        ∫ q in strip, w q (linearExpr Φ J (CR.rep ξ) η q) = 0) :
    w =ᵐ[volume.restrict strip] 0 := by
  obtain ⟨A, B, hA, hB, hsq, ⟨k, hk⟩, hlin, hD⟩ :=
    exists_linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  rw [hlin] at hs
  obtain ⟨C, hC⟩ := hA.2 0 le_top
  refine Transverse.ae_eq_zero_of_forall_integral (hA.1 ()).continuousOn
    ⟨C, fun q hq => by simpa using hC () q hq⟩ hw (fun f hf =>
      Transverse.exists_decaying_preimage hp hp' hA hB hsq hk hs hf) fun η hη hηc hηr => ?_
  refine Eq.trans ?_ (h0 η hη hηc hηr)
  rw [← restrict_openStrip]
  exact setIntegral_congr_fun isOpen_openStrip.measurableSet fun q hq => by simp only [hD η q hq]

end FloerAnalysis.GenericCurves
