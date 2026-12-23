/-
The kernel of the linearised equation on the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedLinearisation
import Canon.Lemmas.FloerAnalysis.TRI.ZeroTriangle

/-!
# The kernel of the linearised equation

At a zero of the equation on the punctured strip the elements of the kernel of the derivative in
the sections solve a linear Cauchy-Riemann system with smooth coefficients in the open strip, so
they are smooth there and solve it classically.

## Main results

* `FloerAnalysis.Punctured.contDiffOn_rep_of_mem_ker_slice`: regularity of the kernel.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P} {ρ R : ℝ}
  {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} {c : P}

/-- **Interior regularity of the kernel.**  An element of the kernel of the derivative in the
sections at a zero is smooth in the open strip and solves the linearised equation there. -/
theorem contDiffOn_rep_of_mem_ker_slice (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) {ξ δ : PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (h0 : puncturedMap a b (c, ξ) = 0)
    (hδ : fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ δ = 0) :
    ContDiffOn ℝ ∞ (rep δ) openStrip ∧ ∀ x ∈ openStrip, fderiv ℝ (rep δ) x (1, 0) +
      a x (c, rep ξ x) (fderiv ℝ (rep δ) x (0, 1)) +
      fderiv ℝ (fun v => a x (c, v)) (rep ξ x) (rep δ x) (fderiv ℝ (rep ξ) x (0, 1)) +
      fderiv ℝ (fun v => b x (c, v)) (rep ξ x) (rep δ x) = 0 := by
  obtain ⟨r, hrρ, hr⟩ := hξ
  obtain ⟨hξs, -⟩ := contDiffOn_rep_of_zero hp hp' hab hc ⟨r, hrρ, hr⟩ h0
  have hz : (c, ξ) ∈ puncturedDomain U ρ := ⟨hc, r, hrρ, hr⟩
  have hdiff : DifferentiableAt ℝ (puncturedMap a b) (c, ξ) :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)).differentiableAt (by simp)
  have hδ' : (fderiv ℝ (puncturedMap a b) (c, ξ)).comp
      (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p)) δ = 0 := by
    rwa [← (hdiff.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)).fderiv]
  -- the coefficients of the linearised equation
  let ξt : ℝ × ℝ → Fin d → ℂ := fun q => fderiv ℝ (rep ξ) q (0, 1)
  let a₁ : TR.LeadCoeff d P := fun q _ => a q (c, rep ξ q)
  let b₁ : TR.ZeroCoeff d P := fun q w =>
    fderiv ℝ (fun v => a q (c, v)) (rep ξ q) w.2 (ξt q) +
      fderiv ℝ (fun v => b q (c, v)) (rep ξ q) w.2
  obtain ⟨ha, hb⟩ := contDiffOn_slice hab hc
  obtain ⟨-, hfa⟩ := contDiffOn_fibreFDeriv (f := fun q v => a q (c, v)) ha
  obtain ⟨-, hfb⟩ := contDiffOn_fibreFDeriv (f := fun q v => b q (c, v)) hb
  have hsub : openStrip ⊆ puncturedStrip C := openStrip_subset_puncturedStrip
  have hball : ∀ q, rep ξ q ∈ Metric.ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)
  obtain ⟨Kδ, -, hKδ⟩ := exists_norm_rep_le (d := d) (hC := hC) hp hp'
  let ρ₁ := Kδ * ‖δ‖ + 1
  have hgraph : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (Fin d → ℂ) => (z.1, rep ξ z.1))
      (openStrip ×ˢ Metric.ball 0 ρ₁) :=
    contDiff_fst.contDiffOn.prodMk (hξs.comp contDiff_fst.contDiffOn fun z hz => hz.1)
  have hgm : MapsTo (fun z : (ℝ × ℝ) × (Fin d → ℂ) => (z.1, rep ξ z.1))
      (openStrip ×ˢ Metric.ball 0 ρ₁) (puncturedStrip C ×ˢ Metric.ball 0 ρ) :=
    fun z hz => ⟨hsub hz.1, hball z.1⟩
  have hξt : ContDiffOn ℝ ∞ ξt openStrip :=
    (hξs.fderiv_of_isOpen isOpen_openStrip (m := ∞) (by norm_num)).clm_apply contDiffOn_const
  have hA₁ : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (Fin d → ℂ) => a₁ z.1 (c, z.2))
      (openStrip ×ˢ Metric.ball 0 ρ₁) := ha.comp hgraph hgm
  have hB₁ : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (Fin d → ℂ) => b₁ z.1 (c, z.2))
      (openStrip ×ˢ Metric.ball 0 ρ₁) :=
    (((hfa.comp hgraph hgm).clm_apply contDiff_snd.contDiffOn).clm_apply
      (hξt.comp contDiff_fst.contDiffOn fun z hz => hz.1)).add
        ((hfb.comp hgraph hgm).clm_apply contDiff_snd.contDiffOn)
  have hA₁2 : ∀ z ∈ openStrip ×ˢ Metric.ball (0 : Fin d → ℂ) ρ₁, ∀ w,
      a₁ z.1 (c, z.2) (a₁ z.1 (c, z.2) w) = -w := fun z hz w =>
    hab.sq_lead z.1 (hsub hz.1) (c, rep ξ z.1) ⟨hc, hball z.1⟩ w
  have hζ : (fun q => ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) q).2.2)
      =ᵐ[puncturedMeasure C] fun q => scale C q • ξt q :=
    (jet_ae_eq_fderiv ξ (hξs.of_le (WithTop.coe_le_coe.2 le_top))).mono fun q hq =>
      congrArg (fun w => w.2.2) hq
  have hae : ∀ᵐ q ∂puncturedMeasure C, TR.jetExpr a₁ (scaledZero C b₁) q
      (c,
        (δ : Lp (TR.Jet d) p (puncturedMeasure C)) q) = 0 := by
    filter_upwards [fderiv_puncturedMap_slice_ae hp hp' hab hz hζ δ,
      Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)] with q h₁ h₂
    rw [hδ', h₂, Pi.zero_apply] at h₁
    rw [h₁]
    simp only [TR.jetExpr, scaledZero, linLead, linZero, a₁, b₁, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, _root_.smul_apply,
      map_smul, smul_add]
  obtain ⟨hδs, hδeq⟩ := contDiffOn_rep_of_ae_zero hp hp' hA₁ hB₁ hA₁2
    ⟨Kδ * ‖δ‖, by simp [ρ₁], hKδ δ⟩ hae
  exact ⟨hδs, fun x hx => (add_assoc _ _ _).trans (hδeq x hx)⟩

end FloerAnalysis.Punctured
