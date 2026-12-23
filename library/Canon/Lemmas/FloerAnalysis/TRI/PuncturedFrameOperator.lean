/-
The linearised equation of the punctured strip in a frame.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedIndex

/-!
# The linearised equation in a frame

At a section with a representative of class `C¹` the derivative of the equation of the punctured
strip in the section is, in a gauge in which its leading coefficient is `K(1, ·)`, the operator of a
framed strip, so it is Fredholm of the index of the turning angles.

## Main results

* `FloerAnalysis.Punctured.IsFramedStrip.isFredholm_index_of_frame`: the index of the linearised
  equation.
-/

open Set Filter MeasureTheory HeegaardFloer
open scoped Real ContDiff Topology ENNReal
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ} {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P}
  {b : TR.ZeroCoeff d P} {z : P × PuncturedSections d hC p}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The index of the linearised equation.**  If a gauge `G` turns the leading coefficient at the
section into `K(1, ·)` and the term of order zero into `B`, for a framed strip `(K, B)`, the
derivative in the section is Fredholm with the index of the turning angles. -/
theorem IsFramedStrip.isFredholm_index_of_frame (hK : IsFramedStrip C K B φp φm ψ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hφp : ∀ k, ∀ n : ℤ, φp k ≠ n * π) (hφm : ∀ k, ∀ n : ℤ, φm k ≠ n * π)
    (hψ : ∀ c k, ∀ n : ℤ, ψ c k ≠ n * π) (hab : IsPuncturedCoeff C U ρ R a b)
    (hz : z ∈ puncturedDomain U ρ) (hf : ContDiffOn ℝ 1 (rep z.2) openStrip)
    (hG : IsScaledGauge C G) (hG' : IsScaledGauge C fun x => Ring.inverse (G x))
    (hGu : ∀ x ∈ openStrip, IsUnit (G x))
    (hlead : ∀ x ∈ openStrip, a x (z.1, rep z.2 x) * G x = G x * K (1, x))
    (hterm : ∀ x ∈ openStrip, fderiv ℝ G x (1, 0) +
      a x (z.1, rep z.2 x) * fderiv ℝ G x (0, 1) +
        ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (fderiv ℝ (rep z.2) x (0, 1))).comp
            (fderiv ℝ (fun v => a x (z.1, v)) (rep z.2 x)) +
          fderiv ℝ (fun v => b x (z.1, v)) (rep z.2 x)) * G x = G x * B x) :
    IsFredholm ((fderiv ℝ (puncturedMap a b) z).comp
        (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p))) ∧
      ((fderiv ℝ (puncturedMap a b) z).comp
          (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p))).toLinearMap.index =
        ∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋ - ∑ c, ∑ k, ⌊ψ c k / π⌋ - (C.card * d : ℕ) := by
  have hinv : ∀ x ∈ openStrip, ∀ v, Ring.inverse (G x) (G x v) = v ∧
      G x (Ring.inverse (G x) v) = v := fun x hx v =>
    ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hGu x hx)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hGu x hx)) v⟩
  obtain ⟨e, e', he, he'⟩ := exists_gaugeEquiv (p := p) (hC := hC) hG hG' hinv
  set D := (fderiv ℝ (puncturedMap a b) z).comp
    (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p))
  set L := (e'.symm : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure C)) ∘L D ∘L
    (e : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC p) with hLdef
  have hζ : (fun x => ((z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2)
      =ᵐ[puncturedMeasure C] fun x => scale C x • fderiv ℝ (rep z.2) x (0, 1) :=
    (jet_ae_eq_fderiv z.2 hf).mono fun x hx => by simp [hx]
  have hL : ∀ η : PuncturedSections d hC p, L η =ᵐ[puncturedMeasure C] fun x =>
      ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
        K (1, x) ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
        scale C x • B x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1 := by
    intro η
    filter_upwards [he' (L η), fderiv_puncturedMap_slice_ae hp hp' hab hz hζ (e η), he η,
      ae_mem_interior C] with x h₁ h₂ h₃ hx
    have hxo : x ∈ openStrip := interior_strip_eq_openStrip ▸ hx
    have hLe : e' (L η) = D (e η) := by simp [hLdef]
    rw [hLe] at h₁
    refine (hinv x hxo _).1.symm.trans ?_
    rw [← h₁, h₂, h₃]
    set η' := (η : Lp (TR.Jet d) p (puncturedMeasure C)) x
    refine Eq.trans (congrArg (fun v => Ring.inverse (G x) v) ?_) (hinv x hxo _).1
    have hl : ∀ v, a x (z.1, rep z.2 x) (G x v) = G x (K (1, x) v) := fun v =>
      DFunLike.congr_fun (hlead x hxo) v
    have ht := DFunLike.congr_fun (hterm x hxo) η'.1
    simp only [mul_apply_eq_comp, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] at ht
    simp only [gaugeField, CR.gaugeJet_apply, linLead, linZero, map_add, map_smul, smul_apply,
      ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply, hl]
    rw [← ht]
    simp only [smul_add]
    abel
  obtain ⟨hF, hI⟩ := hK.isFredholm_index hC hp hp' hφp hφm hψ hL
  obtain ⟨hF', hI'⟩ := FloerAnalysis.isFredholm_equiv_comp hF e.symm e'
  have heq : (e' : _ →L[ℝ] _) ∘L L ∘L
      (e.symm : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC p) = D := by
    refine ContinuousLinearMap.ext fun η => ?_
    simp [hLdef]
  rw [heq] at hF' hI'
  exact ⟨hF', hI'.trans hI⟩

end FloerAnalysis.Punctured
