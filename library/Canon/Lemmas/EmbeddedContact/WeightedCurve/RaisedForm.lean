/-
Two-forms that count intersections, moved along the line.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickForm

/-!
# Forms that are moved down

A closed two-form that counts intersections, moved along the line, counts the intersections with
discs that are moved.

## Main results

* `EmbeddedContact.boxForm_raise`: the moved form in coordinates.
* `EmbeddedContact.IsCountingForm.comp_raise`: it counts intersections.
-/

open Manifold MeasureTheory Metric Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A form that is moved down, in coordinates. -/
theorem boxForm_raise (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ) (Φ : ℂ × ℂ → ℝ × M) :
    boxForm (fun p => raise s (Φ p)) τ = boxForm Φ fun q => τ (raise s q) := by
  funext p
  have h1 : boxDeriv (fun p => raise s (Φ p)) p = boxDeriv Φ p :=
    congrArg (ContinuousLinearMap.prod · _) (fderiv_add_const (f := fun p => (Φ p).1) s)
  rw [boxForm, h1]
  rfl

/-- The values of a form in coordinates. -/
theorem boxForm_apply (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (Φ : ℂ × ℂ → ℝ × M)
    (p u v : ℂ × ℂ) : boxForm Φ τ p ![u, v] = τ (Φ p) ![boxDeriv Φ p u, boxDeriv Φ p v] :=
  congrArg (τ (Φ p)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Moving along the line is smooth. -/
private theorem contMDiff_raise_line (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise s : ℝ × M → ℝ × M) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => p.1 + s) :=
    h.contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun p : ℝ × M => (p.1 + s, p.2)) := h1.prodMk contMDiff_snd
  exact h2

/-- **Forms that are moved down** count intersections with discs that are moved. -/
theorem IsCountingForm.comp_raise {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ}
    {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsCountingForm Z c τ) (s : ℝ) :
    IsCountingForm (raise s ⁻¹' Z) (fun D => c fun z => raise s (D z)) fun q => τ (raise s q) where
  contDiffOn Φ W hW hΦ := by
    rw [← boxForm_raise]
    exact h.contDiffOn _ W hW ((contMDiff_raise_line s).comp_contMDiffOn hΦ)
  extDeriv_eq_zero Φ W hW hΦ := by
    rw [← boxForm_raise]
    exact h.extDeriv_eq_zero _ W hW ((contMDiff_raise_line s).comp_contMDiffOn hΦ)
  eq_zero p hp := h.eq_zero _ hp
  eq_integral D hD hZ := by
    refine (h.eq_integral _ ((contMDiff_raise_line s).comp hD) hZ).trans ?_
    refine integral_congr_ae (.of_forall fun z => ?_)
    refine congrArg (fun L : ℂ → ℝ × Space => τ (raise s (D z)) ![L 1, L Complex.I])
      (funext fun v => Prod.ext ?_ rfl)
    exact DFunLike.congr_fun
      ((mfderiv_eq_fderiv (f := fun w => (D w).1 + s) (x := z)).trans
        ((fderiv_add_const s).trans mfderiv_eq_fderiv.symm)) v

end EmbeddedContact
