/-
The diagonal terms of order zero of the model Cauchy-Riemann operators.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModeODE
import Canon.Lemmas.FloerAnalysis.CR.Space

/-!
# Diagonal terms of order zero

The model operators are `∂/∂s + i ∂/∂t + i diag (κ k t)` with real values on both edges.

## Main results

* `FloerAnalysis.CR.diagTerm`: the term `i diag (κ k t)`.
* `FloerAnalysis.CR.diagTerm_props`: it is continuous and bounded when the coefficients are
  continuous and eventually constant.
-/

open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ}

/-- The term of order zero `v ↦ (i κ k t v k)_k` at the point `(s, t)`. -/
def diagTerm (κ : Fin d → ℝ → ℝ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    ((κ k x.2 : ℂ) * Complex.I) • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ)

/-- The value of the diagonal term. -/
@[simp]
theorem diagTerm_apply (κ : Fin d → ℝ → ℝ) (x : ℝ × ℝ) (v : Fin d → ℂ) :
    diagTerm κ x v = fun k => ((κ k x.2 : ℂ) * Complex.I) * v k :=
  rfl

/-- A bound on the coefficients bounds the diagonal term. -/
theorem norm_diagTerm_le {κ : Fin d → ℝ → ℝ} {x : ℝ × ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |κ k x.2| ≤ C) : ‖diagTerm κ x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [diagTerm_apply, pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (h k) (norm_le_pi_norm v k) (norm_nonneg _) hC

/-- The diagonal term is continuous when the coefficients are. -/
theorem continuous_diagTerm {κ : Fin d → ℝ → ℝ} (hκ : ∀ k, Continuous (κ k)) :
    Continuous (diagTerm κ) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun k => ?_
  exact ((Complex.continuous_ofReal.comp ((hκ k).comp continuous_snd)).mul
    continuous_const).mul continuous_const

/-- For continuous coefficients that are eventually constant the diagonal term is continuous and
bounded on the strip. -/
theorem diagTerm_props {κ : Fin d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
    (h : ∀ k, HasEndValues (κ k) (a k) (b k) T) :
    ContinuousOn (diagTerm κ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖diagTerm κ x‖ ≤ C := by
  refine ⟨(continuous_diagTerm fun k => (h k).continuous).continuousOn, ?_⟩
  have hk : ∀ k, ∃ C, ∀ t, |κ k t| ≤ C := fun k => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      (h k).continuous.continuousOn
    refine ⟨max C (max |a k| |b k|), fun t => ?_⟩
    rcases le_total t (-T) with ht | ht
    · rw [(h k).left t ht]
      exact (le_max_left _ _).trans (le_max_right _ _)
    rcases le_total T t with ht' | ht'
    · rw [(h k).right t ht']
      exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hC t ⟨ht, ht'⟩).trans (le_max_left _ _)
  choose C hC using hk
  refine ⟨∑ k, |C k|, fun x _ => norm_diagTerm_le (Finset.sum_nonneg fun k _ => abs_nonneg _)
    fun k => ((hC k x.2).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ k))⟩

end FloerAnalysis.CR
