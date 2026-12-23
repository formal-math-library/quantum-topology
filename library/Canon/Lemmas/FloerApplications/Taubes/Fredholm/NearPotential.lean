/-
Loops near a nondegenerate loop are nondegenerate.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedSolution

/-!
# Nondegenerate potentials are open

The bounded inverse of the operator `∂ₛ + i ∂ₜ + A` shows that all loops near `A` are nondegenerate.

## Main result

* `FarFloer.Taubes.exists_forall_isNondegeneratePotential`
-/

open EmbeddedContact.Ends
open scoped ContDiff

namespace FarFloer.Taubes

/-- **Loops near a nondegenerate loop** are nondegenerate. -/
theorem exists_forall_isNondegeneratePotential {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) : ∃ ε > 0, ∀ B : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ B →
      (∀ t, ‖B t - A t‖ ≤ ε) → IsNondegeneratePotential B := by
  obtain ⟨C, hC, -⟩ := exists_bounded_solution_potential hA.contDiff hA.periodic hA.inner_apply hn
  have hC' : 0 < |C| + 1 := by positivity
  refine ⟨(2 * (|C| + 1))⁻¹, by positivity, fun B hB hBA ξ hξ hξp h => ?_⟩
  have hs : ContDiff ℝ ∞ ξ := contDiff_of_hasDerivAt_clm (hB.const_smul Complex.I) fun t => by
    refine (hξ t).hasDerivAt.congr_deriv ?_
    have h1 := congrArg (Complex.I * ·) (h t)
    simp only [mul_add, mul_zero, ← mul_assoc, Complex.I_mul_I] at h1
    rw [smul_apply, smul_eq_mul]
    linear_combination -h1
  obtain ⟨K, hK⟩ := exists_norm_le_of_periodic hs.continuous hξp
  have hb : BddAbove (Set.range fun t => ‖ξ t‖) := ⟨K, Set.forall_mem_range.2 hK⟩
  set k := ⨆ t, ‖ξ t‖
  have hk (t : ℝ) : ‖ξ t‖ ≤ k := le_ciSup hb t
  have h1 (t : ℝ) : ‖ξ t‖ ≤ C * ((2 * (|C| + 1))⁻¹ * k) := by
    refine hC (fun _ => ξ) ⟨hs.comp contDiff_snd, fun _ => hξp⟩ ⟨K, fun _ => hK⟩ _ (fun s t => ?_) 0
      t
    have h2 : cylinderOperator (fun _ => A) (fun _ => ξ) s t = -(B t - A t) (ξ t) := by
      have h3 : Complex.I * deriv ξ t + B t (ξ t) = 0 := h t
      rw [cylinderOperator, deriv_const, sub_apply]
      linear_combination h3
    rw [h2, norm_neg]
    exact ((B t - A t).le_of_opNorm_le (hBA t) _).trans
      (mul_le_mul_of_nonneg_left (hk t) (by positivity))
  have h2 : k ≤ 0 := by
    have h3 : k ≤ C * ((2 * (|C| + 1))⁻¹ * k) := ciSup_le h1
    have h4 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
    have h5 : C * ((2 * (|C| + 1))⁻¹ * k) ≤ k / 2 := by
      have h6 : (|C| + 1) * ((2 * (|C| + 1))⁻¹ * k) = k / 2 := by field_simp
      rw [← h6]
      exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (lt_add_one _).le) (by positivity)
    linarith
  exact funext fun t => norm_le_zero_iff.1 ((hk t).trans h2)

end FarFloer.Taubes
