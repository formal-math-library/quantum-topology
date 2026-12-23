/-
Winding numbers of eigenvectors grow with the eigenvalue.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Winding

/-!
# Winding numbers and eigenvalues

The winding numbers of the eigenvectors of the operator `-i d/dt - S` on loops are integers.  If the
argument of one starts less than a turn behind that of another for an eigenvalue which is not
smaller, it does not overtake it within the period.

## Main results

* `EmbeddedContact.Ends.winding_le_of_le`: of two eigenvectors of the operator `-i d/dt - S` on
  loops, the one for the larger eigenvalue has the larger winding number, or they agree.
-/

open Complex

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ}

/-- Eigenvectors have integral winding numbers. -/
theorem exists_int_winding (hS : IsSymmetricLoop S) {e : loops} (he0 : e ≠ 0) {μ : ℝ}
    (he : loopOperator hS e = μ • e) {φ : ℝ → ℝ}
    (hφ : ∀ t, (e : ℝ → ℂ) t = ‖(e : ℝ → ℂ) t‖ * exp (2 * Real.pi * φ t * I)) :
    ∃ k : ℤ, φ 1 - φ 0 = k := by
  obtain ⟨r, hr, h0⟩ := exists_pos_eigenvector hS he0 he hφ 0 0
  obtain ⟨s, hs, h1⟩ := exists_pos_eigenvector hS he0 he hφ 0 1
  have h : (e : ℝ → ℂ) 1 = (e : ℝ → ℂ) 0 := by simpa using periodic_loop e 0
  obtain ⟨n, hn⟩ := exists_int_of_mul_exp_eq hr hs (h0.symm.trans (h.symm.trans h1))
  refine ⟨n, ?_⟩
  have := mul_left_cancel₀ Real.two_pi_pos.ne' hn
  push_cast at this
  linarith

/-- **Winding numbers grow with the eigenvalue.** -/
theorem winding_le_of_le (hS : IsSymmetricLoop S) {e e' : loops} (he : e ≠ 0) (he' : e' ≠ 0)
    {μ μ' : ℝ} (hμ : loopOperator hS e = μ • e) (hμ' : loopOperator hS e' = μ' • e') (hle : μ ≤ μ')
    {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (hφe : ∀ t, (e : ℝ → ℂ) t = ‖(e : ℝ → ℂ) t‖ * exp (2 * Real.pi * φ t * I))
    (hφe' : ∀ t, (e' : ℝ → ℂ) t = ‖(e' : ℝ → ℂ) t‖ * exp (2 * Real.pi * φ' t * I)) :
    φ 1 - φ 0 ≤ φ' 1 - φ' 0 := by
  obtain ⟨k, hk⟩ := exists_int_winding hS he hμ hφe
  obtain ⟨k', hk'⟩ := exists_int_winding hS he' hμ' hφe'
  rw [hk, hk', Int.cast_le, ← Int.lt_add_one_iff, ← @Int.cast_lt ℝ]
  have hc := Int.le_ceil (φ 0 - φ' 0)
  have hc' := Int.ceil_lt_add_one (φ 0 - φ' 0)
  have h := argument_le hS hle (hasDerivAt_eigenvector hS hμ) (hasDerivAt_eigenvector hS hμ')
    (a := 0) (b := 1) (φ := fun t => 2 * Real.pi * (φ t + (0 : ℤ)))
    (ψ := fun t => 2 * Real.pi * (φ' t + ⌈φ 0 - φ' 0⌉)) (by fun_prop)
    (fun t _ => exists_pos_eigenvector hS he hμ hφe 0 t) (by fun_prop)
    (fun t _ => exists_pos_eigenvector hS he' hμ' hφe' _ t)
    (mul_le_mul_of_nonneg_left (by push_cast; linarith) Real.two_pi_pos.le) zero_le_one
  have h' := le_of_mul_le_mul_left h Real.two_pi_pos
  push_cast at h' ⊢
  linarith

end EmbeddedContact.Ends
