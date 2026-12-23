/-
Irreducible representations in `SL₂(ℂ)`.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Irreducible representations in `SL₂(ℂ)`

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_smul_one_of_commute`: Schur's lemma for a representation in
  `SL₂(ℂ)` without a common eigenvector.
-/

open Matrix

namespace ComparisonTheorems.GoldmanBracket

/-- **Schur's lemma.**  A matrix that commutes with a representation in `SL₂(ℂ)` without a common
eigenvector is scalar. -/
theorem exists_smul_one_of_commute {π : Type*} [Group π] {φ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hφ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (φ γ).1 *ᵥ v = t • v)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ γ, (φ γ).1 * X = X * (φ γ).1) : ∃ t : ℂ, X = t • 1 := by
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue (toLin' X)
  obtain ⟨v, hv, hv0⟩ := ht.exists_hasEigenvector
  have hXv : X *ᵥ v = t • v := by
    rw [← toLin'_apply]
    exact Module.End.mem_eigenspace_iff.1 hv
  refine ⟨t, ?_⟩
  by_contra hne
  refine hφ ⟨v, hv0, fun γ => ?_⟩
  -- the kernel of `X - t` is a line
  set w := (φ γ).1 *ᵥ v with hw
  have hXw : X *ᵥ w = t • w := by
    rw [hw, mulVec_mulVec, ← hX, ← mulVec_mulVec, hXv, mulVec_smul]
  have hdet : v 0 * w 1 - v 1 * w 0 = 0 := by
    by_contra hd
    refine hne (Matrix.ext fun i j => mul_left_cancel₀ hd ?_)
    have h1 := congrFun hXv i
    have h2 := congrFun hXw i
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 h2
    fin_cases i <;> fin_cases j <;> simp [-mul_eq_mul_left_iff, -mul_eq_zero] at h1 h2 ⊢
    · linear_combination w 1 * h1 - v 1 * h2
    · linear_combination v 0 * h2 - w 0 * h1
    · linear_combination w 1 * h1 - v 1 * h2
    · linear_combination v 0 * h2 - w 0 * h1
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0 (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨w 1 / v 1, funext fun i => ?_⟩
    have hw0 : w 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.1 hdet).resolve_left h1
    fin_cases i <;> simp [h0, hw0, h1]
  · refine ⟨w 0 / v 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hdet

end ComparisonTheorems.GoldmanBracket
