/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SklyaninBracket

/-!
# The R-matrix of the vector representation of quantum `gl n`

The R-matrix `R = q ∑ᵢ Eᵢᵢ ⊗ Eᵢᵢ + ∑_{i ≠ j} Eᵢᵢ ⊗ Eⱼⱼ + (q - q⁻¹) ∑_{i < j} Eᵢⱼ ⊗ Eⱼᵢ` over a
commutative ring is invertible and solves the quantum Yang–Baxter equation.

## Main results

* `ComplementaryLemmas.RTT.vectorR`: the R-matrix.
* `vectorR_mul_vectorR_inv`, `isUnit_vectorR`: its inverse is the R-matrix of `q⁻¹`.
* `vectorR_yangBaxter`: the quantum Yang–Baxter equation.
-/

noncomputable section

namespace ComplementaryLemmas.RTT

open Sklyanin

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The R-matrix of the vector representation of quantum `gl n`. -/
def vectorR (q : Rˣ) : Matrix (Fin n × Fin n) (Fin n × Fin n) R := .of fun x y =>
  (if x = y then if x.1 = x.2 then (q : R) else 1 else 0) +
    if x = y.swap ∧ x.1 < x.2 then (q : R) - ↑q⁻¹ else 0

/-- A sum against a row of the R-matrix has two terms. -/
theorem sum_vectorR_smul {M : Type*} [AddCommGroup M] [Module R M] (q : Rˣ) (a b : Fin n)
    (F : Fin n → Fin n → M) :
    ∑ e, ∑ f, vectorR q (a, b) (e, f) • F e f =
      (if a = b then (q : R) else 1) • F a b + (if a < b then (q : R) - ↑q⁻¹ else 0) • F b a := by
  rw [← Fintype.sum_prod_type' fun e f => vectorR q (a, b) (e, f) • F e f]
  simp only [vectorR, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · simp
  · rw [Finset.sum_eq_single (b, a)]
    · simp
    · rintro ⟨c, d⟩ _ hx
      rw [if_neg, zero_smul]
      rintro ⟨h, -⟩
      exact hx (by simpa [Prod.ext_iff, and_comm, eq_comm] using h)
    · simp

/-- The R-matrices of `q` and `q⁻¹` are inverse to each other. -/
theorem vectorR_mul_vectorR_inv (q : Rˣ) : vectorR (n := n) q * vectorR q⁻¹ = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine (sum_vectorR_smul q a b fun e f => vectorR q⁻¹ (e, f) (c, d)).trans ?_
  simp only [vectorR, Matrix.of_apply, Matrix.one_apply, Prod.swap_prod_mk, Prod.mk.injEq,
    inv_inv, smul_eq_mul]
  have hq := q.mul_inv
  split_ifs <;> grind

/-- The R-matrix is invertible. -/
theorem isUnit_vectorR (q : Rˣ) : IsUnit (vectorR (n := n) q) :=
  .of_mul_eq_one _ (vectorR_mul_vectorR_inv q)

/-- **The quantum Yang–Baxter equation** for the R-matrix. -/
theorem vectorR_yangBaxter (q : Rˣ) :
    leg₁₂ (vectorR (n := n) q) * leg₁₃ (vectorR q) * leg₂₃ (vectorR q) =
      leg₂₃ (vectorR q) * leg₁₃ (vectorR q) * leg₁₂ (vectorR q) := by
  have h (a b : Fin n) (F : Fin n → Fin n → R) : ∑ e, ∑ f, vectorR q (a, b) (e, f) * F e f =
      (if a = b then (q : R) else 1) * F a b + (if a < b then (q : R) - ↑q⁻¹ else 0) * F b a :=
    sum_vectorR_smul q a b F
  rw [← mul_one (leg₁₂ _ * _ * _), ← mul_one (leg₂₃ _ * _ * _)]
  simp only [mul_assoc]
  ext ⟨a, b, c⟩ y
  simp only [leg₁₂_mul_apply, leg₁₃_mul_apply, leg₂₃_mul_apply, h]
  have hq := q.mul_inv
  generalize (1 : Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) R) = M
  generalize (q : R) = s, (↑q⁻¹ : R) = t at hq ⊢
  rcases lt_trichotomy a b with h₁ | h₁ | h₁ <;> rcases lt_trichotomy b c with h₂ | h₂ | h₂ <;>
    grind

end ComplementaryLemmas.RTT
