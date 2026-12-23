/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.UnitaryChart

/-!
# The chart of a handle reaches every handle that does not commute

Let `R₁ [A, B] R₂ = 1` be a relation between matrices of `SL₂(ℂ)` whose handle `(A, B)` does not
commute.  Then the solution is a value of the chart of the handle
(`CharacterVariety.handleChart`) at parameters of `SL₂(ℂ)`, up to non-zero multiples of `A` and
of `B`: with `D = [A, B]` the parameters are `P₁ = B`, a matrix `P₂` with
`tr (P₂ (D - 1)) ≠ 0`, and `P₃ = A M` for a traceless matrix `M` with `tr (B M) ≠ 0`.

## Main statements

* `CharacterVariety.exists_specialLinearGroup_trace_mul_ne_zero`: a non-zero matrix has a
  non-zero trace against a matrix of `SL₂(ℂ)`.
* `CharacterVariety.exists_specialLinearGroup_trace_mul_ne_zero_of_mul_ne`: a matrix which is
  not central has a non-zero trace against a traceless matrix of `SL₂(ℂ)`.
* `CharacterVariety.exists_handleChart_eq`: the chart reaches the handles that do not commute.
-/

open Matrix

namespace CharacterVariety

/-! ### Two-by-two matrices -/

/-- A non-zero two-by-two matrix has a non-zero trace against some matrix of `SL₂(ℂ)`. -/
theorem exists_specialLinearGroup_trace_mul_ne_zero {N : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : N ≠ 0) : ∃ F : SpecialLinearGroup (Fin 2) ℂ, (F.1 * N).trace ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon 1
  have h2 := hcon ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
  have h3 := hcon ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩
  have h4 := hcon ⟨!![2, 0; 0, 2⁻¹], by simp [det_fin_two]⟩
  simp only [SpecialLinearGroup.coe_one, one_mul, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h1 h2 h3 h4
  refine hN ?_
  ext i j
  fin_cases i <;> fin_cases j
  · change N 0 0 = 0
    linear_combination (2 / 3 : ℂ) * h4 - (1 / 3 : ℂ) * h1
  · change N 0 1 = 0
    linear_combination h3 - h1
  · change N 1 0 = 0
    linear_combination h2 - h1
  · change N 1 1 = 0
    linear_combination (4 / 3 : ℂ) * h1 - (2 / 3 : ℂ) * h4

/-- A two-by-two matrix which does not commute with some matrix has a non-zero trace against
some traceless matrix of `SL₂(ℂ)`. -/
theorem exists_specialLinearGroup_trace_mul_ne_zero_of_mul_ne
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hne : A * B ≠ B * A) :
    ∃ M : SpecialLinearGroup (Fin 2) ℂ, M.1.trace = 0 ∧ (B * M.1).trace ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩ (by simp [trace_fin_two])
  have h2 := hcon ⟨!![0, 2; -2⁻¹, 0], by simp [det_fin_two]⟩ (by simp [trace_fin_two])
  have h3 := hcon ⟨!![1, 1; -2, -1], by norm_num [det_fin_two]⟩ (by simp [trace_fin_two])
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one] at h1 h2 h3
  have h01 : B 0 1 = 0 := by linear_combination (2 / 3 : ℂ) * h2 - (4 / 3 : ℂ) * h1
  have h10 : B 1 0 = 0 := by linear_combination (2 / 3 : ℂ) * h2 - (1 / 3 : ℂ) * h1
  have h00 : B 0 0 = B 1 1 := by linear_combination h3 + 2 * h01 - h10
  have hB : B = B 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
  refine hne ?_
  rw [hB, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- For a traceless two-by-two matrix `M`, `B M - M adj B` is the scalar matrix `tr (B M)`. -/
theorem mul_sub_mul_adjugate_of_trace_eq_zero (B : Matrix (Fin 2) (Fin 2) ℂ)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    B * M - M * B.adjugate = (B * M).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [trace_fin_two] at hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_two, mul_apply, Fin.sum_univ_two, trace_fin_two]
  · linear_combination (-B 1 1) * hM
  · linear_combination (B 0 1) * hM
  · linear_combination (B 1 0) * hM
  · linear_combination (-B 0 0) * hM

/-! ### The chart reaches the handles that do not commute -/

variable {α : Type*} [DecidableEq α]

/-- **The chart of a handle reaches every handle that does not commute.**  A solution in
`SL₂(ℂ)` of the relation `R₁ [A, B] R₂ = 1` whose handle `(A, B)` does not commute is, up to
non-zero multiples of `A` and of `B`, the value of the chart of the handle at the solution and
three matrices of `SL₂(ℂ)`. -/
theorem exists_handleChart_eq {a₀ b₀ : α} {R₁ R₂ : List (α × Bool)}
    (X : α → SpecialLinearGroup (Fin 2) ℂ)
    (hX : listMatrix (fun a => (X a).1) R₁ *
        ((X a₀).1 * (X b₀).1 * (X a₀).1.adjugate * (X b₀).1.adjugate) *
        listMatrix (fun a => (X a).1) R₂ = 1)
    (hne : (X a₀).1 * (X b₀).1 ≠ (X b₀).1 * (X a₀).1) :
    ∃ (P : Fin 3 → SpecialLinearGroup (Fin 2) ℂ) (s t : ℂ), s ≠ 0 ∧ t ≠ 0 ∧
      handleChart a₀ b₀ R₁ R₂ (fun a => (X a).1) (fun j => (P j).1) =
        Function.update (Function.update (fun a => (X a).1) a₀ (s • (X a₀).1)) b₀
          (t • (X b₀).1) := by
  set Y : α → Matrix (Fin 2) (Fin 2) ℂ := fun a => (X a).1
  set A : Matrix (Fin 2) (Fin 2) ℂ := (X a₀).1
  set B : Matrix (Fin 2) (Fin 2) ℂ := (X b₀).1
  set D := (listMatrix Y R₂ * listMatrix Y R₁).adjugate
  have hdetY : ∀ a, (Y a).det = 1 := fun a => (X a).2
  have hdetA : A.det = 1 := (X a₀).2
  have hdetB : B.det = 1 := (X b₀).2
  -- the commutator of the handle is `D`
  have hcomm : A * B * A.adjugate * B.adjugate = D :=
    eq_adjugate_mul_of_mul_mul_eq_one (det_listMatrix hdetY R₁) (det_listMatrix hdetY R₂) hX
  have hDB : D * B = A * B * A.adjugate := by
    rw [← hcomm, mul_assoc (A * B * A.adjugate), adjugate_mul, hdetB, one_smul, mul_one]
  have hDBA : D * B * A = A * B := by
    rw [hDB, mul_assoc (A * B), adjugate_mul, hdetA, one_smul, mul_one]
  have hD1 : D - 1 ≠ 0 := fun h => hne <| by
    rw [← hDBA, sub_eq_zero.1 h, one_mul]
  have htr : (B * (D - 1)).trace = 0 := by
    rw [mul_sub, mul_one, trace_sub, trace_mul_comm, hDB, trace_mul_comm, ← mul_assoc,
      adjugate_mul, hdetA, one_smul, one_mul, sub_self]
  obtain ⟨F, hF⟩ := exists_specialLinearGroup_trace_mul_ne_zero hD1
  obtain ⟨M, hM0, hM⟩ := exists_specialLinearGroup_trace_mul_ne_zero_of_mul_ne hne
  have hsnd : handleSnd D B F.1 = (F.1 * (D - 1)).trace • B := by
    rw [handleSnd, htr, zero_smul, sub_zero]
  have hfst : handleFst D ((F.1 * (D - 1)).trace • B) (A * M.1) =
      ((F.1 * (D - 1)).trace * (B * M.1).trace) • A := by
    rw [handleFst, adjugate_smul_fin_two, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, ← mul_assoc, hDBA, mul_assoc A B, mul_assoc A M.1, ← mul_sub,
      mul_sub_mul_adjugate_of_trace_eq_zero B hM0, mul_smul_comm, mul_one, smul_smul]
  refine ⟨![X b₀, F, X a₀ * M], (F.1 * (D - 1)).trace * (B * M.1).trace,
    (F.1 * (D - 1)).trace, mul_ne_zero hF hM, hF, ?_⟩
  have hchart : handleChart a₀ b₀ R₁ R₂ Y
      (fun j => ((![X b₀, F, X a₀ * M] : Fin 3 → SpecialLinearGroup (Fin 2) ℂ) j).1) =
      Function.update (Function.update Y a₀ (handleFst D (handleSnd D B F.1) (A * M.1))) b₀
        (handleSnd D B F.1) := rfl
  rw [hchart, hsnd, hfst]

end CharacterVariety
