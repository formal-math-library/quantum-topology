/-
Exterior multiplications and contractions by matrices.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic

/-!
# Exterior multiplications and contractions

The exterior multiplications with the coordinate one-forms of `ℝⁿ` and the contractions with the
coordinate vector fields, on a space of forms with constant coefficients, as matrices in a basis of
homogeneous forms.

## Main definitions

* `BVTheory.FormOperators`: such matrices.
* `BVTheory.FormOperators.succ`: the forms in one more variable.

## Main results

* `BVTheory.exists_formOperators`: the exterior algebra of `ℝⁿ`.
-/

open Matrix

noncomputable section

namespace BVTheory

/-- Exterior multiplications with the coordinate one-forms of `ℝⁿ` and contractions with the
coordinate vector fields, on a space of forms with a basis of homogeneous elements. -/
structure FormOperators (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The degree of a basis element as a form. -/
  weight : ι → ℕ
  /-- The exterior multiplications. -/
  wedge : Fin n → Matrix ι ι ℝ
  /-- The contractions. -/
  contract : Fin n → Matrix ι ι ℝ
  weight_le : ∀ a, weight a ≤ n
  weight_wedge : ∀ i a b, wedge i a b ≠ 0 → weight a = weight b + 1
  weight_contract : ∀ i a b, contract i a b ≠ 0 → weight b = weight a + 1
  wedge_anticomm : ∀ i j, wedge i * wedge j + wedge j * wedge i = 0
  contract_anticomm : ∀ i j, contract i * contract j + contract j * contract i = 0
  wedge_contract : ∀ i j, wedge i * contract j + contract j * wedge i = if i = j then 1 else 0
  sum_wedge_contract : ∑ i, wedge i * contract i = diagonal fun a => (weight a : ℝ)

namespace FormOperators

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (X : FormOperators n ι)

/-- The forms in one more variable: `a` and `dx₀ ∧ a` for the basis elements `a`. -/
def succ : FormOperators (n + 1) (ι ⊕ ι) where
  weight := Sum.elim X.weight fun a => X.weight a + 1
  wedge := Fin.cons (fromBlocks 0 0 1 0) fun i => fromBlocks (X.wedge i) 0 0 (-X.wedge i)
  contract := Fin.cons (fromBlocks 0 1 0 0) fun i => fromBlocks (X.contract i) 0 0 (-X.contract i)
  weight_le := by
    rintro (a | a)
    · exact (X.weight_le a).trans (Nat.le_succ n)
    · exact Nat.succ_le_succ (X.weight_le a)
  weight_wedge := Fin.cases (by
    rintro (a | a) (b | b) h <;> simp_all [Matrix.one_apply]) fun i => by
    rintro (a | a) (b | b) h <;> simp_all [X.weight_wedge i a b]
  weight_contract := Fin.cases (by
    rintro (a | a) (b | b) h <;> simp_all [Matrix.one_apply]) fun i => by
    rintro (a | a) (b | b) h <;> simp_all [X.weight_contract i a b]
  wedge_anticomm := Fin.cases (Fin.cases (by simp [fromBlocks_multiply]) fun j => by
      simp [fromBlocks_multiply, fromBlocks_add]) fun i => Fin.cases (by
      simp [fromBlocks_multiply, fromBlocks_add]) fun j => by
      simp [fromBlocks_multiply, fromBlocks_add, X.wedge_anticomm i j]
  contract_anticomm := Fin.cases (Fin.cases (by simp [fromBlocks_multiply]) fun j => by
      simp [fromBlocks_multiply, fromBlocks_add]) fun i => Fin.cases (by
      simp [fromBlocks_multiply, fromBlocks_add]) fun j => by
      simp [fromBlocks_multiply, fromBlocks_add, X.contract_anticomm i j]
  wedge_contract := Fin.cases (Fin.cases (by simp [fromBlocks_multiply, fromBlocks_add]) fun j => by
      simp [fromBlocks_multiply, fromBlocks_add, (Fin.succ_ne_zero j).symm]) fun i => Fin.cases (by
      simp [fromBlocks_multiply, fromBlocks_add, Fin.succ_ne_zero i]) fun j => by
      rcases eq_or_ne i j with rfl | h
      · simp [fromBlocks_multiply, fromBlocks_add, X.wedge_contract]
      · simp [fromBlocks_multiply, fromBlocks_add, X.wedge_contract, h]
  sum_wedge_contract := by
    have h (a b : ι) := congrFun (congrFun X.sum_wedge_contract a) b
    simp only [Matrix.sum_apply] at h
    rw [Fin.sum_univ_succ]
    ext (a | a) (b | b) <;>
      simp [fromBlocks_multiply, Matrix.sum_apply, h, diagonal_apply, Matrix.one_apply, add_comm]
    split_ifs <;> simp

/-- The constants on a point. -/
def point : FormOperators 0 Unit where
  weight _ := 0
  wedge := Fin.elim0
  contract := Fin.elim0
  weight_le _ := le_rfl
  weight_wedge i := i.elim0
  weight_contract i := i.elim0
  wedge_anticomm i := i.elim0
  contract_anticomm i := i.elim0
  wedge_contract i := i.elim0
  sum_wedge_contract := by simp

end FormOperators

/-- **The exterior algebra of `ℝⁿ`** with its exterior multiplications and contractions. -/
theorem exists_formOperators (n : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    Nonempty ι ∧ Nonempty (FormOperators n ι) := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, inferInstance, inferInstance, ⟨.point⟩⟩
  | succ n ih =>
    obtain ⟨ι, _, _, _, ⟨X⟩⟩ := ih
    exact ⟨ι ⊕ ι, inferInstance, inferInstance, inferInstance, ⟨X.succ⟩⟩

end BVTheory
