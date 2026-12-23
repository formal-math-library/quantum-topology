/-
The matrix of a list of letters at a family of two-by-two complex matrices.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# The matrix of a list of letters

A word in letters `a` and `a⁻¹` is evaluated at a family `X` of two-by-two complex matrices by
multiplying the matrices `X a` of its letters, the inverse letters being read as adjugates.  For
matrices of determinant one this is the value on the word of the representation of the free
group given by `X`.  The adjugate of a two-by-two matrix is linear in the matrix, so the matrix
of a list is homogeneous in the matrix of each letter; this makes the traces of words functions
on all families of matrices which are homogeneous in each matrix.

## Main definitions and results

* `CharacterVariety.listMatrix X L`: the matrix of the list `L` at the family `X`.
* `CharacterVariety.listMatrix_eq_lift`: for matrices of determinant one it is the value of the
  representation of the free group.
* `CharacterVariety.listMatrix_update_smul`: homogeneity in the matrix of a letter.
* `CharacterVariety.listMatrix_congr`: it depends only on the matrices of the letters of the
  list.
-/

open Matrix

namespace CharacterVariety

variable {α : Type*}

/-- The matrix of a list of letters at a family of two-by-two matrices: the product of the
matrices of the letters, the inverse letters being read as adjugates. -/
def listMatrix (X : α → Matrix (Fin 2) (Fin 2) ℂ) (L : List (α × Bool)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (L.map fun p => if p.2 then X p.1 else (X p.1).adjugate).prod

/-- The matrix of the empty list is the identity. -/
@[simp]
theorem listMatrix_nil (X : α → Matrix (Fin 2) (Fin 2) ℂ) : listMatrix X [] = 1 :=
  rfl

/-- The matrix of a list with a first letter. -/
theorem listMatrix_cons (X : α → Matrix (Fin 2) (Fin 2) ℂ) (p : α × Bool)
    (L : List (α × Bool)) :
    listMatrix X (p :: L) = (if p.2 then X p.1 else (X p.1).adjugate) * listMatrix X L := by
  rw [listMatrix, List.map_cons, List.prod_cons]
  rfl

/-- The matrix of a concatenation is the product of the matrices. -/
theorem listMatrix_append (X : α → Matrix (Fin 2) (Fin 2) ℂ) (L L' : List (α × Bool)) :
    listMatrix X (L ++ L') = listMatrix X L * listMatrix X L' := by
  rw [listMatrix, List.map_append, List.prod_append]
  rfl

/-- The matrix of a list depends only on the matrices of its letters. -/
theorem listMatrix_congr {X X' : α → Matrix (Fin 2) (Fin 2) ℂ} {L : List (α × Bool)}
    (h : ∀ p ∈ L, X p.1 = X' p.1) : listMatrix X L = listMatrix X' L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [listMatrix_cons, listMatrix_cons, h p List.mem_cons_self,
      ih fun q hq => h q (List.mem_cons_of_mem p hq)]

/-- The determinant of the matrix of a list of letters whose matrices have determinant one. -/
theorem det_listMatrix {X : α → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ a, (X a).det = 1)
    (L : List (α × Bool)) : (listMatrix X L).det = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [listMatrix_cons, det_mul, ih, mul_one]
    split_ifs
    · exact hX p.1
    · rw [det_adjugate, hX p.1]
      simp

/-- For matrices of determinant one the matrix of a list of letters is the value on the list of
the representation of the free group which sends every generator to its matrix. -/
theorem listMatrix_eq_lift [DecidableEq α] (X : α → SpecialLinearGroup (Fin 2) ℂ)
    (L : List (α × Bool)) :
    listMatrix (fun a => (X a).1) L = (FreeGroup.lift X (FreeGroup.mk L)).1 := by
  induction L with
  | nil =>
    rw [listMatrix_nil]
    exact (congrArg Subtype.val (map_one (FreeGroup.lift X))).symm
  | cons p L ih =>
    have hp : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := rfl
    rw [listMatrix_cons, ih, hp, map_mul, SpecialLinearGroup.coe_mul]
    congr 1
    obtain ⟨a, b⟩ := p
    cases b with
    | true =>
      have h1 : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
      rw [h1, FreeGroup.lift_apply_of]
      rfl
    | false =>
      have h1 : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
      rw [h1, map_inv, FreeGroup.lift_apply_of, SpecialLinearGroup.coe_inv]
      rfl

/-- The number of letters `a` and `a⁻¹` of a list. -/
def letterCount [DecidableEq α] (a : α) (L : List (α × Bool)) : ℕ :=
  (L.filter fun p => p.1 = a).length

/-- **Homogeneity.**  Multiplying the matrix of the letter `a` by a scalar `t` multiplies the
matrix of a list by `t` to the number of letters `a` and `a⁻¹` of the list. -/
theorem listMatrix_update_smul [DecidableEq α] (X : α → Matrix (Fin 2) (Fin 2) ℂ) (a : α)
    (t : ℂ) (L : List (α × Bool)) :
    listMatrix (Function.update X a (t • X a)) L = t ^ letterCount a L • listMatrix X L := by
  induction L with
  | nil => simp [letterCount]
  | cons p L ih =>
    rw [listMatrix_cons, listMatrix_cons, ih]
    by_cases hp : p.1 = a
    · have hc : letterCount a (p :: L) = letterCount a L + 1 := by
        simp [letterCount, hp]
      rw [hc, hp, Function.update_self, pow_succ]
      split_ifs
      · rw [smul_mul_smul_comm, mul_comm]
      · rw [adjugate_smul, Fintype.card_fin, show 2 - 1 = 1 from rfl, pow_one,
          smul_mul_smul_comm, mul_comm]
    · have hc : letterCount a (p :: L) = letterCount a L := by
        simp [letterCount, hp]
      rw [hc, Function.update_of_ne hp, mul_smul_comm]

end CharacterVariety
