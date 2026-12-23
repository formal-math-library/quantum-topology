/-
Invertible matrices over the field with two elements as products of elementary matrices.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Elementary matrices over the field with two elements

## Main results

* `BorderedFloer.TrainTrack.exists_prod_transvection`: every invertible matrix is a product of
  elementary matrices with one entry off the diagonal.
-/

open Matrix

namespace BorderedFloer.TrainTrack

/-- **Every invertible matrix over the field with two elements is a product of elementary matrices**
that differ from the identity in one entry off the diagonal. -/
theorem exists_prod_transvection {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ l : List (Fin n × Fin n), (∀ a ∈ l, a.1 ≠ a.2) ∧
      (l.map fun a => transvection a.1 a.2 (1 : ZMod 2)).prod = A := by
  have hbit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hT : ∀ L : List (TransvectionStruct (Fin n) (ZMod 2)), ∃ l : List (Fin n × Fin n),
      (∀ a ∈ l, a.1 ≠ a.2) ∧ (l.map fun a => transvection a.1 a.2 (1 : ZMod 2)).prod =
        (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons t L ih =>
      obtain ⟨l, hl, hp⟩ := ih
      rcases hbit t.c with h | h
      · exact ⟨l, hl, by rw [hp]; simp [TransvectionStruct.toMatrix, h]⟩
      · refine ⟨(t.i, t.j) :: l, ?_, ?_⟩
        · simpa using ⟨t.hij, fun a b h => hl (a, b) h⟩
        · rw [List.map_cons, List.prod_cons, hp, List.map_cons, List.prod_cons,
            TransvectionStruct.toMatrix, h]
  obtain ⟨L, L', D, h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A.1
  obtain ⟨l, hl, hp⟩ := hT L
  obtain ⟨l', hl', hp'⟩ := hT L'
  have hD : D = 1 := by
    have hdet : IsUnit (A.1.det) := (isUnit_iff_isUnit_det _).1 A.isUnit
    rw [h] at hdet
    exact funext (by simpa using hdet)
  refine ⟨l ++ l', fun a ha => (List.mem_append.1 ha).elim (hl a) (hl' a), ?_⟩
  rw [List.map_append, List.prod_append, hp, hp', h, hD]
  simp

end BorderedFloer.TrainTrack
