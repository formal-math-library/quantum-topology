/-
Matrices cut into blocks along consecutive sets of indices.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.ChainSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Matrices cut into blocks

Finitely many finite sets of indices, each to the left of the next, cut a matrix that lives on
their union into blocks.  A family of blocks is a matrix with entries in the ring of matrices;
summing the entries respects products and separates the strict triangular parts.

## Main definitions

* `BorderedFloer.CurveFloer.IsBlocked`: every entry lives in its rectangle.
* `BorderedFloer.CurveFloer.blockSum`: the sum of the blocks.
-/

open Matrix

namespace BorderedFloer.CurveFloer

variable {ι k : Type*} [Fintype ι] [LinearOrder ι] [CommRing k] {n : ℕ} {s : Fin n → Finset ι}

/-- Every block lives in its rectangle. -/
def IsBlocked (s : Fin n → Finset ι) (x : Matrix (Fin n) (Fin n) (Matrix ι ι k)) : Prop :=
  ∀ i j, proj (s i) * x i j = x i j ∧ x i j * proj (s j) = x i j

omit [Fintype ι] [LinearOrder ι] in
/-- The sum of all blocks. -/
def blockSum (x : Matrix (Fin n) (Fin n) (Matrix ι ι k)) : Matrix ι ι k :=
  ∑ i, ∑ j, x i j

omit [Fintype ι] [LinearOrder ι] in
/-- The sum of the blocks is additive. -/
theorem blockSum_add (x y : Matrix (Fin n) (Fin n) (Matrix ι ι k)) :
    blockSum (x + y) = blockSum x + blockSum y := by
  simp [blockSum, Finset.sum_add_distrib]

/-- Blocks add up. -/
theorem IsBlocked.add {x y : Matrix (Fin n) (Fin n) (Matrix ι ι k)} (hx : IsBlocked s x)
    (hy : IsBlocked s y) : IsBlocked s (x + y) := fun i j => by
  simp [mul_add, add_mul, (hx i j).1, (hx i j).2, (hy i j).1, (hy i j).2]

/-- Blocks multiply. -/
theorem IsBlocked.mul {x y : Matrix (Fin n) (Fin n) (Matrix ι ι k)} (hx : IsBlocked s x)
    (hy : IsBlocked s y) : IsBlocked s (x * y) := fun i j => by
  simp only [Matrix.mul_apply (i := i) (k := j), Finset.mul_sum, Finset.sum_mul]
  exact ⟨Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, (hx i l).1],
    Finset.sum_congr rfl fun l _ => by rw [mul_assoc, (hy l j).2]⟩

/-- Blocks of disjoint sets multiply like matrices. -/
theorem blockSum_mul {x y : Matrix (Fin n) (Fin n) (Matrix ι ι k)}
    (hs : ∀ i j, i ≠ j → Disjoint (s i) (s j)) (hx : IsBlocked s x) (hy : IsBlocked s y) :
    blockSum (x * y) = blockSum x * blockSum y := by
  have key : ∀ i j j' l, j ≠ j' → x i j * y j' l = 0 := by
    intro i j j' l hne
    rw [← (hx i j).2, ← (hy j' l).1, mul_assoc, ← mul_assoc (proj (s j)),
      proj_mul_proj_of_disjoint (hs j j' hne), zero_mul, mul_zero]
  calc blockSum (x * y) = ∑ i, ∑ j, ∑ l, x i j * y j l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show ∑ l, ∑ j, x i j * y j l = ∑ j, ∑ l, x i j * y j l
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ j', ∑ l, x i j * y j' l := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact (Finset.sum_eq_single j
          (fun j' _ hne => Finset.sum_eq_zero fun l _ => key i j j' l hne.symm) (by simp)).symm
    _ = blockSum x * blockSum y := by
        simp only [blockSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm

/-- A matrix cut along sets whose projections fix it is the sum of its blocks. -/
theorem exists_blocks {M : Matrix ι ι k} (hl : (∑ i, proj (s i)) * M = M)
    (hr : M * ∑ i, proj (s i) = M) :
    IsBlocked s (Matrix.of fun i j => proj (s i) * M * proj (s j)) ∧
      blockSum (Matrix.of fun i j => proj (s i) * M * proj (s j)) = M := by
  refine ⟨fun i j => ⟨?_, ?_⟩, ?_⟩
  · simp only [Matrix.of_apply, ← mul_assoc, proj_mul_self]
  · simp only [Matrix.of_apply, mul_assoc, proj_mul_self]
  · simp only [blockSum, Matrix.of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hl, hr]

/-- The blocks of the part above the diagonal. -/
def upperBlocks (x : Matrix (Fin n) (Fin n) (Matrix ι ι k)) :
    Matrix (Fin n) (Fin n) (Matrix ι ι k) :=
  Matrix.of fun i j => if i < j then x i j else if i = j then upperPart (x i j) else 0

/-- The blocks of the part below the diagonal. -/
def lowerBlocks (x : Matrix (Fin n) (Fin n) (Matrix ι ι k)) :
    Matrix (Fin n) (Fin n) (Matrix ι ι k) :=
  Matrix.of fun i j => if j < i then x i j else if i = j then lowerPart (x i j) else 0

/-- The blocks of the part above the diagonal stay in their rectangles. -/
theorem IsBlocked.upperBlocks {x : Matrix (Fin n) (Fin n) (Matrix ι ι k)} (hx : IsBlocked s x) :
    IsBlocked s (upperBlocks x) := fun i j => by
  simp only [CurveFloer.upperBlocks, Matrix.of_apply]
  split_ifs
  · exact hx i j
  · rw [← upperPart_proj_mul, ← upperPart_mul_proj, (hx i j).1, (hx i j).2]
    exact ⟨rfl, rfl⟩
  · simp

/-- The blocks of the part below the diagonal stay in their rectangles. -/
theorem IsBlocked.lowerBlocks {x : Matrix (Fin n) (Fin n) (Matrix ι ι k)} (hx : IsBlocked s x) :
    IsBlocked s (lowerBlocks x) := fun i j => by
  simp only [CurveFloer.lowerBlocks, Matrix.of_apply]
  split_ifs
  · exact hx i j
  · rw [← lowerPart_proj_mul, ← lowerPart_mul_proj, (hx i j).1, (hx i j).2]
    exact ⟨rfl, rfl⟩
  · simp

/-- The part above the diagonal of a sum of blocks in increasing order. -/
theorem upperPart_blockSum {x : Matrix (Fin n) (Fin n) (Matrix ι ι k)} (hx : IsBlocked s x)
    (hs : ∀ i j, i < j → ∀ a ∈ s i, ∀ b ∈ s j, a < b) :
    upperPart (blockSum x) = blockSum (upperBlocks x) := by
  have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → Matrix ι ι k),
      upperPart (∑ i ∈ t, f i) = ∑ i ∈ t, upperPart (f i) := fun t f => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, upperPart_add, ih]
  simp only [blockSum, hsum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hb : proj (s i) * x i j * proj (s j) = x i j := by rw [(hx i j).1, (hx i j).2]
  simp only [CurveFloer.upperBlocks, Matrix.of_apply]
  split_ifs with h h'
  · rw [← hb]; exact upperPart_proj_mul_mul (hs i j h) _
  · rfl
  · rw [← hb]
    exact upperPart_proj_mul_mul_eq_zero
      (fun a ha b hb => (hs j i (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h')) b hb a ha).le) _

/-- The part below the diagonal of a sum of blocks in increasing order. -/
theorem lowerPart_blockSum {x : Matrix (Fin n) (Fin n) (Matrix ι ι k)} (hx : IsBlocked s x)
    (hs : ∀ i j, i < j → ∀ a ∈ s i, ∀ b ∈ s j, a < b) :
    lowerPart (blockSum x) = blockSum (lowerBlocks x) := by
  have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → Matrix ι ι k),
      lowerPart (∑ i ∈ t, f i) = ∑ i ∈ t, lowerPart (f i) := fun t f => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, lowerPart_add, ih]
  simp only [blockSum, hsum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hb : proj (s i) * x i j * proj (s j) = x i j := by rw [(hx i j).1, (hx i j).2]
  simp only [CurveFloer.lowerBlocks, Matrix.of_apply]
  split_ifs with h h'
  · rw [← hb]; exact lowerPart_proj_mul_mul (fun a ha b hb => hs j i h b hb a ha) _
  · rfl
  · rw [← hb]
    exact lowerPart_proj_mul_mul_eq_zero
      (fun a ha b hb => (hs i j (lt_of_le_of_ne (not_lt.1 h) h') a ha b hb).le) _

end BorderedFloer.CurveFloer
