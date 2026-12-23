import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Canon.Cluster.ExchangeMatrix

/-!
# Exchange types: first properties of matrix mutation

Matrix mutation is an involution and commutes with relabelling, so that having the same
exchange type is an equivalence relation; the zero matrix is alone in its exchange type.
-/

namespace Cluster

/-- The bracket in the mutation rule of matrices is even: half of it is a sum of two products
of positive parts. -/
theorem abs_mul_add_mul_abs_ediv_two (b c : ℤ) :
    (|b| * c + b * |c|) / 2 = max b 0 * c + b * max (-c) 0 := by
  have h : |b| * c + b * |c| = 2 * (max b 0 * c + b * max (-c) 0) := by
    rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hb, abs_of_nonneg hc, max_eq_left hb, max_eq_right (by omega)]; ring
    · rw [abs_of_nonneg hb, abs_of_nonpos hc, max_eq_left hb, max_eq_left (by omega)]; ring
    · rw [abs_of_nonpos hb, abs_of_nonneg hc, max_eq_right hb, max_eq_right (by omega)]; ring
    · rw [abs_of_nonpos hb, abs_of_nonpos hc, max_eq_right hb, max_eq_left (by omega)]; ring
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The positive and the negative part of an integer differ by the integer. -/
theorem max_zero_sub_max_neg_zero (b : ℤ) : max b 0 - max (-b) 0 = b := by
  rcases le_total 0 b with h | h
  · rw [max_eq_left h, max_eq_right (by omega)]; ring
  · rw [max_eq_right h, max_eq_left (by omega)]; ring

variable {m n n' n'' : Type*} [DecidableEq m] [DecidableEq n] [DecidableEq n'] [DecidableEq n'']

/-- The entries of a mutated matrix in the row or in the column of the mutation index. -/
theorem matrixMutation_of_eq (f : n → m) (B : Matrix m n ℤ) (i : n) (j : m) (l : n)
    (h : j = f i ∨ l = i) : matrixMutation f B i j l = -B j l := by
  simp [matrixMutation, h]

/-- The entries of a mutated matrix away from the row and the column of the mutation index. -/
theorem matrixMutation_of_ne (f : n → m) (B : Matrix m n ℤ) (i : n) (j : m) (l : n)
    (hj : j ≠ f i) (hl : l ≠ i) : matrixMutation f B i j l =
      B j l + max (B j i) 0 * B (f i) l + B j i * max (-B (f i) l) 0 := by
  simp [matrixMutation, hj, hl, abs_mul_add_mul_abs_ediv_two, add_assoc]

/-- Matrix mutation at a fixed index is an involution. -/
theorem matrixMutation_matrixMutation (f : n → m) (B : Matrix m n ℤ) (i : n) :
    matrixMutation f (matrixMutation f B i) i = B := by
  ext j l
  by_cases h : j = f i ∨ l = i
  · rw [matrixMutation_of_eq f _ i j l h, matrixMutation_of_eq f B i j l h, neg_neg]
  · rw [not_or] at h
    rw [matrixMutation_of_ne f _ i j l h.1 h.2, matrixMutation_of_ne f B i j l h.1 h.2,
      matrixMutation_of_eq f B i j i (Or.inr rfl), matrixMutation_of_eq f B i (f i) l (Or.inl rfl),
      neg_neg]
    have h1 := max_zero_sub_max_neg_zero (B j i)
    have h2 := max_zero_sub_max_neg_zero (B (f i) l)
    linear_combination B (f i) l * h1 - B j i * h2

/-- Matrix mutation of a square matrix commutes with relabelling of the indices. -/
theorem matrixMutation_reindex (e : n ≃ n') (A : Matrix n n ℤ) (i : n) :
    matrixMutation id (Matrix.reindex e e A) (e i) =
      Matrix.reindex e e (matrixMutation id A i) := by
  ext j l
  simp [matrixMutation, Equiv.symm_apply_eq]

/-- The mutation of a zero matrix is zero. -/
theorem matrixMutation_zero (f : n → m) (i : n) : matrixMutation f (0 : Matrix m n ℤ) i = 0 := by
  ext j l
  simp [matrixMutation]

/-- Every square matrix has its own exchange type. -/
theorem SameExchangeType.refl (A : Matrix n n ℤ) : SameExchangeType A A :=
  ⟨Equiv.refl n, by simpa using Relation.ReflTransGen.refl⟩

omit [DecidableEq n] in
/-- A relabelled matrix has the exchange type of the original. -/
theorem sameExchangeType_reindex (e : n ≃ n') (A : Matrix n n ℤ) :
    SameExchangeType A (Matrix.reindex e e A) :=
  ⟨e, Relation.ReflTransGen.refl⟩

/-- Chains of mutations can be run backwards. -/
theorem reflTransGen_matrixMutation_symm {A A' : Matrix n n ℤ}
    (h : Relation.ReflTransGen (fun X Y : Matrix n n ℤ => ∃ i : n, Y = matrixMutation id X i)
      A A') :
    Relation.ReflTransGen (fun X Y : Matrix n n ℤ => ∃ i : n, Y = matrixMutation id X i)
      A' A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    exact Relation.ReflTransGen.head ⟨i, (matrixMutation_matrixMutation id _ i).symm⟩ ih

/-- Chains of mutations can be relabelled. -/
theorem reflTransGen_matrixMutation_reindex (e : n ≃ n') {A A' : Matrix n n ℤ}
    (h : Relation.ReflTransGen (fun X Y : Matrix n n ℤ => ∃ i : n, Y = matrixMutation id X i)
      A A') :
    Relation.ReflTransGen (fun X Y : Matrix n' n' ℤ => ∃ i : n', Y = matrixMutation id X i)
      (Matrix.reindex e e A) (Matrix.reindex e e A') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    exact Relation.ReflTransGen.tail ih ⟨e i, (matrixMutation_reindex e _ i).symm⟩

/-- Having the same exchange type is symmetric. -/
theorem SameExchangeType.symm {A : Matrix n n ℤ} {A' : Matrix n' n' ℤ}
    (h : SameExchangeType A A') : SameExchangeType A' A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  have h1 := reflTransGen_matrixMutation_reindex e.symm (reflTransGen_matrixMutation_symm he)
  have h2 : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
    ext j l
    simp
  rwa [h2] at h1

omit [DecidableEq n] in
/-- Having the same exchange type is transitive. -/
theorem SameExchangeType.trans {A : Matrix n n ℤ} {A' : Matrix n' n' ℤ} {A'' : Matrix n'' n'' ℤ}
    (h : SameExchangeType A A') (h' : SameExchangeType A' A'') : SameExchangeType A A'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', ?_⟩
  have h1 := reflTransGen_matrixMutation_reindex e' he
  have h2 : Matrix.reindex e' e' (Matrix.reindex e e A) =
      Matrix.reindex (e.trans e') (e.trans e') A := by
    ext j l
    simp
  rw [h2] at h1
  exact h1.trans he'

/-- A chain of mutations starting from the zero matrix stays there. -/
theorem eq_zero_of_reflTransGen_matrixMutation {A' : Matrix n n ℤ}
    (h : Relation.ReflTransGen (fun X Y : Matrix n n ℤ => ∃ i : n, Y = matrixMutation id X i)
      0 A') : A' = 0 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    rw [ih, matrixMutation_zero]

omit [DecidableEq n] in
/-- The zero matrix is alone in its exchange type. -/
theorem SameExchangeType.eq_zero {A : Matrix n n ℤ} {A' : Matrix n' n' ℤ}
    (h : SameExchangeType A A') (hA : A = 0) : A' = 0 := by
  obtain ⟨e, he⟩ := h
  subst hA
  have h0 : Matrix.reindex e e (0 : Matrix n n ℤ) = 0 := by
    ext j l
    simp
  rw [h0] at he
  exact eq_zero_of_reflTransGen_matrixMutation he

section Rank

open Matrix

/-- The formula `B' = E * B * F` of Berenstein and Zelevinsky for the mutation of a rectangular
matrix whose entry in the row and the column of the mutation index vanishes. Here `E` is the
identity except in the column of `f i`, which holds `-1` on the diagonal and `max (B j i) 0` in
every other row `j`, and `F` is the identity except in the row of `i`, which holds `-1` on the
diagonal and `max (-B (f i) l) 0` in every other column `l`; both are written as the identity
plus a matrix of rank one. -/
theorem matrixMutation_eq_mul_mul [Fintype m] [Fintype n] (f : n → m) (B : Matrix m n ℤ) (i : n)
    (hi : B (f i) i = 0) :
    matrixMutation f B i =
      (1 + vecMulVec (fun a => if a = f i then -2 else max (B a i) 0) (Pi.single (f i) 1)) * B *
        (1 + vecMulVec (Pi.single i 1) fun b => if b = i then -2 else max (-B (f i) b) 0) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.vecMulVec_mul,
    Matrix.mul_vecMulVec, Matrix.single_one_vecMul, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
  ext j l
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.mulVec_single_one,
    dotProduct_single_one, Matrix.row_apply, Matrix.col_apply, hi,
    MulOpposite.op_zero, zero_smul, add_zero]
  by_cases hj : j = f i
  · subst hj
    rw [matrixMutation_of_eq f B i _ l (Or.inl rfl), if_pos rfl, hi]
    ring
  · by_cases hl : l = i
    · subst hl
      rw [matrixMutation_of_eq f B l j _ (Or.inr rfl), if_pos rfl, hi]
      ring
    · rw [matrixMutation_of_ne f B i j l hj hl, if_neg hj, if_neg hl]

/-- The identity plus a matrix `u wᵀ` of rank one with `wᵀ u = -2` is an involution: such are
the two matrices in the formula `B' = E * B * F`. -/
theorem one_add_vecMulVec_mul_self {p : Type*} [DecidableEq p] [Fintype p] (u w : p → ℤ)
    (h : w ⬝ᵥ u = -2) : (1 + vecMulVec u w) * (1 + vecMulVec u w) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.vecMulVec_mul_vecMulVec, h]
  ext a b
  simp [vecMulVec_apply]
  ring

/-- Mutation does not change the rank over the rational numbers of a matrix whose entry in the
row and the column of the mutation index vanishes (Berenstein and Zelevinsky, Lemma 3.2). -/
theorem rank_map_matrixMutation [Fintype m] [Fintype n] (f : n → m) (B : Matrix m n ℤ) (i : n)
    (hi : B (f i) i = 0) :
    ((matrixMutation f B i).map (Int.cast : ℤ → ℚ)).rank = (B.map (Int.cast : ℤ → ℚ)).rank := by
  rw [matrixMutation_eq_mul_mul f B i hi]
  have hE := one_add_vecMulVec_mul_self (fun a => if a = f i then -2 else max (B a i) 0)
    (Pi.single (f i) 1) (by simp)
  have hF := one_add_vecMulVec_mul_self (Pi.single i 1)
    (fun b => if b = i then -2 else max (-B (f i) b) 0) (by simp)
  have hE' := congrArg (fun X : Matrix m m ℤ => X.map (Int.cast : ℤ → ℚ)) hE
  have hF' := congrArg (fun X : Matrix n n ℤ => X.map (Int.cast : ℤ → ℚ)) hF
  simp only [Matrix.map_mul (f := Int.castRingHom ℚ), ← Int.coe_castRingHom,
    Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)] at hE' hF' ⊢
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hF'),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hE')]

/-- The mutation of a skew-symmetric square matrix is skew-symmetric. -/
theorem matrixMutation_apply_eq_neg (A : Matrix n n ℤ) (hA : ∀ j l, A j l = -A l j) (i j l : n) :
    matrixMutation id A i j l = -matrixMutation id A i l j := by
  by_cases h : j = i ∨ l = i
  · rw [matrixMutation_of_eq id A i j l h, matrixMutation_of_eq id A i l j h.symm, hA j l]
  · rw [not_or] at h
    rw [matrixMutation_of_ne id A i j l h.1 h.2, matrixMutation_of_ne id A i l j h.2 h.1]
    simp only [id]
    rw [hA l i, hA i j, hA l j, neg_neg]
    ring

omit [DecidableEq n] in
/-- The rank over the rational numbers of a skew-symmetric integer matrix depends only on its
exchange type. -/
theorem SameExchangeType.rank_eq [Fintype n] [Fintype n'] {A : Matrix n n ℤ}
    {A' : Matrix n' n' ℤ} (h : SameExchangeType A A') (hA : ∀ j l, A j l = -A l j) :
    (A'.map (Int.cast : ℤ → ℚ)).rank = (A.map (Int.cast : ℤ → ℚ)).rank := by
  obtain ⟨e, he⟩ := h
  have key : (∀ j l, A' j l = -A' l j) ∧ (A'.map (Int.cast : ℤ → ℚ)).rank =
      ((Matrix.reindex e e A).map (Int.cast : ℤ → ℚ)).rank := by
    induction he with
    | refl => exact ⟨fun j l => by simp [hA (e.symm j) (e.symm l)], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨i, rfl⟩ := hstep
      refine ⟨matrixMutation_apply_eq_neg _ ih.1 i, ?_⟩
      rw [rank_map_matrixMutation id _ i (by have := ih.1 i i; simp only [id]; omega), ih.2]
  rw [key.2]
  exact Matrix.rank_reindex e e (A.map (Int.cast : ℤ → ℚ))

end Rank

end Cluster
