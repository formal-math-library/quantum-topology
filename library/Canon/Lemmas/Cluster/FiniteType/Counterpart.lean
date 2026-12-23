/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.Cluster.FiniteType.Basic
import Canon.Lemmas.Cluster.FiniteType.CartanBridge
import Canon.Lemmas.Cluster.FiniteType.RootLattice

/-!
# Cartan counterparts of finite type

The Cartan counterpart of a matrix with a symmetrizer of signs is a symmetrizable generalised
Cartan matrix.  When it has finite type it gives a positive symmetrizable Cartan matrix and an
ordering of the indices along the arrows; when the matrix is acyclic and dominant it has finite
type.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

omit [Fintype ι] in
/-- The diagonal entries of a Cartan counterpart. -/
theorem cartanCounterpart_self (B : Matrix ι ι ℤ) (i : ι) : B.cartanCounterpart i i = 2 := by
  simp [Matrix.cartanCounterpart]

omit [Fintype ι] in
/-- The other entries of a Cartan counterpart. -/
theorem cartanCounterpart_of_ne (B : Matrix ι ι ℤ) {i j : ι} (h : i ≠ j) :
    B.cartanCounterpart i j = -|B i j| := by
  simp [Matrix.cartanCounterpart, h]

omit [Fintype ι] in
/-- The symmetrizer of signs of a matrix symmetrizes its Cartan counterpart. -/
theorem Symmetrizes.cartanCounterpart_symm (hB : Symmetrizes d B) (i j : ι) :
    d i * B.cartanCounterpart i j = d j * B.cartanCounterpart j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [cartanCounterpart_of_ne B hij, cartanCounterpart_of_ne B hij.symm]
    have h := congrArg abs (hB.2 i j)
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hB.1 i), abs_of_pos (hB.1 j)] at h
    linarith

omit [Fintype ι] in
/-- The entries of a Cartan counterpart off the diagonal are not positive. -/
theorem cartanCounterpart_nonpos (B : Matrix ι ι ℤ) {i j : ι} (hij : i ≠ j) :
    B.cartanCounterpart i j ≤ 0 := by
  rw [cartanCounterpart_of_ne B hij]
  exact neg_nonpos.2 (abs_nonneg _)

omit [Fintype ι] in
/-- The zero pattern of the Cartan counterpart is symmetric. -/
theorem Symmetrizes.cartanCounterpart_zero (hB : Symmetrizes d B) (i j : ι)
    (h : B.cartanCounterpart i j = 0) : B.cartanCounterpart j i = 0 := by
  have h2 := hB.cartanCounterpart_symm i j
  rw [h, mul_zero, eq_comm, mul_eq_zero] at h2
  exact h2.resolve_left (hB.1 j).ne'

omit [Fintype ι] in
/-- The principal minors of a Cartan matrix of finite type are positive. -/
theorem minors_pos [Finite ι] {A : Matrix ι ι ℤ} (h : A.IsFiniteTypeCartan) (s : Finset ι) :
    0 < (A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det :=
  h.2 s

/-- A Cartan counterpart of finite type satisfies the criterion `CartanMatrix.IsFiniteType`. -/
theorem Symmetrizes.cartanMatrix_isFiniteType (hB : Symmetrizes d B)
    (h : B.cartanCounterpart.IsFiniteTypeCartan) :
    CartanMatrix.IsFiniteType B.cartanCounterpart :=
  cartanMatrixIsFiniteType_of_minors_pos (cartanCounterpart_self B)
    (fun _ _ hij => cartanCounterpart_nonpos B hij) hB.cartanCounterpart_zero (minors_pos h)

/-- The positive symmetrizable Cartan matrix given by a Cartan counterpart of finite type. -/
noncomputable def Symmetrizes.posCartan (hB : Symmetrizes d B)
    (h : B.cartanCounterpart.IsFiniteTypeCartan) : PosCartan ι where
  A := B.cartanCounterpart
  d := d
  diag := cartanCounterpart_self B
  offDiag _ _ hij := cartanCounterpart_nonpos B hij
  d_pos := hB.1
  symm := hB.cartanCounterpart_symm
  posDef x hx := by
    have hpos := sum_mul_pos_of_posDef
      (posDef_diagonal_mul_of_minors_pos hB.1 hB.cartanCounterpart_symm (minors_pos h)) hx
    refine hpos.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.diagonal_mul]; ring

/-- A matrix whose Cartan counterpart has finite type has an ordering of its indices along which
all its arrows increase. -/
theorem Symmetrizes.exists_rank (hB : Symmetrizes d B)
    (h : B.cartanCounterpart.IsFiniteTypeCartan) :
    ∃ r : ι → ℕ, Function.Injective r ∧ ∀ i j, 0 < B i j → r i < r j := by
  obtain ⟨r, hr, hle⟩ := exists_rank_of_isFiniteType (hB.cartanMatrix_isFiniteType h)
    (fun i j hij => cartanCounterpart_of_ne B hij) (fun i j => (hB.nonneg_iff i j).1)
    (fun i j hij => (hB.nonneg_iff j i).2 hij)
  refine ⟨r, hr, fun i j hij => ?_⟩
  rcases lt_trichotomy (r i) (r j) with hlt | heq | hgt
  · exact hlt
  · rw [hr heq, hB.diag] at hij
    exact absurd hij (lt_irrefl _)
  · exact absurd (hle j i hgt).2 (not_le.2 hij)

/-- A matrix that is dominant on all its indices has a Cartan counterpart of finite type. -/
theorem Symmetrizes.isFiniteTypeCartan_of_dominant (hB : Symmetrizes d B)
    (h : DominantOn B Finset.univ) : B.cartanCounterpart.IsFiniteTypeCartan := by
  obtain ⟨z, hz, hlt⟩ := h
  refine ⟨⟨cartanCounterpart_self B, fun _ _ hij => cartanCounterpart_nonpos B hij,
    fun i j => ⟨hB.cartanCounterpart_zero i j, hB.cartanCounterpart_zero j i⟩⟩,
    fun s => minors_pos_of_posDef hB.1
      (posDef_diagonal_mul_of_dominant (fun _ _ hij => cartanCounterpart_nonpos B hij) hB.1
        hB.cartanCounterpart_symm hz fun i => ?_) s⟩
  have key : ∀ j, (B.cartanCounterpart i j : ℝ) * z j =
      (if i = j then 2 * z j else 0) - |(B i j : ℝ)| * z j := by
    intro j
    rcases eq_or_ne i j with rfl | hij
    · simp [cartanCounterpart_self, hB.diag]
    · simp [cartanCounterpart_of_ne B hij, hij, Int.cast_abs]
  have hlt' := hlt i (Finset.mem_univ i)
  simp_rw [key, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linarith

/-- Every Cartan matrix of finite type is the Cartan counterpart of a matrix with a symmetrizer of
signs. -/
theorem exists_symmetrizes_of_isFiniteTypeCartan {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ}
    (hC : C.IsFiniteTypeCartan) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, (∃ d, Symmetrizes d B) ∧ B.cartanCounterpart = C := by
  have hdiag : ∀ i, C i i = 2 := hC.1.diag
  have hoff : ∀ i j, i ≠ j → C i j ≤ 0 := hC.1.nonpos
  have hzero : ∀ i j, C i j = 0 → C j i = 0 := fun i j => (hC.1.eq_zero_iff i j).1
  obtain ⟨d, hd, hsym⟩ := exists_symmetrizer_of_isFiniteType
    (cartanMatrixIsFiniteType_of_minors_pos hdiag hoff hzero (minors_pos hC))
  refine ⟨Matrix.of fun i j => if i < j then -C i j else if j < i then C i j else 0,
    ⟨d, hd, fun i j => ?_⟩, ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, hsym i j]
    · simp
    · simp [h, h.not_gt, hsym i j]
  · ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [cartanCounterpart_of_ne _ h.ne]
      simp [h, abs_of_nonpos (hoff i j h.ne)]
    · rw [cartanCounterpart_self, hdiag]
    · rw [cartanCounterpart_of_ne _ h.ne']
      simp [h, h.not_gt, abs_of_nonpos (hoff i j h.ne')]

end Cluster.FiniteType
