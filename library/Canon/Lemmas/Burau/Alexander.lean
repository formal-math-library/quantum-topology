import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Burau.Adjugate
import Canon.Lemmas.Burau.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# The Alexander determinant of a braid

For a braid `β` on `n` strands with Burau matrix `B` with parameters `x`, `y` (see
`Canon.Lemmas.Burau.Basic`), the matrix `1 - B` kills the vector `(1, y, y², …)` from the left
and the vector `(1, x, x², …)` from the right, so that its adjugate is a multiple `c • r lᵀ` of
a matrix of rank one. The scalar `c`, which is the determinant of `1 - B` with its first row and
column removed, is `Burau.alex x y β`. For `x = t`, `y = 1` and a braid whose closure is a knot,
`t^((n - 1 - w)/2) * c` is the Alexander polynomial of the closure, `w` being the exponent sum
of the braid.

## Main definitions

* `Burau.fixedVec`: the vector `(1, z, z², …)`.
* `Burau.alex`: the determinant of `1 - B` without its first row and column.

## Main statements

* `Burau.rep_mulVec_fixedVec`, `Burau.fixedVec_vecMul_rep`: the Burau matrices fix these vectors.
* `Burau.adjugate_one_sub_rep`: the adjugate of `1 - B` is `alex x y β • r lᵀ`.
* `Burau.alex_eq_adjugate`: `alex x y β` is the first entry of the adjugate of `1 - B`.
* `Burau.alex_conj`: `alex x y` is invariant under conjugation.
* `Burau.rep_one_one_apply`: for `x = y = 1` the Burau matrix of a braid is the permutation
  matrix of the braid.
* `Burau.alex_one_one_of_isCycleOn`: for `x = y = 1` the Alexander determinant of a braid whose
  permutation is one cycle through all strands is `1`.
* `Burau.alex_one_one_of_not_isCycleOn`: for `x = y = 1` the Alexander determinant of any other
  braid is `0`.
* `Burau.rep_map`, `Burau.alex_map`: the Burau matrices and the Alexander determinant are
  natural in the ring.
-/

namespace Burau

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The vector `(1, z, z², …)` of length `n`. -/
def fixedVec (z : R) (n : ℕ) : Fin n → R :=
  fun k => z ^ k.val

/-- The first coordinate of `fixedVec` is `1`. -/
theorem fixedVec_zero (z : R) (n : ℕ) : fixedVec z (n + 1) 0 = 1 := by
  simp [fixedVec]

/-- A Burau block with parameters `x`, `y` fixes the vector `(1, y, y², …)`. -/
theorem blockFun_block_fixedVec (x y : R) (i : Fin (n - 1)) :
    blockFun (block x y) i (fixedVec y n) = fixedVec y n := by
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp only [blockFun_lo, block_apply_zero_zero, block_apply_zero_one, fixedVec, lo_val,
      hi_val]
    ring
  · by_cases h2 : k = hi i
    · subst h2
      simp only [blockFun_hi, block_apply_one_zero, block_apply_one_one, fixedVec, lo_val,
        hi_val]
      ring
    · rw [blockFun_of_ne _ _ _ h1 h2]

/-- The Burau matrix of a generator fixes the vector `(1, y, y², …)`. -/
theorem gen_mulVec_fixedVec (x y : Rˣ) (i : Fin (n - 1)) :
    (gen x y i : Matrix (Fin n) (Fin n) R).mulVec (fixedVec (y : R) n) = fixedVec (y : R) n := by
  rw [gen_val, blockMat_mulVec, blockFun_block_fixedVec]

/-- Transposing the Burau matrix of a generator exchanges the two parameters. -/
theorem gen_transpose (x y : Rˣ) (i : Fin (n - 1)) :
    (gen x y i : Matrix (Fin n) (Fin n) R).transpose = gen y x i := by
  rw [gen_val, blockMat_transpose, block_transpose, gen_val]

/-- The Burau matrix of a generator fixes the row vector `(1, x, x², …)`. -/
theorem fixedVec_vecMul_gen (x y : Rˣ) (i : Fin (n - 1)) :
    Matrix.vecMul (fixedVec (x : R) n) (gen x y i : Matrix (Fin n) (Fin n) R) =
      fixedVec (x : R) n := by
  rw [← Matrix.mulVec_transpose, gen_transpose, gen_mulVec_fixedVec]

/-- The inverse of an invertible matrix that fixes a vector fixes the vector. -/
theorem inv_mulVec_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Matrix ι ι R)ˣ) (r : ι → R) (h : (A : Matrix ι ι R).mulVec r = r) :
    ((A⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R).mulVec r = r := by
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- The inverse of an invertible matrix that fixes a row vector fixes the row vector. -/
theorem vecMul_inv_of_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Matrix ι ι R)ˣ) (r : ι → R) (h : Matrix.vecMul r (A : Matrix ι ι R) = r) :
    Matrix.vecMul r ((A⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) = r := by
  conv_lhs => rw [← h]
  rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]

/-- The Burau matrix of a braid fixes the vector `(1, y, y², …)`. -/
theorem rep_mulVec_fixedVec (x y : Rˣ) (β : Braid.BraidGroup n) :
    (rep x y n β : Matrix (Fin n) (Fin n) R).mulVec (fixedVec (y : R) n) =
      fixedVec (y : R) n := by
  induction β using braid_induction with
  | one => rw [map_one, Units.val_one, Matrix.one_mulVec]
  | σ i => rw [rep_σ, gen_mulVec_fixedVec]
  | inv β h => rw [map_inv]; exact inv_mulVec_of_mulVec_eq _ _ h
  | mul β γ hβ hγ => rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hγ, hβ]

/-- The Burau matrix of a braid fixes the row vector `(1, x, x², …)`. -/
theorem fixedVec_vecMul_rep (x y : Rˣ) (β : Braid.BraidGroup n) :
    Matrix.vecMul (fixedVec (x : R) n) (rep x y n β : Matrix (Fin n) (Fin n) R) =
      fixedVec (x : R) n := by
  induction β using braid_induction with
  | one => rw [map_one, Units.val_one, Matrix.vecMul_one]
  | σ i => rw [rep_σ, fixedVec_vecMul_gen]
  | inv β h => rw [map_inv]; exact vecMul_inv_of_vecMul_eq _ _ h
  | mul β γ hβ hγ => rw [map_mul, Units.val_mul, ← Matrix.vecMul_vecMul, hβ, hγ]

/-- The Alexander determinant of a braid `β` on `n` strands: the determinant of `1 - B`
without its first row and column, where `B` is the Burau matrix of `β` with parameters `x`,
`y`. For `n = 0` it is `1`. -/
def alex (x y : Rˣ) (β : Braid.BraidGroup n) : R :=
  ((1 - (rep x y n β : Matrix (Fin n) (Fin n) R)).submatrix hi hi).det

/-- The Alexander determinant of a braid on `n + 1` strands is the first entry of the adjugate
of `1 - B`. -/
theorem alex_eq_adjugate (x y : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    alex x y β = (1 - (rep x y (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).adjugate
      0 0 := by
  rw [alex, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rfl

/-- The adjugate of `1 - B`, for the Burau matrix `B` of a braid, is the Alexander determinant
times the matrix `r lᵀ` of rank one, where `r = (1, y, y², …)` and `l = (1, x, x², …)`. -/
theorem adjugate_one_sub_rep (x y : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    (1 - (rep x y (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).adjugate =
      alex x y β • Matrix.vecMulVec (fixedVec (y : R) (n + 1)) (fixedVec (x : R) (n + 1)) := by
  rw [alex_eq_adjugate]
  apply adjugate_eq_smul_vecMulVec _ _ _ (fixedVec_zero (y : R) n) (fixedVec_zero (x : R) n)
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, rep_mulVec_fixedVec, sub_self]
  · rw [Matrix.vecMul_sub, Matrix.vecMul_one, fixedVec_vecMul_rep, sub_self]

/-- The Alexander determinant is invariant under conjugation of braids. -/
theorem alex_conj (x y : Rˣ) (α β : Braid.BraidGroup n) :
    alex x y (α * β * α⁻¹) = alex x y β := by
  rcases n with _ | n
  · have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
    rw [alex, alex, Matrix.det_isEmpty, Matrix.det_isEmpty]
  set A : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ := rep x y (n + 1) α with hA
  have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) -
        ((rep x y (n + 1) (α * β * α⁻¹) : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        (1 - (rep x y (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) *
        ((A⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Units.mul_inv]
  have h2 : (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R).mulVec (fixedVec (y : R) (n + 1)) =
      fixedVec (y : R) (n + 1) := rep_mulVec_fixedVec x y α
  have h3 : Matrix.vecMul (fixedVec (x : R) (n + 1))
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = fixedVec (x : R) (n + 1) :=
    fixedVec_vecMul_rep x y α
  have h4 : ((A⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R).mulVec (fixedVec (y : R) (n + 1)) =
        fixedVec (y : R) (n + 1) :=
    inv_mulVec_of_mulVec_eq _ _ h2
  have h5 : ((A⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R).det *
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have key : (1 - ((rep x y (n + 1) (α * β * α⁻¹) :
      (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R)).adjugate =
        alex x y β •
          Matrix.vecMulVec (fixedVec (y : R) (n + 1)) (fixedVec (x : R) (n + 1)) := by
    rw [h1, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, adjugate_one_sub_rep,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
      adjugate_mulVec_of_mulVec_eq _ _ h4, vecMul_adjugate_of_vecMul_eq _ _ h3,
      Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, smul_smul]
    congr 1
    linear_combination alex x y β * h5
  have h6 := congrFun (congrFun key 0) 0
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, fixedVec_zero, fixedVec_zero, mul_one,
    smul_eq_mul, mul_one, ← alex_eq_adjugate] at h6
  exact h6

/-! ### The parameters `x = y = 1`: permutation matrices -/

/-- The determinant of `1 - B` with the first row of `B` replaced by zero is the determinant
of `1 - B` without its first row and column. -/
theorem det_one_sub_diagonal_mul {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (1 - Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) * B).det =
      ((1 - B).submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · have h : (1 - Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) *
        B).submatrix Fin.succ (Fin.succAbove 0) = (1 - B).submatrix Fin.succ Fin.succ := by
      refine Matrix.ext fun k l => ?_
      simp [Matrix.diagonal_mul, Fin.succ_ne_zero]
    rw [h]
    simp [Matrix.diagonal_mul]
  · intro j _ hj
    simp [Matrix.diagonal_mul, Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Alexander determinant of a braid on `n + 1` strands is the determinant of `1 - B` with
the first row of the Burau matrix `B` replaced by zero. -/
theorem alex_eq_det_one_sub_diagonal_mul (x y : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    alex x y β = (1 - Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) *
      (rep x y (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).det := by
  rw [det_one_sub_diagonal_mul]
  rfl

/-- With both parameters equal to `1` the Burau block exchanges two neighbouring
coordinates. -/
theorem blockFun_block_one_one (i : Fin (n - 1)) (v : Fin n → R) :
    blockFun (block (1 : R) 1) i v = v ∘ Equiv.swap (lo i) (hi i) := by
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp [blockFun_lo, block]
  · by_cases h2 : k = hi i
    · subst h2
      simp [blockFun_hi, block]
    · rw [blockFun_of_ne _ _ _ h1 h2, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- With both parameters equal to `1` the Burau matrix of a braid permutes the coordinates
of a vector by the inverse of the permutation of the braid. -/
theorem rep_one_one_mulVec (β : Braid.BraidGroup n) (v : Fin n → R) :
    (rep (1 : Rˣ) 1 n β : Matrix (Fin n) (Fin n) R).mulVec v =
      v ∘ ⇑(Braid.BraidGroup.toPerm n β)⁻¹ := by
  induction β using braid_induction generalizing v with
  | one => rw [map_one, Units.val_one, Matrix.one_mulVec, map_one, inv_one]; rfl
  | σ i =>
    rw [rep_σ, gen_val, Units.val_one, blockMat_mulVec, blockFun_block_one_one,
      Braid.BraidGroup.toPerm_σ, Braid.BraidGroup.adjSwap, Equiv.swap_inv]
    rfl
  | inv β h =>
    have h1 : v = (rep (1 : Rˣ) 1 n β : Matrix (Fin n) (Fin n) R).mulVec
        (v ∘ ⇑(Braid.BraidGroup.toPerm n β)) := by
      rw [h]
      funext k
      simp
    rw [map_inv, map_inv, inv_inv]
    conv_lhs => rw [h1]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  | mul β γ hβ hγ =>
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hγ, hβ, map_mul, mul_inv_rev]
    rfl

/-- With both parameters equal to `1` the Burau matrix of a braid is the permutation matrix
of the braid: its entry `(k, l)` is `1` if the permutation of the braid sends `l` to `k`, and
`0` otherwise. -/
theorem rep_one_one_apply (β : Braid.BraidGroup n) (k l : Fin n) :
    (rep (1 : Rˣ) 1 n β : Matrix (Fin n) (Fin n) R) k l =
      if Braid.BraidGroup.toPerm n β l = k then 1 else 0 := by
  have h := congrFun (rep_one_one_mulVec (R := R) β (Pi.single l 1)) k
  rw [Matrix.mulVec_single_one] at h
  rw [Matrix.col_apply] at h
  rw [h, Function.comp_apply, Pi.single_apply]
  congr 1
  rw [eq_iff_iff, Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

/-- For a braid on `n + 1` strands whose permutation is one cycle through all points, the
permutation matrix of the braid with its first row replaced by zero is nilpotent: every point
is carried to the first point after at most `n + 1` steps. -/
theorem diagonal_mul_rep_one_one_pow (β : Braid.BraidGroup (n + 1))
    (h : (Braid.BraidGroup.toPerm (n + 1) β).IsCycleOn Set.univ) :
    (Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) *
      (rep (1 : Rˣ) 1 (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) ^ (n + 1) = 0 := by
  set π := Braid.BraidGroup.toPerm (n + 1) β with hπ
  set N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) *
      (rep (1 : Rˣ) 1 (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R) with hN
  have hstep : ∀ (f : Fin (n + 1) → R) (l : Fin (n + 1)),
      Matrix.vecMul f N l = if π l = 0 then 0 else f (π l) := by
    intro f l
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (π l)]
    · rw [hN, Matrix.diagonal_mul, rep_one_one_apply, if_pos rfl]
      split_ifs <;> simp
    · intro k _ hk
      rw [hN, Matrix.diagonal_mul, rep_one_one_apply, if_neg (Ne.symm hk)]
      simp
    · intro hl
      exact absurd (Finset.mem_univ _) hl
  have hzero : ∀ (j : ℕ) (f : Fin (n + 1) → R) (l : Fin (n + 1)),
      (∃ i, 0 < i ∧ i ≤ j ∧ (π ^ i) l = 0) → Matrix.vecMul f (N ^ j) l = 0 := by
    intro j
    induction j with
    | zero =>
      rintro f l ⟨i, hi0, hi, -⟩
      omega
    | succ j ih =>
      rintro f l ⟨i, hi0, hi, hil⟩
      rw [pow_succ, ← Matrix.vecMul_vecMul, hstep]
      split_ifs with h0
      · rfl
      · apply ih
        refine ⟨i - 1, ?_, by omega, ?_⟩
        · rcases Nat.lt_or_ge 1 i with h1 | h1
          · omega
          · have hi1 : i = 1 := by omega
            rw [hi1, pow_one] at hil
            exact absurd hil h0
        · rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hi0]
          exact hil
  have hreach : ∀ l : Fin (n + 1), ∃ i, 0 < i ∧ i ≤ n + 1 ∧ (π ^ i) l = 0 := by
    intro l
    have hfin : (π).IsCycleOn ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
      rwa [Finset.coe_univ]
    obtain ⟨i, hi, hil⟩ := hfin.exists_pow_eq (Finset.mem_univ l) (Finset.mem_univ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · refine ⟨n + 1, Nat.succ_pos n, le_rfl, ?_⟩
      have h1 := hfin.pow_card_apply (Finset.mem_univ l)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [h1]
      rw [h0, pow_zero] at hil
      exact hil
    · exact ⟨i, h0, hi.le, hil⟩
  refine Matrix.ext fun k l => ?_
  have h1 := hzero (n + 1) (Pi.single k 1) l (hreach l)
  rw [Matrix.single_one_vecMul] at h1
  exact h1

/-- For a braid whose permutation is one cycle through all strands, the Alexander determinant
with both parameters equal to `1`, over the integers, is `1`. -/
theorem alex_one_one_of_isCycleOn (β : Braid.BraidGroup n)
    (h : (Braid.BraidGroup.toPerm n β).IsCycleOn Set.univ) :
    alex (1 : ℤˣ) 1 β = 1 := by
  rcases n with _ | n
  · have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
    rw [alex, Matrix.det_isEmpty]
  rw [alex_eq_det_one_sub_diagonal_mul]
  set N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : ℤ) else 1) *
      (rep (1 : ℤˣ) 1 (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) with hN
  have hnil : IsNilpotent N := ⟨n + 1, diagonal_mul_rep_one_one_pow β h⟩
  have hchar : N.charpoly = Polynomial.X ^ Fintype.card (Fin (n + 1)) :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have heval := Matrix.eval_charpoly N 1
  rw [hchar, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one] at heval
  exact heval.symm

/-- For a braid whose permutation is not one cycle through all strands, the Alexander
determinant with both parameters equal to `1`, over the integers, is `0`: the vector that is
`1` on the strands outside the cycle of the first strand is fixed by the permutation matrix. -/
theorem alex_one_one_of_not_isCycleOn (β : Braid.BraidGroup n)
    (h : ¬ (Braid.BraidGroup.toPerm n β).IsCycleOn Set.univ) :
    alex (1 : ℤˣ) 1 β = 0 := by
  rcases n with _ | n
  · exact absurd ⟨(Equiv.bijective _).bijOn_univ, fun x => x.elim0⟩ h
  set π := Braid.BraidGroup.toPerm (n + 1) β with hπ
  obtain ⟨z, hz⟩ : ∃ z : Fin (n + 1), ¬ π.SameCycle 0 z := by
    by_contra hall
    rw [not_exists] at hall
    exact h ⟨(Equiv.bijective π).bijOn_univ,
      fun x _ y _ => (not_not.mp (hall x)).symm.trans (not_not.mp (hall y))⟩
  classical
  set v : Fin (n + 1) → ℤ := fun k => if π.SameCycle 0 k then 0 else 1 with hv
  have hv0 : v 0 = 0 := if_pos (Equiv.Perm.SameCycle.refl _ _)
  have hvz : v z = 1 := if_neg hz
  have hfix : (rep (1 : ℤˣ) 1 (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec v = v := by
    rw [rep_one_one_mulVec]
    funext k
    simp only [Function.comp_apply, hv]
    congr 1
    rw [eq_iff_iff]
    exact Equiv.Perm.sameCycle_symm_apply_right
  have hker : (1 - (rep (1 : ℤˣ) 1 (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)).mulVec v =
      0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  rw [alex, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => v (hi j), ?_, ?_⟩
  · intro h0
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [hv0] at hvz
      exact zero_ne_one hvz
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hz0
    have := congrFun h0 j
    change v j.succ = 0 at this
    rw [hvz] at this
    exact one_ne_zero this
  · funext k
    have h1 := congrFun hker (hi k)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, mul_zero, zero_add] at h1
    exact h1

/-! ### Naturality in the ring -/

section Map

variable {S : Type*} [CommRing S]

/-- Putting a block in position `i` commutes with a change of ring. -/
theorem blockMat_map (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) :
    (blockMat M i).map f = blockMat (M.map f) i := by
  refine Matrix.ext fun k l => ?_
  simp only [Matrix.map_apply, blockMat, Matrix.of_apply]
  split_ifs <;> simp

/-- A change of ring sends the Burau block to the Burau block of the images of the
parameters. -/
theorem block_map (f : R →+* S) (x y : R) : (block x y).map f = block (f x) (f y) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [block]

/-- A change of ring sends the Burau matrix of a generator to the Burau matrix of the images
of the parameters. -/
theorem gen_map (f : R →+* S) (x y : Rˣ) (i : Fin (n - 1)) :
    Units.map (f.mapMatrix (m := Fin n)).toMonoidHom (gen x y i) =
      gen (Units.map (f : R →* S) x) (Units.map (f : R →* S) y) i := by
  apply Units.ext
  rw [Units.coe_map, gen_val, gen_val]
  change (blockMat (block (x : R) (y : R)) i).map f = _
  rw [blockMat_map, block_map]
  rfl

/-- The Burau matrices are natural in the ring: a ring homomorphism sends the Burau matrix of
a braid to the Burau matrix for the images of the parameters. -/
theorem rep_map (f : R →+* S) (x y : Rˣ) (β : Braid.BraidGroup n) :
    (rep (Units.map (f : R →* S) x) (Units.map (f : R →* S) y) n β :
      Matrix (Fin n) (Fin n) S) = (rep x y n β : Matrix (Fin n) (Fin n) R).map f := by
  have h : rep (Units.map (f : R →* S) x) (Units.map (f : R →* S) y) n =
      (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom).comp (rep x y n) := by
    apply Braid.BraidGroup.hom_ext
    intro i
    rw [MonoidHom.comp_apply, rep_σ, rep_σ, gen_map]
  rw [h]
  rfl

/-- The Alexander determinant is natural in the ring. -/
theorem alex_map (f : R →+* S) (x y : Rˣ) (β : Braid.BraidGroup n) :
    f (alex x y β) = alex (Units.map (f : R →* S) x) (Units.map (f : R →* S) y) β := by
  rw [alex, alex, RingHom.map_det, rep_map]
  congr 1
  refine Matrix.ext fun k l => ?_
  simp [Matrix.one_apply]

end Map

end Burau
