/-
The integer Burau matrix at `t = -1` of the braid of a word, as a product of letter matrices.
-/
import Canon.Lemmas.Burau.FixedVectors
import Canon.Lemmas.Burau.Rep

/-!
# The integer Burau matrix at `t = -1` of a braid word

At `t = -1` the Burau matrices of a braid have integer entries.  For a braid given by a word the
matrix is the product of the matrices of the letters, and the matrix of a power of a generator is
known in closed form.

## Main definitions and results

* `Burau.letterMat`: the integer matrix of a letter of a braid word at `t = -1`.
* `Burau.rep_neg_one_mk_val`: the integer Burau matrix at `t = -1` of the braid of a word is the
  product of the matrices of the letters.
* `Burau.prod_map_letterMat_replicate`: the matrix of `k` equal letters.
-/

namespace Burau

open Matrix

variable {n : ℕ}

/-- The integer matrix of a letter of a braid word at `t = -1`: the block with rows `(2, -1)`,
`(1, 0)` for a generator, and its inverse, with rows `(0, 1)`, `(-1, 2)`, for the inverse of a
generator, in the position of the letter. -/
def letterMat (p : Fin (n - 1) × Bool) : Matrix (Fin n) (Fin n) ℤ :=
  blockMat (cond p.2 !![2, -1; 1, 0] !![0, 1; -1, 2]) p.1

/-- The integer Burau matrix at `t = -1` of the braid of a word is the product of the matrices
of its letters. -/
theorem rep_neg_one_mk_val (w : List (Fin (n - 1) × Bool)) :
    ((rep (-1 : ℤˣ) 1 n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
      (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ) = (w.map letterMat).prod := by
  rw [rep_mk]
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, ih]
    congr 1
    obtain ⟨i, b⟩ := p
    cases b
    · rw [cond_false, gen_inv_val, letterMat]
      congr 1
    · rw [cond_true, gen_val, letterMat]
      congr 1

/-- The powers of the block of a generator at `t = -1`. -/
theorem block_neg_one_pow (k : ℕ) :
    (!![2, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ k =
      !![1 + (k : ℤ), -(k : ℤ); (k : ℤ), 1 - (k : ℤ)] := by
  induction k with
  | zero =>
    ext a c
    fin_cases a <;> fin_cases c <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext a c
    fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The powers of the block of the inverse of a generator at `t = -1`. -/
theorem blockInv_neg_one_pow (k : ℕ) :
    (!![0, 1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ^ k =
      !![1 - (k : ℤ), (k : ℤ); -(k : ℤ), 1 + (k : ℤ)] := by
  induction k with
  | zero =>
    ext a c
    fin_cases a <;> fin_cases c <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext a c
    fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The product of the matrices of `k` equal letters: at `t = -1` the `k`-th power of the block
of a generator has rows `(1 + k, -k)`, `(k, 1 - k)`, and that of its inverse has rows
`(1 - k, k)`, `(-k, 1 + k)`. -/
theorem prod_map_letterMat_replicate (k : ℕ) (i : Fin (n - 1)) (b : Bool) :
    ((List.replicate k (i, b)).map letterMat).prod =
      blockMat (cond b !![1 + (k : ℤ), -(k : ℤ); (k : ℤ), 1 - (k : ℤ)]
        !![1 - (k : ℤ), (k : ℤ); -(k : ℤ), 1 + (k : ℤ)]) i := by
  rw [List.map_replicate, List.prod_replicate, letterMat, ← blockMat_pow]
  cases b
  · rw [cond_false, cond_false, blockInv_neg_one_pow]
  · rw [cond_true, cond_true, block_neg_one_pow]

end Burau
