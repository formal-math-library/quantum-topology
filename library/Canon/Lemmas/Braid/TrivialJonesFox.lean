/-
Fox colourings of the closures of the braid words `Braid.TrivialJones.blockWord n`.
-/
import Canon.Lemmas.Braid.TrivialJonesWords
import Canon.Lemmas.Burau.KernelCount
import Canon.Lemmas.Burau.WordMatrix

/-!
# Fox colourings of the closures of the words `blockWord n`

The closure of the braid word `Braid.TrivialJones.blockWord n` on eight strands is a link with
the Jones polynomial of the unlink of two components.  The links of this family are told apart
by their numbers of Fox colourings: modulo `N` the closure of `blockWord n` has
`N ^ 2 * gcd (N, 36 (n + 1) (n + 2) + 23)` Fox colourings.

The number of Fox colourings modulo `N` is the number of vectors over `ℤ/N` fixed by the Burau
matrix `B` of the braid at `t = -1`.  For `blockWord n` this integer matrix is
`headMat * twistMat n * tailMat`: the matrices of the two fixed parts of the word and the matrix
of the middle part `σ₄ ^ (n + 1) σ₅⁻¹ σ₄ ^ (-(n + 2))`, whose entries are polynomials in `n`.
Integer matrices with polynomial entries, invertible for every `n`, bring `B - 1` to the diagonal
form `(1, 1, 1, 0, 1, 36 (n + 1) (n + 2) + 23, 1, 0)`, and the count follows from
`Burau.numFixed_eq_prod_gcd`.

## Main results

* `Braid.TrivialJones.rep_neg_one_blockWord`: the integer Burau matrix at `t = -1` of
  `blockWord n`.
* `Braid.TrivialJones.numFixed_blockWord`: the Burau matrix at `t = -1` of `blockWord n` fixes
  `N ^ 2 * gcd (N, 36 (n + 1) (n + 2) + 23)` vectors over `ℤ/N`.
-/

namespace Braid

namespace TrivialJones

open Matrix Burau

/-! ### The matrices of the fixed parts of the words -/

/-- The integer Burau matrix at `t = -1` of the word `conjWord ++ headWord`. -/
def headMat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![6, -2, 5, -6, 4, -4, 0, -2;
    0, 0, -2, 2, 0, 0, 0, 1;
    -2, 1, -4, 4, 0, 0, 0, 2;
    -2, 0, -4, 4, 1, 0, 0, 2;
    -2, 0, -4, 4, 0, 1, 0, 2;
    6, 0, 4, -6, 4, -4, -1, -2;
    5, 0, 4, -6, 4, -4, 0, -2;
    2, 0, 2, -3, 2, -2, 0, 0]

/-- The inverse of the matrix `headMat`. -/
def headMatInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-4, 10, -8, 8, -8, 0, 1, 2;
    -8, 18, -15, 16, -16, 0, 2, 4;
    -11, 26, -22, 24, -24, 0, 2, 6;
    -10, 24, -20, 22, -22, 0, 2, 5;
    -8, 18, -16, 17, -16, 0, 2, 4;
    -8, 18, -16, 16, -15, 0, 2, 4;
    -4, 10, -8, 8, -8, -1, 2, 2;
    -2, 5, -4, 4, -4, 0, 0, 2]

/-- The integer Burau matrix at `t = -1` of the word `tailWord ++ conjInvWord`. -/
def tailMat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0;
    -8, 16, -18, 16, -12, 1, 0, 6;
    -16, 32, -38, 34, -24, 2, 0, 11;
    -15, 30, -36, 32, -22, 2, 0, 10;
    -16, 32, -38, 33, -24, 2, 0, 12;
    -26, 52, -60, 52, -39, 6, -2, 18;
    -20, 40, -46, 40, -30, 4, -1, 14;
    -4, 8, -9, 8, -6, 0, 0, 4]

/-- The inverse of the matrix `tailMat`. -/
def tailMatInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 6, 2, -3, 4, 6, -12, -4;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 4, 0, 0, 0, 2, -4, -1;
    0, 6, 0, 0, 1, 4, -8, -2;
    0, 2, -2, 2, 0, 1, -2, 0;
    0, 13, -2, 0, 4, 8, -16, -6;
    0, 12, -2, 0, 4, 6, -13, -6;
    0, 6, -1, 0, 2, 4, -8, -2]

/-- The product `headMatInv * tailMatInv`. -/
def gapMat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 4, -4, 0, -2, 3, -2;
    2, 4, 8, -8, 0, -2, 2, -5;
    4, 2, 16, -15, 0, -2, 2, -6;
    4, 2, 15, -14, 0, -2, 2, -6;
    2, 6, 8, -8, 1, 0, -2, -6;
    2, 2, 6, -6, 0, -3, 4, -4;
    2, -1, 4, -4, 0, -4, 6, -2;
    1, 0, 2, -2, 0, 0, 0, 0]

/-- The matrix `headMatInv` is a left inverse of `headMat`. -/
theorem headMatInv_mul_headMat : headMatInv * headMat = 1 := by
  decide

/-- The matrix `tailMatInv` is a right inverse of `tailMat`. -/
theorem tailMat_mul_tailMatInv : tailMat * tailMatInv = 1 := by
  decide

/-- The matrix `gapMat` is the product of the inverses of `headMat` and `tailMat`. -/
theorem headMatInv_mul_tailMatInv : headMatInv * tailMatInv = gapMat := by
  decide

/-- The product of the matrices of the letters of `conjWord ++ headWord` is `headMat`. -/
theorem prod_map_letterMat_head :
    ((conjWord ++ headWord).map letterMat).prod = headMat := by
  have s1 : letterMat ((0 : Fin (8 - 1)), true) * letterMat (1, true) *
        letterMat (2, true) * letterMat (3, true) =
      (!![2, -2, 2, -2, 1, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, 0, 1] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s2 : (!![2, -2, 2, -2, 1, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, 0, 1] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (6, true) * letterMat (5, true) * letterMat (0, false) * letterMat (1, false) =
      (!![2, -2, 2, -2, 1, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0;
        -1, 0, 2, 0, 0, 0, 0, 0;
        0, -1, 2, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 2, -1, 0;
        0, 0, 0, 0, 0, 2, 0, -1;
        0, 0, 0, 0, 0, 1, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s3 : (!![2, -2, 2, -2, 1, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0;
        -1, 0, 2, 0, 0, 0, 0, 0;
        0, -1, 2, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 2, -1, 0;
        0, 0, 0, 0, 0, 2, 0, -1;
        0, 0, 0, 0, 0, 1, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (2, false) * letterMat (3, true) * letterMat (4, true) * letterMat (5, false) =
      (!![2, -2, 2, -3, 4, 0, -2, 0;
        0, 0, 0, 2, -2, 0, 1, 0;
        -1, 0, 0, 4, -4, 0, 2, 0;
        0, -1, 0, 4, -4, 0, 2, 0;
        0, 0, -1, 4, -4, 0, 2, 0;
        0, 0, 0, 0, 2, 1, -2, 0;
        0, 0, 0, 0, 2, 0, 0, -1;
        0, 0, 0, 0, 1, 0, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s4 : (!![2, -2, 2, -3, 4, 0, -2, 0;
        0, 0, 0, 2, -2, 0, 1, 0;
        -1, 0, 0, 4, -4, 0, 2, 0;
        0, -1, 0, 4, -4, 0, 2, 0;
        0, 0, -1, 4, -4, 0, 2, 0;
        0, 0, 0, 0, 2, 1, -2, 0;
        0, 0, 0, 0, 2, 0, 0, -1;
        0, 0, 0, 0, 1, 0, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (6, false) * letterMat (5, true) * letterMat (4, true) * letterMat (3, true) =
      (!![2, -2, 2, 2, 3, -4, 0, -2;
        0, 0, 0, 0, -2, 2, 0, 1;
        -1, 0, 0, 0, -4, 4, 0, 2;
        0, -1, 0, 0, -4, 4, 0, 2;
        0, 0, -1, 0, -4, 4, 0, 2;
        0, 0, 0, 6, 0, -2, -1, -2;
        0, 0, 0, 5, 0, -2, 0, -2;
        0, 0, 0, 2, 0, -1, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s5 : (!![2, -2, 2, 2, 3, -4, 0, -2;
        0, 0, 0, 0, -2, 2, 0, 1;
        -1, 0, 0, 0, -4, 4, 0, 2;
        0, -1, 0, 0, -4, 4, 0, 2;
        0, 0, -1, 0, -4, 4, 0, 2;
        0, 0, 0, 6, 0, -2, -1, -2;
        0, 0, 0, 5, 0, -2, 0, -2;
        0, 0, 0, 2, 0, -1, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (2, true) * letterMat (1, true) * letterMat (3, false) * letterMat (0, true) =
      (!![6, -2, 2, -3, 4, -4, 0, -2;
        0, 0, 0, 2, -4, 2, 0, 1;
        -2, 1, 0, 4, -8, 4, 0, 2;
        -2, 0, 1, 4, -8, 4, 0, 2;
        -2, 0, 0, 4, -7, 4, 0, 2;
        6, 0, 0, 0, 0, -2, -1, -2;
        5, 0, 0, 0, 0, -2, 0, -2;
        2, 0, 0, 0, 0, -1, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s6 : (!![6, -2, 2, -3, 4, -4, 0, -2;
        0, 0, 0, 2, -4, 2, 0, 1;
        -2, 1, 0, 4, -8, 4, 0, 2;
        -2, 0, 1, 4, -8, 4, 0, 2;
        -2, 0, 0, 4, -7, 4, 0, 2;
        6, 0, 0, 0, 0, -2, -1, -2;
        5, 0, 0, 0, 0, -2, 0, -2;
        2, 0, 0, 0, 0, -1, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (4, false) * letterMat (3, false) * letterMat (3, false) * letterMat (2, false) =
      (!![6, -2, 5, -8, 6, -4, 0, -2;
        0, 0, -2, 4, -2, 0, 0, 1;
        -2, 1, -4, 8, -4, 0, 0, 2;
        -2, 0, -4, 9, -4, 0, 0, 2;
        -2, 0, -4, 8, -4, 1, 0, 2;
        6, 0, 4, -8, 6, -4, -1, -2;
        5, 0, 4, -8, 6, -4, 0, -2;
        2, 0, 2, -4, 3, -2, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s7 : (!![6, -2, 5, -8, 6, -4, 0, -2;
        0, 0, -2, 4, -2, 0, 0, 1;
        -2, 1, -4, 8, -4, 0, 0, 2;
        -2, 0, -4, 9, -4, 0, 0, 2;
        -2, 0, -4, 8, -4, 1, 0, 2;
        6, 0, 4, -8, 6, -4, -1, -2;
        5, 0, 4, -8, 6, -4, 0, -2;
        2, 0, 2, -4, 3, -2, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (3, false) =
      (!![6, -2, 5, -6, 4, -4, 0, -2;
        0, 0, -2, 2, 0, 0, 0, 1;
        -2, 1, -4, 4, 0, 0, 0, 2;
        -2, 0, -4, 4, 1, 0, 0, 2;
        -2, 0, -4, 4, 0, 1, 0, 2;
        6, 0, 4, -6, 4, -4, -1, -2;
        5, 0, 4, -6, 4, -4, 0, -2;
        2, 0, 2, -3, 2, -2, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  simp only [conjWord, headWord, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  rw [s1, s2, s3, s4, s5, s6, s7]
  rfl

/-- The product of the matrices of the letters of `tailWord ++ conjInvWord` is `tailMat`. -/
theorem prod_map_letterMat_tail :
    ((tailWord ++ conjInvWord).map letterMat).prod = tailMat := by
  have s1 : letterMat ((3 : Fin (8 - 1)), true) * letterMat (5, true) *
        letterMat (2, true) * letterMat (5, true) =
      (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 2, -1, 0, 0, 0, 0;
        0, 0, 2, 0, -1, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 3, -2, 0;
        0, 0, 0, 0, 0, 2, -1, 0;
        0, 0, 0, 0, 0, 0, 0, 1] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s2 : (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 2, -1, 0, 0, 0, 0;
        0, 0, 2, 0, -1, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 3, -2, 0;
        0, 0, 0, 0, 0, 2, -1, 0;
        0, 0, 0, 0, 0, 0, 0, 1] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (1, false) * letterMat (6, true) * letterMat (2, false) * letterMat (3, false) =
      (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0;
        0, -2, 1, 0, 2, 0, 0, 0;
        0, -2, 0, 1, 2, 0, 0, 0;
        0, -1, 0, 0, 2, 0, 0, 0;
        0, 0, 0, 0, 0, 3, -4, 2;
        0, 0, 0, 0, 0, 2, -2, 1;
        0, 0, 0, 0, 0, 0, 1, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s3 : (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0;
        0, -2, 1, 0, 2, 0, 0, 0;
        0, -2, 0, 1, 2, 0, 0, 0;
        0, -1, 0, 0, 2, 0, 0, 0;
        0, 0, 0, 0, 0, 3, -4, 2;
        0, 0, 0, 0, 0, 2, -2, 1;
        0, 0, 0, 0, 0, 0, 1, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (4, false) * letterMat (5, true) * letterMat (4, false) * letterMat (3, true) =
      (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, -2, 0, 4, -1, 0;
        0, -2, 1, -4, 0, 8, -2, 0;
        0, -2, 0, -2, -1, 8, -2, 0;
        0, -1, 0, -4, 0, 8, -2, 0;
        0, 0, 0, -8, 0, 13, -6, 2;
        0, 0, 0, -6, 0, 10, -4, 1;
        0, 0, 0, -1, 0, 2, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s4 : (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, -2, 0, 4, -1, 0;
        0, -2, 1, -4, 0, 8, -2, 0;
        0, -2, 0, -2, -1, 8, -2, 0;
        0, -1, 0, -4, 0, 8, -2, 0;
        0, 0, 0, -8, 0, 13, -6, 2;
        0, 0, 0, -6, 0, 10, -4, 1;
        0, 0, 0, -1, 0, 2, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (2, true) * letterMat (1, true) * letterMat (3, false) * letterMat (4, false) =
      (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, -2, 0, 0, -4, 8, -1, 0;
        0, -6, 2, 0, -8, 15, -2, 0;
        0, -6, 2, 1, -8, 14, -2, 0;
        0, -6, 1, 0, -8, 16, -2, 0;
        0, -8, 0, 0, -13, 26, -6, 2;
        0, -6, 0, 0, -10, 20, -4, 1;
        0, -1, 0, 0, -2, 4, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s5 : (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, -2, 0, 0, -4, 8, -1, 0;
        0, -6, 2, 0, -8, 15, -2, 0;
        0, -6, 2, 1, -8, 14, -2, 0;
        0, -6, 1, 0, -8, 16, -2, 0;
        0, -8, 0, 0, -13, 26, -6, 2;
        0, -6, 0, 0, -10, 20, -4, 1;
        0, -1, 0, 0, -2, 4, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (3, false) * letterMat (5, false) * letterMat (6, false) * letterMat (3, false) =
      (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, -2, 0, 8, -12, 1, 0, 6;
        0, -6, 2, 16, -24, 2, 0, 11;
        0, -6, 2, 15, -22, 2, 0, 10;
        0, -6, 1, 16, -24, 2, 0, 12;
        0, -8, 0, 26, -39, 6, -2, 18;
        0, -6, 0, 20, -30, 4, -1, 14;
        0, -1, 0, 4, -6, 0, 0, 4] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  have s6 : (!![1, 0, 0, 0, 0, 0, 0, 0;
        0, -2, 0, 8, -12, 1, 0, 6;
        0, -6, 2, 16, -24, 2, 0, 11;
        0, -6, 2, 15, -22, 2, 0, 10;
        0, -6, 1, 16, -24, 2, 0, 12;
        0, -8, 0, 26, -39, 6, -2, 18;
        0, -6, 0, 20, -30, 4, -1, 14;
        0, -1, 0, 4, -6, 0, 0, 4] : Matrix (Fin 8) (Fin 8) ℤ) *
        letterMat (2, false) * letterMat (1, false) * letterMat (0, false) =
      (!![0, 1, 0, 0, 0, 0, 0, 0;
        -8, 16, -18, 16, -12, 1, 0, 6;
        -16, 32, -38, 34, -24, 2, 0, 11;
        -15, 30, -36, 32, -22, 2, 0, 10;
        -16, 32, -38, 33, -24, 2, 0, 12;
        -26, 52, -60, 52, -39, 6, -2, 18;
        -20, 40, -46, 40, -30, 4, -1, 14;
        -4, 8, -9, 8, -6, 0, 0, 4] : Matrix (Fin 8) (Fin 8) ℤ) := by
    decide
  simp only [tailWord, conjInvWord, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  rw [s1, s2, s3, s4, s5, s6]
  rfl

/-! ### The matrix of the middle part -/

/-- The integer Burau matrix at `t = -1` of `σ₄ ^ (n + 1) σ₅⁻¹ σ₄ ^ (-(n + 2))`, as a matrix with
polynomial entries in `n`. -/
def twistMat (n : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, -2 - 3 * n - n ^ 2, 4 + 4 * n + n ^ 2, -1 - n, 0;
    0, 0, 0, 0, -1 - 2 * n - n ^ 2, 2 + 3 * n + n ^ 2, -n, 0;
    0, 0, 0, 0, 2 + n, -3 - n, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- The matrix with the block `X` in the rows and columns `4`, `5`. -/
theorem blockMat_four (X : Matrix (Fin 2) (Fin 2) ℤ) :
    blockMat X (4 : Fin (8 - 1)) =
      !![1, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, X 0 0, X 0 1, 0, 0;
      0, 0, 0, 0, X 1 0, X 1 1, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix with the block `X` in the rows and columns `5`, `6`. -/
theorem blockMat_five (X : Matrix (Fin 2) (Fin 2) ℤ) :
    blockMat X (5 : Fin (8 - 1)) =
      !![1, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, X 0 0, X 0 1, 0;
      0, 0, 0, 0, 0, X 1 0, X 1 1, 0;
      0, 0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 1600000 in
-- sixty-four entries, each an identity between polynomials in `n`
/-- The product of the matrices of the letters of `σ₄ ^ (n + 1) σ₅⁻¹ σ₄ ^ (-(n + 2))` is
`twistMat n`. -/
theorem prod_map_letterMat_twist (n : ℕ) :
    ((List.replicate (n + 1) ((4 : Fin (8 - 1)), true) ++ [(5, false)] ++
      List.replicate (n + 2) (4, false)).map letterMat).prod = twistMat n := by
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append,
    prod_map_letterMat_replicate, prod_map_letterMat_replicate]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true,
    cond_false, letterMat, blockMat_four, blockMat_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, twistMat] <;> ring

/-- **The integer Burau matrix at `t = -1` of the braid of `blockWord n`** is the product
`headMat * twistMat n * tailMat`. -/
theorem rep_neg_one_blockWord (n : ℕ) :
    ((rep (-1 : ℤˣ) 1 8 (BraidGroup.mk 8 (FreeGroup.mk (blockWord n))) :
      (Matrix (Fin 8) (Fin 8) ℤ)ˣ) : Matrix (Fin 8) (Fin 8) ℤ) =
      headMat * twistMat n * tailMat := by
  have h : blockWord n = (conjWord ++ headWord) ++
      (List.replicate (n + 1) ((4 : Fin (8 - 1)), true) ++ [(5, false)] ++
        List.replicate (n + 2) (4, false)) ++ (tailWord ++ conjInvWord) := by
    simp only [blockWord, coreWord, List.append_assoc]
  rw [rep_neg_one_mk_val, h, List.map_append, List.prod_append, List.map_append,
    List.prod_append, prod_map_letterMat_head, prod_map_letterMat_tail,
    prod_map_letterMat_twist]

/-! ### The diagonal form -/

/-- The matrix that multiplies `twistMat n - gapMat` on the left in its diagonal form. -/
def smithU (n : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, -1;
    0, -1, 1, 0, 0, 0, 0, -2;
    2, 6, -9, 0, 0, 0, 0, 22;
    0, 0, -1, 1, 0, 0, 0, 0;
    70 + 37 * n, 208 + 105 * n, -311 - 158 * n, 0, 0, -1, -n, 760 + 387 * n;
    -96 - 110 * n - 37 * n ^ 2, -279 - 316 * n - 105 * n ^ 2, 417 + 474 * n + 158 * n ^ 2, 0,
      0, 2 + n, 1 + 2 * n + n ^ 2, -1020 - 1160 * n - 387 * n ^ 2;
    -1, -2, 3, 0, 0, 0, 0, -7;
    1, -1, 0, 0, 1, -1, 1, -1]

/-- The inverse of the matrix `smithU n`. -/
def smithUInv (n : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, -1, 0, 0, 0, -3, 0;
    -2, -3, -1, 0, 0, 0, -2, 0;
    -4, -2, -1, 0, 0, 0, -2, 0;
    -4, -2, -1, 1, 0, 0, -2, 0;
    -2, -6, 57 + 57 * n + 17 * n ^ 2, 0, -3 - 3 * n - n ^ 2, -1 - n, 1 - n, 1;
    -2, -2, 33 + 40 * n + 17 * n ^ 2, 0, -1 - 2 * n - n ^ 2, -n, -4 - n, 0;
    -2, 1, -24 - 17 * n, 0, 2 + n, 1, -4, 0;
    -1, 0, 0, 0, 0, 0, 0, 0]

/-- The matrix that multiplies `twistMat n - gapMat` on the right in its diagonal form. -/
def smithV (n : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -2, 0, 0, -4, 0, 1;
    0, 1, 3, 0, 0, 6, 0, 1;
    0, 0, 1, 1, 0, 2, 0, 1;
    0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, 0, 1, 71 + 36 * n, 0, 1;
    0, 0, 17, 0, 0, 35, 0, 1;
    0, 0, 11, 0, 0, 22, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- The inverse of the matrix `smithV n`. -/
def smithVInv (n : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 2, -2, 0, 0, 0, -1;
    0, 1, -3, 3, 0, 0, 0, -1;
    0, 0, 35, -35, 0, -2, 0, 2;
    0, 0, 0, 1, 0, 0, 0, -1;
    0, 0, 1207 + 612 * n, -1207 - 612 * n, 1, -71 - 36 * n, 0, 70 + 36 * n;
    0, 0, -17, 17, 0, 1, 0, -1;
    0, 0, -11, 11, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- The matrix `smithUInv n` is a left inverse of `smithU n`. -/
theorem smithUInv_mul_smithU (n : ℤ) : smithUInv n * smithU n = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smithUInv, smithU, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

/-- The matrix `smithVInv n` is a right inverse of `smithV n`. -/
theorem smithV_mul_smithVInv (n : ℤ) : smithV n * smithVInv n = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smithV, smithVInv, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

set_option maxHeartbeats 1600000 in
-- sixty-four entries, each an identity between polynomials in `n`
/-- The matrix `twistMat n - gapMat`, multiplied on the left by `smithU n`, is the diagonal
matrix `(1, 1, 1, 0, 1, 36 (n + 1) (n + 2) + 23, 1, 0)` times the inverse of `smithV n`. -/
theorem smithU_mul_sub (n : ℤ) :
    smithU n * (twistMat n - gapMat) =
      diagonal ![1, 1, 1, 0, 1, 36 * (n + 1) * (n + 2) + 23, 1, 0] * smithVInv n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smithU, twistMat, gapMat, smithVInv, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

/-! ### The number of fixed vectors -/

/-- **Fox colourings of the closure of `blockWord n`.**  The Burau matrix at `t = -1` of the
braid of `blockWord n` fixes `N ^ 2 * gcd (N, 36 (n + 1) (n + 2) + 23)` vectors over `ℤ/N`. -/
theorem numFixed_blockWord (N : ℕ) [NeZero N] (n : ℕ) :
    numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord n))) =
      N ^ 2 * Int.gcd (N : ℤ) (36 * ((n : ℤ) + 1) * ((n : ℤ) + 2) + 23) := by
  have hU : IsUnit (smithU n * headMatInv) := by
    refine IsUnit.of_mul_eq_one_right (headMat * smithUInv n) ?_
    rw [mul_assoc, ← mul_assoc (smithUInv _), smithUInv_mul_smithU, one_mul,
      mul_eq_one_comm.1 headMatInv_mul_headMat]
  have hV : IsUnit (tailMatInv * smithV n) := by
    refine IsUnit.of_mul_eq_one (smithVInv n * tailMat) ?_
    rw [mul_assoc, ← mul_assoc (smithV _), smithV_mul_smithVInv, one_mul,
      mul_eq_one_comm.1 tailMat_mul_tailMatInv]
  have h : smithU n * headMatInv *
      ((rep (-1 : ℤˣ) 1 8 (BraidGroup.mk 8 (FreeGroup.mk (blockWord n)))).val - 1) *
        (tailMatInv * smithV n) =
      diagonal ![1, 1, 1, 0, 1, 36 * ((n : ℤ) + 1) * ((n : ℤ) + 2) + 23, 1, 0] := by
    have h1 : headMatInv * (headMat * twistMat n * tailMat - 1) * tailMatInv =
        twistMat n - gapMat := by
      rw [mul_sub, sub_mul, mul_one, ← mul_assoc, ← mul_assoc, headMatInv_mul_headMat, one_mul,
        mul_assoc, tailMat_mul_tailMatInv, mul_one, headMatInv_mul_tailMatInv]
    have h2 : smithU n * headMatInv * (headMat * twistMat n * tailMat - 1) *
          (tailMatInv * smithV n) =
        smithU n * (headMatInv * (headMat * twistMat n * tailMat - 1) * tailMatInv) *
          smithV n := by
      simp only [mul_assoc]
    rw [rep_neg_one_blockWord, h2, h1, smithU_mul_sub, mul_assoc,
      mul_eq_one_comm.1 (smithV_mul_smithVInv _), mul_one]
  rw [numFixed_eq_prod_gcd N _ hU hV h, Fin.prod_univ_eight]
  simp [Int.gcd, Nat.gcd_comm]
  ring

end TrivialJones

end Braid
