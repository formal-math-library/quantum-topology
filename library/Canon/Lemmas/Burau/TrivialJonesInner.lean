/-
The determinants of a family of closed braids on six strands.
-/
import Canon.Lemmas.Burau.ListDeterminant
import Canon.Lemmas.Burau.WordMatrix

/-!
# The determinants of the knots inside the links with the Jones polynomial of an unlink

The closures of the words `Braid.TrivialJones.fanWord n j` are links with the Jones polynomial of
an unlink.  One of their components runs through the strands `1, …, 6` at the top of the braid.
If the other strands are deleted, the word `Braid.TrivialJones.innerWord n` on six strands is left.
The closed braid of this word is a knot of determinant `8 (n + 1) (n + 2) + 5`, which tells the
links of the family apart.

## Main results

* `Braid.TrivialJones.innerWord n`: the word of the component.
* `Braid.TrivialJones.natAbs_alex_innerWord`: its Alexander determinant at `t = -1`.
-/

namespace Braid.TrivialJones

open Burau Matrix

/-- The word on six strands that is left of `Braid.TrivialJones.fanWord n j` when all strands but
`1, …, 6` are deleted.  It has a power of the generator `σ₂` and a power of its inverse. -/
def innerWord (n : ℕ) : List (Fin (5 + 1 - 1) × Bool) :=
  [(0, false), (1, false), (2, false), (3, false), (4, false), (3, true), (2, true), (1, true),
    (0, true)] ++ List.replicate (n + 1) (2, true) ++ [(3, false)] ++
    List.replicate (n + 2) (2, false) ++
    [(3, true), (3, true), (1, false), (4, true), (2, false), (3, true), (2, false), (1, true)]

/-- If multiplication by `L` changes `A` by `B` and leaves `B` as it is, multiplication by the
power `L ^ k` changes `A` by `k` times `B`. -/
theorem mul_pow_eq_add_natCast_smul {R : Type*} [Ring R] {A B L : R} (hA : A * L = A + B)
    (hB : B * L = B) (k : ℕ) : A * L ^ k = A + (k : ℤ) • B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, hA, smul_mul_assoc, hB, Nat.cast_succ, add_smul,
      one_smul]
    abel

/-- **The determinant of the closed braid of `innerWord n`**: the Alexander determinant of the
braid at `t = -1` is `8 (n + 1) (n + 2) + 5` up to sign. -/
theorem natAbs_alex_innerWord (n : ℕ) : (Burau.alex (-1 : ℤˣ) 1
    (BraidGroup.mk 6 (FreeGroup.mk (innerWord n)))).natAbs = 8 * (n + 1) * (n + 2) + 5 := by
  -- the matrix of the first half of the word
  let X : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 1; -2, 1, 0, 0, 0, 2; -2, 0, 2, -1, 0, 2;
    -2, 0, 1, 0, 0, 2; -2, 0, 0, 0, 1, 2; -1, 0, 0, 0, 0, 2]
  let Y : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0;
    0, 0, 1, -1, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
  have hX : ([(0, false), (1, false), (2, false), (3, false), (4, false), (3, true), (2, true),
      (1, true), (0, true), (2, true)].map (letterMat (n := 6))).prod = X := by decide +kernel
  have hXY := mul_pow_eq_add_natCast_smul (A := X) (B := Y) (L := letterMat (2, true))
    (by decide +kernel) (by decide +kernel) n
  -- the matrix of the second half of the word
  let Z : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, -1, 2, 0, 0;
    0, 0, 0, 0, 1, 0; 0, 0, 2, -3, 2, 0; 0, 0, 0, 0, 0, 1]
  let W : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0;
    0, 0, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0; 0, 0, 0, 0, 0, 0]
  have hZ : ([(3, false), (2, false), (2, false)].map (letterMat (n := 6))).prod = Z := by
    decide +kernel
  have hZW := mul_pow_eq_add_natCast_smul (A := Z) (B := W) (L := letterMat (2, false))
    (by decide +kernel) (by decide +kernel) n
  let S : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 0, -2, 0, 4, -1, 0; 0, -6, 1, 8, -2, 0;
    0, -8, 0, 13, -6, 2; 0, -6, 0, 10, -4, 1; 0, -1, 0, 2, 0, 0]
  have hS : ([(3, true), (3, true), (1, false), (4, true), (2, false), (3, true), (2, false),
      (1, true)].map (letterMat (n := 6))).prod = S := by decide +kernel
  have hword : innerWord n = [(0, false), (1, false), (2, false), (3, false), (4, false),
      (3, true), (2, true), (1, true), (0, true), (2, true)] ++ List.replicate n (2, true) ++
      ([(3, false), (2, false), (2, false)] ++ List.replicate n (2, false)) ++
      [(3, true), (3, true), (1, false), (4, true), (2, false), (3, true), (2, false),
        (1, true)] := by
    simp [innerWord, List.replicate_succ]
  have hP : ((innerWord n).map (letterMat (n := 6))).prod =
      (X + (n : ℤ) • Y) * ((Z + (n : ℤ) • W) * S) := by
    rw [hword, List.map_append, List.prod_append, List.map_append, List.prod_append,
      List.map_append, List.prod_append, hX, List.map_append, List.prod_append, hZ, hS,
      List.map_replicate, List.prod_replicate, List.map_replicate, List.prod_replicate, hXY, hZW,
      mul_assoc]
  -- the entries of `1 - B` as polynomials in `n`
  let C₀ : Matrix (Fin 5) (Fin 5) ℤ := !![5, 0, -8, 1, 0; 16, 3, -30, 16, -7; 12, 1, -21, 10, -4;
    2, -2, -1, -5, 4; 2, 0, -4, 0, 1]
  let C₁ : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 0, 0, 0; 8, 3, -18, 14, -7; 6, 2, -13, 10, -5;
    -2, -1, 5, -4, 2; 0, 0, 0, 0, 0]
  let C₂ : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 0, 0, 0; 2, 1, -5, 4, -2; 2, 1, -5, 4, -2;
    0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
  have h₀ : (1 - X * (Z * S)).submatrix hi hi = C₀ := by decide +kernel
  have h₁ : (-(X * (W * S) + Y * (Z * S))).submatrix hi hi = C₁ := by decide +kernel
  have h₂ : (-(Y * (W * S))).submatrix hi hi = C₂ := by decide +kernel
  let C : ℕ → ℕ → List ℤ := fun i j => [C₀ (Fin.ofNat 5 i) (Fin.ofNat 5 j),
    C₁ (Fin.ofNat 5 i) (Fin.ofNat 5 j), C₂ (Fin.ofNat 5 i) (Fin.ofNat 5 j)]
  have hC : (1 - ((innerWord n).map (letterMat (n := 6))).prod).submatrix hi hi =
      Matrix.of fun i j : Fin 5 => polyAt (n : ℤ) (C i j) := by
    ext i j
    simp only [C, hP, ← h₀, ← h₁, ← h₂, Fin.ofNat_val_eq_self, Matrix.of_apply,
      Matrix.submatrix_apply, polyAt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_id]
    ring
  have hdet : polyEqv (polyDet 5 C) [-21, -24, -8] = true := by decide +kernel
  have h : Burau.alex (-1 : ℤˣ) 1 (BraidGroup.mk 6 (FreeGroup.mk (innerWord n))) =
      -((8 * (n + 1) * (n + 2) + 5 : ℕ) : ℤ) := by
    rw [alex, rep_neg_one_mk_val]
    refine (congrArg Matrix.det hC).trans ((det_of_polyAt (n : ℤ) 5 C).trans ?_)
    rw [polyAt_eq_of_polyEqv _ _ _ hdet]
    simp only [polyAt]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

end Braid.TrivialJones
