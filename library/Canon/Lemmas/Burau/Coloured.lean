/-
Burau matrices of a braid word whose strands carry colours.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Burau.Alexander

/-!
# Coloured Burau matrices

Let the strands of a braid word `w` on `m` strands carry colours, units of a commutative ring
`R`: the strand that starts in the position `k` has the colour `c k`.  The letters of `w` then
act on `R^m` by coloured Burau blocks, and their product in the order of the word is the
coloured Burau matrix `Burau.colBurau w c`.  It is the matrix of the Fox derivatives of the
words `w(x_k)`, for the Artin automorphism of `w`, under a homomorphism that sends the generator
`x_j` to the colour of the strand that ends in the position `j`.

Read from the labels of the strands, the first letter acting first, the same blocks give the
matrix `Burau.colTimeMat w c`, which is the coloured Burau matrix of the reversed word
(`Burau.colTimeMat_eq_colBurau_reverse`).

## Main definitions

* `Burau.colBlock b x y`: the block of a letter with the sign `b` whose strands start with the
  colours `x` (lower position) and `y` (upper position).
* `Burau.colBurau w c`: the coloured Burau matrix of the word `w` with the colours `c` of the
  strands at the start.
* `Burau.colTimeMat w c`: the matrix by which `w` acts on the labels of the strands.
* `Burau.colFixedVec c`: the vector of the products of the colours of the lower positions.

## Main statements

* `Burau.colBurau_append`, `Burau.colTimeMat_append`: concatenation of words.
* `Burau.colFixedVec_vecMul_colTimeMat`: the action on the labels preserves the pairing with the
  products of the colours.
* `Burau.colBurau_map`: naturality in the ring.
-/

namespace Burau

open Braid

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The coloured Burau block of a letter with the sign `b`, for the colours `x` of the strand
that starts in the lower position and `y` of the strand that starts in the upper position: the
matrix with rows `(1 - x, y)` and `(1, 0)` for a generator, and the matrix with rows `(0, 1)`
and `(x⁻¹, x⁻¹ * (y - 1))` for the inverse of a generator. -/
def colBlock (b : Bool) (x y : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  bif b then !![1 - (x : R), (y : R); 1, 0]
  else !![0, 1; ((x⁻¹ : Rˣ) : R), ((x⁻¹ : Rˣ) : R) * ((y : R) - 1)]

/-- The coloured Burau matrix of a braid word on `m` strands, the strand that starts in the
position `k` having the colour `c k`: the product, in the order of the word, of the coloured
Burau blocks of the letters, each in its position and with the colours of the two strands that
it crosses.  Behind a letter the colours of its two positions are exchanged. -/
def colBurau : List (Fin (m - 1) × Bool) → (Fin m → Rˣ) → Matrix (Fin m) (Fin m) R
  | [], _ => 1
  | l :: w, c => blockMat (colBlock l.2 (c (lo l.1)) (c (hi l.1))) l.1 *
      colBurau w (c ∘ BraidGroup.adjSwap m l.1)

/-- The matrix by which a braid word acts on the labels of its strands, the first letter acting
first, when the strand in the position `k` at the start has the colour `c k`: the letters act by
the coloured Burau blocks with the colours of the strands that arrive in the two positions. -/
def colTimeMat : List (Fin (m - 1) × Bool) → (Fin m → Rˣ) → Matrix (Fin m) (Fin m) R
  | [], _ => 1
  | l :: w, c => colTimeMat w (c ∘ BraidGroup.adjSwap m l.1) *
      blockMat (colBlock l.2 (c (hi l.1)) (c (lo l.1))) l.1

/-- The products of the colours of the lower positions: the entry `a` is the product of the
colours `c b` over the positions `b < a`. -/
def colFixedVec (c : Fin m → Rˣ) (a : Fin m) : R :=
  ∏ b ∈ Finset.univ.filter (· < a), (c b : R)

/-- The coloured Burau matrix of the empty word. -/
@[simp]
theorem colBurau_nil (c : Fin m → Rˣ) : colBurau ([] : List (Fin (m - 1) × Bool)) c = 1 := rfl

/-- The coloured Burau matrix of a word with a first letter. -/
theorem colBurau_cons (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (c : Fin m → Rˣ) :
    colBurau (l :: w) c = blockMat (colBlock l.2 (c (lo l.1)) (c (hi l.1))) l.1 *
      colBurau w (c ∘ BraidGroup.adjSwap m l.1) := rfl

/-- The action of the empty word on the labels. -/
@[simp]
theorem colTimeMat_nil (c : Fin m → Rˣ) : colTimeMat ([] : List (Fin (m - 1) × Bool)) c = 1 :=
  rfl

/-- The action on the labels of a word with a first letter. -/
theorem colTimeMat_cons (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (c : Fin m → Rˣ) :
    colTimeMat (l :: w) c = colTimeMat w (c ∘ BraidGroup.adjSwap m l.1) *
      blockMat (colBlock l.2 (c (hi l.1)) (c (lo l.1))) l.1 := rfl

/-- The transposition of the two positions of a letter exchanges them. -/
theorem adjSwap_lo (i : Fin (m - 1)) : BraidGroup.adjSwap m i (lo i) = hi i :=
  Equiv.swap_apply_left _ _

/-- The transposition of the two positions of a letter exchanges them. -/
theorem adjSwap_hi (i : Fin (m - 1)) : BraidGroup.adjSwap m i (hi i) = lo i :=
  Equiv.swap_apply_right _ _

/-- The transposition of the two positions of a letter is an involution. -/
theorem adjSwap_adjSwap (i : Fin (m - 1)) (k : Fin m) :
    BraidGroup.adjSwap m i (BraidGroup.adjSwap m i k) = k :=
  Equiv.swap_apply_self _ _ k

/-- The inverse of the permutation of the strands of a word with a first letter. -/
theorem strandPerm_cons_inv (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    (strandPerm (l :: w))⁻¹ = BraidGroup.adjSwap m l.1 * (strandPerm w)⁻¹ := by
  rw [strandPerm_cons, mul_inv_rev]
  congr 1

/-- The colours behind a word with a first letter. -/
theorem comp_strandPerm_cons_inv {α : Type*} (c : Fin m → α) (l : Fin (m - 1) × Bool)
    (w : List (Fin (m - 1) × Bool)) :
    c ∘ ⇑(strandPerm (l :: w))⁻¹ = (c ∘ BraidGroup.adjSwap m l.1) ∘ ⇑(strandPerm w)⁻¹ := by
  rw [strandPerm_cons_inv]
  rfl

/-- The permutation of the strands of the reversed word is the inverse permutation. -/
theorem strandPerm_reverse (w : List (Fin (m - 1) × Bool)) :
    strandPerm w.reverse = (strandPerm w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.reverse_cons, strandPerm_append, ih, strandPerm_cons_inv, strandPerm_cons,
      strandPerm_nil, one_mul]

/-- **Concatenation.**  The coloured Burau matrix of a concatenation is the product of the
coloured Burau matrices, the second word with the colours behind the first. -/
theorem colBurau_append (w₁ w₂ : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    colBurau (w₁ ++ w₂) c = colBurau w₁ c * colBurau w₂ (c ∘ ⇑(strandPerm w₁)⁻¹) := by
  induction w₁ generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [List.cons_append, colBurau_cons, colBurau_cons, ih, Matrix.mul_assoc,
      comp_strandPerm_cons_inv]

/-- **Concatenation.**  A word acts on the labels by its first part and then by its second
part, with the colours behind the first part. -/
theorem colTimeMat_append (w₁ w₂ : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    colTimeMat (w₁ ++ w₂) c = colTimeMat w₂ (c ∘ ⇑(strandPerm w₁)⁻¹) * colTimeMat w₁ c := by
  induction w₁ generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [List.cons_append, colTimeMat_cons, colTimeMat_cons, ih, Matrix.mul_assoc,
      comp_strandPerm_cons_inv]

/-- **The action on the labels is the coloured Burau matrix of the reversed word**, with the
colours behind the word. -/
theorem colTimeMat_eq_colBurau_reverse (w : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    colTimeMat w c = colBurau w.reverse (c ∘ ⇑(strandPerm w)⁻¹) := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    have h : ((c ∘ BraidGroup.adjSwap m l.1) ∘ ⇑(strandPerm w)⁻¹) ∘ ⇑(strandPerm w.reverse)⁻¹ =
        c ∘ BraidGroup.adjSwap m l.1 := by
      funext k
      simp [strandPerm_reverse]
    rw [List.reverse_cons, colBurau_append, comp_strandPerm_cons_inv, h, colTimeMat_cons, ih,
      colBurau_cons, colBurau_nil, Matrix.mul_one]
    simp only [Function.comp_apply, adjSwap_lo, adjSwap_hi]

/-! ### The products of the colours and the action on the labels -/

/-- Multiplying a row vector by a block matrix lets the transposed block act on the vector. -/
theorem vecMul_blockMat (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (m - 1)) (v : Fin m → R) :
    Matrix.vecMul v (blockMat M i) = blockFun M.transpose i v := by
  rw [← Matrix.mulVec_transpose, blockMat_transpose, blockMat_mulVec]

/-- The product of the colours below the upper position of a letter is the product below its
lower position times the colour of the lower position. -/
theorem colFixedVec_hi (c : Fin m → Rˣ) (i : Fin (m - 1)) :
    colFixedVec c (hi i) = colFixedVec c (lo i) * (c (lo i) : R) := by
  have h : Finset.univ.filter (· < hi i) = insert (lo i) (Finset.univ.filter (· < lo i)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, hi_val, lo_val]
    omega
  rw [colFixedVec, h, Finset.prod_insert (by simp), colFixedVec, mul_comm]

/-- Exchanging the colours of the two positions of a letter does not change the products of
the colours of the lower positions, except at the upper position of the letter. -/
theorem colFixedVec_comp_adjSwap (c : Fin m → Rˣ) (i : Fin (m - 1)) {a : Fin m}
    (ha : a ≠ hi i) : colFixedVec (c ∘ BraidGroup.adjSwap m i) a = colFixedVec c a := by
  have ha' : (a : ℕ) ≠ (i : ℕ) + 1 := fun h => ha (Fin.ext (by rw [hi_val, h]))
  refine Finset.prod_equiv (BraidGroup.adjSwap m i) (fun b => ?_) fun b _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  by_cases h1 : (b : ℕ) = (i : ℕ)
  · rw [adjSwap_val_left i h1]
    omega
  · by_cases h2 : (b : ℕ) = (i : ℕ) + 1
    · rw [adjSwap_val_right i h2]
      omega
    · rw [adjSwap_val_other i h1 h2]

/-- After the colours of the two positions of a letter are exchanged, the product of the colours
below its upper position is the product below its lower position times the colour of the upper
position. -/
theorem colFixedVec_comp_adjSwap_hi (c : Fin m → Rˣ) (i : Fin (m - 1)) :
    colFixedVec (c ∘ BraidGroup.adjSwap m i) (hi i) = colFixedVec c (lo i) * (c (hi i) : R) := by
  rw [colFixedVec_hi, colFixedVec_comp_adjSwap c i (lo_ne_hi i), Function.comp_apply, adjSwap_lo]

/-- **A letter preserves the pairing with the products of the colours.**  The block of a letter
carries, from the left, the vector of the products of the colours behind the letter to the
vector of the products of the colours before it. -/
theorem colFixedVec_vecMul_blockMat (c : Fin m → Rˣ) (i : Fin (m - 1)) (b : Bool) :
    Matrix.vecMul (colFixedVec (c ∘ BraidGroup.adjSwap m i))
      (blockMat (colBlock b (c (hi i)) (c (lo i))) i) = colFixedVec c := by
  have hinv : (((c (hi i))⁻¹ : Rˣ) : R) * (c (hi i) : R) = 1 := Units.inv_mul _
  rw [vecMul_blockMat]
  funext k
  by_cases h1 : k = lo i
  · subst h1
    rw [blockFun_lo, colFixedVec_comp_adjSwap c i (lo_ne_hi i), colFixedVec_comp_adjSwap_hi]
    cases b
    · simp only [colBlock, cond_false, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      linear_combination (colFixedVec c (lo i)) * hinv
    · simp only [colBlock, cond_true, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      ring
  · by_cases h2 : k = hi i
    · subst h2
      rw [blockFun_hi, colFixedVec_comp_adjSwap c i (lo_ne_hi i), colFixedVec_comp_adjSwap_hi,
        colFixedVec_hi]
      cases b
      · simp only [colBlock, cond_false, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        linear_combination (colFixedVec c (lo i) * ((c (lo i) : R) - 1)) * hinv
      · simp only [colBlock, cond_true, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        ring
    · rw [blockFun_of_ne _ _ _ h1 h2, colFixedVec_comp_adjSwap c i h2]

/-- **The action on the labels preserves the pairing with the products of the colours.**  The
matrix of a word carries, from the left, the vector of the products of the colours behind the
word to the vector of the products of the colours before it. -/
theorem colFixedVec_vecMul_colTimeMat (w : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    Matrix.vecMul (colFixedVec (c ∘ ⇑(strandPerm w)⁻¹)) (colTimeMat w c) = colFixedVec c := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [colTimeMat_cons, comp_strandPerm_cons_inv, ← Matrix.vecMul_vecMul, ih,
      colFixedVec_vecMul_blockMat]

section Map

variable {S : Type*} [CommRing S]

/-- A change of ring sends the coloured Burau block to the block of the images of the
colours. -/
theorem colBlock_map (f : R →+* S) (b : Bool) (x y : Rˣ) :
    (colBlock b x y).map f =
      colBlock b (Units.map (f : R →* S) x) (Units.map (f : R →* S) y) := by
  have hinv : f ((x⁻¹ : Rˣ) : R) = (((Units.map (f : R →* S) x)⁻¹ : Sˣ) : S) := by
    rw [← map_inv]
    rfl
  have hx : ((Units.map (f : R →* S) x : Sˣ) : S) = f x := rfl
  have hy : ((Units.map (f : R →* S) y : Sˣ) : S) = f y := rfl
  ext a a'
  cases b
  · fin_cases a <;> fin_cases a' <;>
      simp only [colBlock, cond_false, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, map_zero, map_one, map_mul, map_sub, hinv, hy]
  · fin_cases a <;> fin_cases a' <;>
      simp only [colBlock, cond_true, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, map_zero, map_one, map_sub, hx, hy]

/-- The coloured Burau matrices are natural in the ring: a ring homomorphism sends the coloured
Burau matrix of a word to that for the images of the colours. -/
theorem colBurau_map (f : R →+* S) (w : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    (colBurau w c).map f = colBurau w fun k => Units.map (f : R →* S) (c k) := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [colBurau_cons, colBurau_cons, Matrix.map_mul, blockMat_map, colBlock_map, ih]
    rfl

end Map

end Burau
