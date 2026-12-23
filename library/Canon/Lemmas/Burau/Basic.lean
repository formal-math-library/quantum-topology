import Canon.Lemmas.Braid.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Burau matrices with two parameters

For a commutative ring `R` and units `x`, `y` of `R`, the braid group on `n` strands acts on
`R^n` by letting the generator `σ i` act on the coordinates `i`, `i + 1` through the two-by-two
matrix with rows `(1 - x * y, x)` and `(y, 0)`. For `x = t`, `y = 1` these are the matrices of
the Burau representation, for `x = 1`, `y = t` their transposes; the two families are conjugate
by a diagonal matrix.

## Main definitions

* `Burau.blockFun`, `Burau.blockMat`: a two-by-two matrix acting on two neighbouring
  coordinates of `R^n`, as a function and as an `n`-by-`n` matrix.
* `Burau.block`: the two-by-two block with parameters `x`, `y`.
* `Burau.gen`: the matrix of a generator, as a unit.
* `Burau.rep`: the homomorphism from `Braid.BraidGroup n` to the invertible matrices.

## Main statements

* `Burau.blockMat_mul`, `Burau.blockMat_comm`, `Burau.blockMat_block_braid`: the relations.
* `Burau.blockMat_transpose`: transposing the block transposes the matrix.
* `Burau.rep_σ`: the value of `Burau.rep` on a generator.
* `Burau.braid_induction`: induction over braids through generators, inverses and products.
-/

namespace Burau

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The point `i` among `n` points, for the index `i` of a generator of the braid group. -/
def lo (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The point `i + 1` among `n` points, for the index `i` of a generator of the braid group. -/
def hi (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- The point `lo i` has the number `i`. -/
theorem lo_val (i : Fin (n - 1)) : (lo i).val = i.val := rfl

/-- The point `hi i` has the number `i + 1`. -/
theorem hi_val (i : Fin (n - 1)) : (hi i).val = i.val + 1 := rfl

/-- The two points moved by a generator are different. -/
theorem lo_ne_hi (i : Fin (n - 1)) : lo i ≠ hi i := by
  intro h
  have := congrArg Fin.val h
  simp [lo_val, hi_val] at this

/-- The two points moved by a generator are different. -/
theorem hi_ne_lo (i : Fin (n - 1)) : hi i ≠ lo i := (lo_ne_hi i).symm

/-- The vector obtained from `v` by letting the two-by-two matrix `M` act on the coordinates
`i` and `i + 1`; the other coordinates are unchanged. -/
def blockFun (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R) : Fin n → R :=
  fun k =>
    if k = lo i then M 0 0 * v (lo i) + M 0 1 * v (hi i)
    else if k = hi i then M 1 0 * v (lo i) + M 1 1 * v (hi i)
    else v k

/-- The coordinate `i` of `blockFun M i v`. -/
theorem blockFun_lo (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R) :
    blockFun M i v (lo i) = M 0 0 * v (lo i) + M 0 1 * v (hi i) := by
  simp [blockFun]

/-- The coordinate `i + 1` of `blockFun M i v`. -/
theorem blockFun_hi (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R) :
    blockFun M i v (hi i) = M 1 0 * v (lo i) + M 1 1 * v (hi i) := by
  simp [blockFun, hi_ne_lo]

/-- The coordinates other than `i` and `i + 1` of `blockFun M i v` are those of `v`. -/
theorem blockFun_of_ne (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R)
    {k : Fin n} (h1 : k ≠ lo i) (h2 : k ≠ hi i) : blockFun M i v k = v k := by
  simp [blockFun, h1, h2]

/-- The identity block acts as the identity. -/
theorem blockFun_one (i : Fin (n - 1)) (v : Fin n → R) : blockFun 1 i v = v := by
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp [blockFun_lo]
  · by_cases h2 : k = hi i
    · subst h2
      simp [blockFun_hi]
    · rw [blockFun_of_ne _ _ _ h1 h2]

/-- The product of two blocks in the same position acts as the composition. -/
theorem blockFun_mul (M N : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R) :
    blockFun (M * N) i v = blockFun M i (blockFun N i v) := by
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp only [blockFun_lo, blockFun_hi, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · by_cases h2 : k = hi i
    · subst h2
      simp only [blockFun_lo, blockFun_hi, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · rw [blockFun_of_ne _ _ _ h1 h2, blockFun_of_ne _ _ _ h1 h2, blockFun_of_ne _ _ _ h1 h2]

/-- Blocks in positions that are at least two apart commute. -/
theorem blockFun_comm (M N : Matrix (Fin 2) (Fin 2) R) {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val) (v : Fin n → R) :
    blockFun M i (blockFun N j v) = blockFun N j (blockFun M i v) := by
  have e1 : lo i ≠ lo j := fun e => by have := congrArg Fin.val e; simp [lo_val] at this; omega
  have e2 : lo i ≠ hi j := fun e => by
    have := congrArg Fin.val e; simp [lo_val, hi_val] at this; omega
  have e3 : hi i ≠ lo j := fun e => by
    have := congrArg Fin.val e; simp [lo_val, hi_val] at this; omega
  have e4 : hi i ≠ hi j := fun e => by
    have := congrArg Fin.val e; simp [hi_val] at this; omega
  have a1 : ∀ w : Fin n → R, blockFun N j w (lo i) = w (lo i) := fun w =>
    blockFun_of_ne N j w e1 e2
  have a2 : ∀ w : Fin n → R, blockFun N j w (hi i) = w (hi i) := fun w =>
    blockFun_of_ne N j w e3 e4
  have a3 : ∀ w : Fin n → R, blockFun M i w (lo j) = w (lo j) := fun w =>
    blockFun_of_ne M i w e1.symm e3.symm
  have a4 : ∀ w : Fin n → R, blockFun M i w (hi j) = w (hi j) := fun w =>
    blockFun_of_ne M i w e2.symm e4.symm
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp only [blockFun_lo, a1, a2]
  · by_cases h2 : k = hi i
    · subst h2
      simp only [blockFun_hi, a1, a2]
    · rw [blockFun_of_ne M i _ h1 h2]
      by_cases h3 : k = lo j
      · subst h3
        simp only [blockFun_lo, a3, a4]
      · by_cases h4 : k = hi j
        · subst h4
          simp only [blockFun_hi, a3, a4]
        · rw [blockFun_of_ne N j _ h3 h4, blockFun_of_ne N j _ h3 h4, blockFun_of_ne M i _ h1 h2]

/-- The two-by-two Burau block with parameters `x` and `y`: the matrix with rows
`(1 - x * y, x)` and `(y, 0)`. -/
def block (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1 - x * y, x; y, 0]

/-- The upper left entry of the Burau block. -/
theorem block_apply_zero_zero (x y : R) : block x y 0 0 = 1 - x * y := rfl

/-- The upper right entry of the Burau block. -/
theorem block_apply_zero_one (x y : R) : block x y 0 1 = x := rfl

/-- The lower left entry of the Burau block. -/
theorem block_apply_one_zero (x y : R) : block x y 1 0 = y := rfl

/-- The lower right entry of the Burau block. -/
theorem block_apply_one_one (x y : R) : block x y 1 1 = 0 := rfl

/-- Transposing the Burau block exchanges its two parameters. -/
theorem block_transpose (x y : R) : (block x y).transpose = block y x := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [block, mul_comm]

/-- The braid relation for the action of Burau blocks in neighbouring positions. -/
theorem blockFun_block_braid (x y : R) {i j : Fin (n - 1)} (h : i.val + 1 = j.val)
    (v : Fin n → R) :
    blockFun (block x y) i (blockFun (block x y) j (blockFun (block x y) i v)) =
      blockFun (block x y) j (blockFun (block x y) i (blockFun (block x y) j v)) := by
  have hlo : lo j = hi i := Fin.ext (by simp [lo_val, hi_val, h])
  have e1 : lo i ≠ hi j := fun e => by
    have := congrArg Fin.val e; simp [lo_val, hi_val] at this; omega
  have e2 : hi i ≠ hi j := fun e => by
    have := congrArg Fin.val e; simp [hi_val] at this; omega
  have e3 : lo i ≠ lo j := fun e => by
    have := congrArg Fin.val e; simp [lo_val] at this; omega
  have bj : ∀ w : Fin n → R, blockFun (block x y) j w (hi i) =
      block x y 0 0 * w (hi i) + block x y 0 1 * w (hi j) := fun w => by
    rw [← hlo, blockFun_lo]
  have dj : ∀ w : Fin n → R, blockFun (block x y) j w (hi j) =
      block x y 1 0 * w (hi i) + block x y 1 1 * w (hi j) := fun w => by
    rw [blockFun_hi, hlo]
  have ci : ∀ w : Fin n → R, blockFun (block x y) i w (hi j) = w (hi j) := fun w =>
    blockFun_of_ne _ i w e1.symm e2.symm
  have cj : ∀ w : Fin n → R, blockFun (block x y) j w (lo i) = w (lo i) := fun w =>
    blockFun_of_ne _ j w e3 e1
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp only [blockFun_lo, blockFun_hi, bj, ci, cj, block_apply_zero_zero,
      block_apply_zero_one, block_apply_one_zero, block_apply_one_one]
    ring
  · by_cases h2 : k = hi i
    · subst h2
      simp only [blockFun_lo, blockFun_hi, bj, dj, ci, cj, block_apply_zero_zero,
        block_apply_zero_one, block_apply_one_zero, block_apply_one_one]
      ring
    · by_cases h3 : k = hi j
      · subst h3
        simp only [blockFun_hi, bj, dj, ci, cj, block_apply_zero_zero,
          block_apply_zero_one, block_apply_one_zero, block_apply_one_one]
        ring
      · have h2' : k ≠ lo j := hlo ▸ h2
        simp only [blockFun_of_ne _ i _ h1 h2, blockFun_of_ne _ j _ h2' h3]

/-- The `n`-by-`n` matrix that is the two-by-two matrix `M` on the rows and columns `i`, `i + 1`
and the identity matrix on the other rows and columns. -/
def blockMat (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l =>
    if k = lo i then (if l = lo i then M 0 0 else if l = hi i then M 0 1 else 0)
    else if k = hi i then (if l = lo i then M 1 0 else if l = hi i then M 1 1 else 0)
    else if k = l then 1 else 0

/-- A sum against a function that vanishes outside two different points. -/
theorem sum_two_points {a b : Fin n} (hab : a ≠ b) (p q : R) (v : Fin n → R) :
    ∑ l, (if l = a then p else if l = b then q else 0) * v l = p * v a + q * v b := by
  have : ∀ l, (if l = a then p else if l = b then q else 0) * v l =
      (if l = a then p * v l else 0) + (if l = b then q * v l else 0) := by
    intro l
    by_cases h1 : l = a
    · subst h1
      simp [hab]
    · by_cases h2 : l = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Multiplying a vector by `blockMat M i` is `blockFun M i`. -/
theorem blockMat_mulVec (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) (v : Fin n → R) :
    (blockMat M i).mulVec v = blockFun M i v := by
  funext k
  simp only [Matrix.mulVec, dotProduct, blockMat, Matrix.of_apply, blockFun]
  by_cases h1 : k = lo i
  · simp only [h1, if_true]
    exact sum_two_points (lo_ne_hi i) _ _ v
  · by_cases h2 : k = hi i
    · simp only [h2, hi_ne_lo, if_true, if_false]
      exact sum_two_points (lo_ne_hi i) _ _ v
    · simp only [h1, h2, if_false]
      simp

/-- Two matrices that act in the same way on all vectors are equal. -/
theorem ext_mulVec {A B : Matrix (Fin n) (Fin n) R}
    (h : ∀ v : Fin n → R, A.mulVec v = B.mulVec v) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h]

/-- The identity block gives the identity matrix. -/
theorem blockMat_one (i : Fin (n - 1)) : blockMat (1 : Matrix (Fin 2) (Fin 2) R) i = 1 := by
  apply ext_mulVec
  intro v
  rw [blockMat_mulVec, blockFun_one, Matrix.one_mulVec]

/-- The block matrix of a product is the product of the block matrices. -/
theorem blockMat_mul (M N : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) :
    blockMat (M * N) i = blockMat M i * blockMat N i := by
  apply ext_mulVec
  intro v
  rw [blockMat_mulVec, blockFun_mul, ← Matrix.mulVec_mulVec, blockMat_mulVec, blockMat_mulVec]

/-- Block matrices in positions that are at least two apart commute. -/
theorem blockMat_comm (M N : Matrix (Fin 2) (Fin 2) R) {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val) : blockMat M i * blockMat N j = blockMat N j * blockMat M i := by
  apply ext_mulVec
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, blockMat_mulVec, blockMat_mulVec,
    blockMat_mulVec, blockMat_mulVec, blockFun_comm M N h]

/-- The braid relation for the matrices of Burau blocks in neighbouring positions. -/
theorem blockMat_block_braid (x y : R) {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    blockMat (block x y) i * blockMat (block x y) j * blockMat (block x y) i =
      blockMat (block x y) j * blockMat (block x y) i * blockMat (block x y) j := by
  apply ext_mulVec
  intro v
  simp only [← Matrix.mulVec_mulVec, blockMat_mulVec]
  exact blockFun_block_braid x y h v

/-- Transposing the two-by-two block transposes the block matrix. -/
theorem blockMat_transpose (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) :
    (blockMat M i).transpose = blockMat M.transpose i := by
  ext k l
  simp only [Matrix.transpose_apply, blockMat, Matrix.of_apply]
  by_cases hk1 : k = lo i <;> by_cases hk2 : k = hi i <;> by_cases hl1 : l = lo i <;>
    by_cases hl2 : l = hi i <;> simp_all [hi_ne_lo, eq_comm]

/-- The inverse of the two-by-two Burau block with parameters two units `x`, `y`: the matrix
with rows `(0, y⁻¹)` and `(x⁻¹, 1 - x⁻¹ * y⁻¹)`. -/
def blockInv (x y : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![0, ((y⁻¹ : Rˣ) : R); ((x⁻¹ : Rˣ) : R), 1 - ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)]

/-- The Burau block times its inverse is the identity. -/
theorem block_mul_blockInv (x y : Rˣ) : block (x : R) (y : R) * blockInv x y = 1 := by
  have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  have hy : (y : R) * ((y⁻¹ : Rˣ) : R) = 1 := Units.mul_inv y
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [block, blockInv, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  linear_combination (-(x : R)) * hy + (-((y⁻¹ : Rˣ) : R)) * hx

/-- The inverse of the Burau block times the block is the identity. -/
theorem blockInv_mul_block (x y : Rˣ) : blockInv x y * block (x : R) (y : R) = 1 := by
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have hy : ((y⁻¹ : Rˣ) : R) * (y : R) = 1 := Units.inv_mul y
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [block, blockInv, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  linear_combination (-(y : R)) * hx + (-((x⁻¹ : Rˣ) : R)) * hy

/-- The two-by-two Burau block with parameters two units `x`, `y`, as an invertible matrix. -/
def blockUnit (x y : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨block (x : R) (y : R), blockInv x y, block_mul_blockInv x y, blockInv_mul_block x y⟩

/-- Putting a two-by-two matrix in position `i`, as a homomorphism of monoids. -/
def blockHom (i : Fin (n - 1)) : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin n) (Fin n) R where
  toFun M := blockMat M i
  map_one' := blockMat_one i
  map_mul' M N := blockMat_mul M N i

/-- The Burau matrix of the generator `σ i`, as an invertible matrix: the Burau block in
position `i`. -/
def gen (x y : Rˣ) (i : Fin (n - 1)) : (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.map (blockHom i) (blockUnit x y)

/-- The matrix of `gen x y i` is the Burau block in position `i`. -/
theorem gen_val (x y : Rˣ) (i : Fin (n - 1)) :
    ((gen x y i : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      blockMat (block (x : R) (y : R)) i := rfl

/-- The matrix of the inverse of `gen x y i` is the inverse Burau block in position `i`. -/
theorem gen_inv_val (x y : Rˣ) (i : Fin (n - 1)) :
    (((gen x y i)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      blockMat (blockInv x y) i := rfl

/-- Burau matrices of generators that are at least two apart commute. -/
theorem gen_comm (x y : Rˣ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (gen x y i : (Matrix (Fin n) (Fin n) R)ˣ) * gen x y j = gen x y j * gen x y i := by
  apply Units.ext
  simp only [Units.val_mul, gen_val]
  exact blockMat_comm _ _ h

/-- Burau matrices of neighbouring generators satisfy the braid relation. -/
theorem gen_braid (x y : Rˣ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (gen x y i : (Matrix (Fin n) (Fin n) R)ˣ) * gen x y j * gen x y i =
      gen x y j * gen x y i * gen x y j := by
  apply Units.ext
  simp only [Units.val_mul, gen_val]
  exact blockMat_block_braid _ _ h

/-- The Burau matrices of a braid on `n` strands, for units `x`, `y` of a commutative ring `R`:
the homomorphism from the braid group to the invertible `n`-by-`n` matrices that sends the
generator `σ i` to the Burau block with parameters `x`, `y` in position `i`. -/
def rep (x y : Rˣ) (n : ℕ) : Braid.BraidGroup n →* (Matrix (Fin n) (Fin n) R)ˣ :=
  Braid.BraidGroup.lift (gen x y) (gen_comm x y) (gen_braid x y)

/-- The Burau matrix of a generator. -/
theorem rep_σ (x y : Rˣ) (i : Fin (n - 1)) : rep x y n (Braid.BraidGroup.σ i) = gen x y i :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- Induction over braids: a property of braids that holds for the trivial braid and for the
generators, and is kept by inverses and products, holds for all braids. -/
theorem braid_induction {P : Braid.BraidGroup n → Prop} (one : P 1)
    (σ : ∀ i : Fin (n - 1), P (Braid.BraidGroup.σ i))
    (inv : ∀ β, P β → P β⁻¹) (mul : ∀ β γ, P β → P γ → P (β * γ))
    (β : Braid.BraidGroup n) : P β := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact σ i
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy
  | inv x _ hx => exact inv x hx

end Burau
