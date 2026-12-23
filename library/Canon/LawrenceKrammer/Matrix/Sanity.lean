import Canon.LawrenceKrammer.Matrix
import Canon.Lemmas.LawrenceKrammer.Action
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Lawrence–Krammer matrices

* The index set has `n (n - 1) / 2` elements.
* At `q = 3`, `t = 5`: the braid relation for three strands; for four strands the commutation
  of the first and the third generator and both braid relations.
* Values: the `1 × 1` matrix for two strands and the two `3 × 3` matrices for three strands over
  an arbitrary ring, and the three `6 × 6` matrices for four strands at `q = 3`, `t = 5`, where
  all six cases of the formula occur.
* The ring of the source: over the Laurent polynomials in `q` and `t` with integer coefficients
  the matrices for three strands have the entries of the formula, as combinations of monomials.
* The formula of the source on basis vectors, case by case, for every number of strands, and
  its support: the image of `v_{j,k}` under the generator `i` lies in the span of the `v_{a,b}`
  with `a`, `b` among `i`, `i + 1`, `j`, `k`.
* Three strands, over an arbitrary ring: the braid relation, the cubic relation
  `(σ - 1)(σ + q)(σ + t q²) = 0`, the determinant `t q³`, and the full twist, which is the
  scalar `q⁶ t²`.
* The full twist for two strands, the scalar `q⁴ t²`, and for four strands at `q = 3`, `t = 5`,
  the scalar `q⁸ t²`: with three strands, the values `q^{2n} t²` of the source for `n = 2, 3, 4`.
* At `q = 1`, `t = -1` the matrices for three strands are permutation matrices.
* Failures: at `t = 0` the matrix for two strands is zero; with the sign `+ (q² - q) t` in the
  case `i = k - 1 ≠ j` the braid relation fails for three strands, the two sides having the
  coefficients `-t q² (q² - q)` and `t q² (q² - q)` of `v_{1,2}` in the image of `v_{1,3}`.
* Every number of strands, over an arbitrary ring: the commutation of generators that are not
  neighbours, the braid relation, the cubic relation, and the full twist
  `(σ_{n-1} ⋯ σ_1)^n`, which is the scalar `q^{2n} t²`. These rest on
  `Canon.Lemmas.LawrenceKrammer.Action`, which proves them for all matrices with the columns of
  the formula. Over a field with `q` and `t` non-zero each matrix has rank `n (n - 1) / 2`.
-/

namespace LawrenceKrammer.MatrixSanity

open Matrix

variable {R : Type*} [CommRing R]

/-! ### The index set -/

/-- There are `n (n - 1) / 2` basis vectors. -/
theorem card_index (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
    Nat.choose_two_right]

/-- The three pairs `(0,1), (0,2), (1,2)` indexing the matrices for three strands. -/
def pairs3 : Fin 3 → {p : Fin 3 × Fin 3 // p.1 < p.2} :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]

/-- The six pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` indexing the matrices for four
strands. -/
def pairs4 : Fin 6 → {p : Fin 4 × Fin 4 // p.1 < p.2} :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩,
    ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

/-- The list `pairs3` enumerates the index set for three strands. -/
theorem pairs3_bijective : Function.Bijective pairs3 := by
  decide

/-- The list `pairs4` enumerates the index set for four strands. -/
theorem pairs4_bijective : Function.Bijective pairs4 := by
  decide

/-! ### Relations at `q = 3`, `t = 5` -/

/-- Three strands at `q = 3`, `t = 5`: the braid relation. -/
theorem braid_three_int :
    genMatrix (3 : ℤ) 5 3 0 * genMatrix (3 : ℤ) 5 3 1 * genMatrix (3 : ℤ) 5 3 0 =
      genMatrix (3 : ℤ) 5 3 1 * genMatrix (3 : ℤ) 5 3 0 * genMatrix (3 : ℤ) 5 3 1 := by
  decide

/-- Four strands at `q = 3`, `t = 5`: the first and the third generator commute. -/
theorem comm_four_int :
    genMatrix (3 : ℤ) 5 4 0 * genMatrix (3 : ℤ) 5 4 2 =
      genMatrix (3 : ℤ) 5 4 2 * genMatrix (3 : ℤ) 5 4 0 := by
  decide

/-- Four strands at `q = 3`, `t = 5`: the braid relation of the first two generators. -/
theorem braid_four_int_zero :
    genMatrix (3 : ℤ) 5 4 0 * genMatrix (3 : ℤ) 5 4 1 * genMatrix (3 : ℤ) 5 4 0 =
      genMatrix (3 : ℤ) 5 4 1 * genMatrix (3 : ℤ) 5 4 0 * genMatrix (3 : ℤ) 5 4 1 := by
  decide

/-- Four strands at `q = 3`, `t = 5`: the braid relation of the last two generators. -/
theorem braid_four_int_one :
    genMatrix (3 : ℤ) 5 4 1 * genMatrix (3 : ℤ) 5 4 2 * genMatrix (3 : ℤ) 5 4 1 =
      genMatrix (3 : ℤ) 5 4 2 * genMatrix (3 : ℤ) 5 4 1 * genMatrix (3 : ℤ) 5 4 2 := by
  decide

/-! ### Values -/

/-- Two strands: the only entry of the matrix of the generator is `-t q²`. -/
theorem genMatrix_two (q t : R) (a b : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    genMatrix q t 2 0 a b = -(t * q ^ 2) := by
  obtain ⟨⟨a1, a2⟩, ha⟩ := a
  obtain ⟨⟨b1, b2⟩, hb⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    first
    | exact absurd ha (by decide)
    | exact absurd hb (by decide)
    | simp [genMatrix, coeff]

/-- Three strands, first generator, in the basis `v_{1,2}, v_{1,3}, v_{2,3}` of the source:
`σ_1 v_{1,2} = -t q² v_{1,2}`, `σ_1 v_{1,3} = v_{2,3}`,
`σ_1 v_{2,3} = q v_{1,3} + (q² - q) v_{1,2} + (1 - q) v_{2,3}`. -/
theorem genMatrix_three_zero (q t : R) :
    (genMatrix q t 3 0).submatrix pairs3 pairs3 =
      !![-(t * q ^ 2), 0, q ^ 2 - q; 0, 0, q; 0, 1, 1 - q] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genMatrix, coeff, pairs3]

/-- Three strands, second generator: `σ_2 v_{1,2} = v_{1,3}`,
`σ_2 v_{1,3} = q v_{1,2} + (1 - q) v_{1,3} - (q² - q) t v_{2,3}`, `σ_2 v_{2,3} = -t q² v_{2,3}`. -/
theorem genMatrix_three_one (q t : R) :
    (genMatrix q t 3 1).submatrix pairs3 pairs3 =
      !![0, q, 0; 1, 1 - q, 0; 0, -((q ^ 2 - q) * t), -(t * q ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genMatrix, coeff, pairs3]

/-- Three strands at `q = 3`, `t = 5`. -/
theorem genMatrix_three_int :
    (genMatrix (3 : ℤ) 5 3 0).submatrix pairs3 pairs3 = !![-45, 0, 6; 0, 0, 3; 0, 1, -2] ∧
      (genMatrix (3 : ℤ) 5 3 1).submatrix pairs3 pairs3 = !![0, 3, 0; 1, -2, 0; 0, -30, -45] := by
  decide

/-- Four strands, first generator, at `q = 3`, `t = 5`. -/
theorem genMatrix_four_zero :
    (genMatrix (3 : ℤ) 5 4 0).submatrix pairs4 pairs4 =
      !![-45, 0, 0, 6, 6, 0; 0, 0, 0, 3, 0, 0; 0, 0, 0, 0, 3, 0; 0, 1, 0, -2, 0, 0;
        0, 0, 1, 0, -2, 0; 0, 0, 0, 0, 0, 1] := by
  decide

/-- Four strands, second generator, at `q = 3`, `t = 5`. -/
theorem genMatrix_four_one :
    (genMatrix (3 : ℤ) 5 4 1).submatrix pairs4 pairs4 =
      !![0, 3, 0, 0, 0, 0; 1, -2, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, -30, 0, -45, 0, 6;
        0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 1, -2] := by
  decide

/-- Four strands, third generator, at `q = 3`, `t = 5`. -/
theorem genMatrix_four_two :
    (genMatrix (3 : ℤ) 5 4 2).submatrix pairs4 pairs4 =
      !![1, 0, 0, 0, 0, 0; 0, 0, 3, 0, 0, 0; 0, 1, -2, 0, 0, 0; 0, 0, 0, 0, 3, 0;
        0, 0, 0, 1, -2, 0; 0, 0, -30, 0, -30, -45] := by
  decide

/-- Over the ring `ℤ[q^{±1}, t^{±1}]` of the source, here the group ring of `ℤ × ℤ` over `ℤ` with
`q` and `t` the monomials of exponents `(1, 0)` and `(0, 1)`, the matrices for three strands
have the entries of the formula, written in monomials `q^a t^b` of exponent `(a, b)`:
`-t q²` is minus the monomial of exponent `(2, 1)`, and `-(q² - q) t` is the difference of the
monomials of exponents `(1, 1)` and `(2, 1)`. -/
theorem genMatrix_three_laurent :
    (genMatrix (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ))
        (AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : ℤ)) 3 0).submatrix pairs3 pairs3 =
      !![-AddMonoidAlgebra.single ((2, 1) : ℤ × ℤ) (1 : ℤ), 0,
          AddMonoidAlgebra.single ((2, 0) : ℤ × ℤ) (1 : ℤ) - AddMonoidAlgebra.single (1, 0) 1;
        0, 0, AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ);
        0, 1, 1 - AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ)] ∧
    (genMatrix (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ))
        (AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : ℤ)) 3 1).submatrix pairs3 pairs3 =
      !![0, AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ), 0;
        1, 1 - AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ), 0;
        0, AddMonoidAlgebra.single ((1, 1) : ℤ × ℤ) (1 : ℤ) - AddMonoidAlgebra.single (2, 1) 1,
          -AddMonoidAlgebra.single ((2, 1) : ℤ × ℤ) (1 : ℤ)] := by
  rw [genMatrix_three_zero, genMatrix_three_one]
  have h2 : (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ)) ^ 2 =
      AddMonoidAlgebra.single ((2, 0) : ℤ × ℤ) (1 : ℤ) := by
    rw [AddMonoidAlgebra.single_pow]
    simp
  have h21 : AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : ℤ) *
      AddMonoidAlgebra.single ((2, 0) : ℤ × ℤ) (1 : ℤ) =
      AddMonoidAlgebra.single ((2, 1) : ℤ × ℤ) (1 : ℤ) := by
    rw [AddMonoidAlgebra.single_mul_single]
    simp
  have h11 : AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : ℤ) *
      AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : ℤ) =
      AddMonoidAlgebra.single ((1, 1) : ℤ × ℤ) (1 : ℤ) := by
    rw [AddMonoidAlgebra.single_mul_single]
    simp
  have h21' : AddMonoidAlgebra.single ((2, 0) : ℤ × ℤ) (1 : ℤ) *
      AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : ℤ) =
      AddMonoidAlgebra.single ((2, 1) : ℤ × ℤ) (1 : ℤ) := by
    rw [AddMonoidAlgebra.single_mul_single]
    simp
  rw [h2, h21, sub_mul, h11, h21', neg_sub]
  exact ⟨rfl, rfl⟩

/-! ### The formula on basis vectors -/

/-- The basis vector `v_{j,k}`, for `j < k < n`. -/
def basisVec (n j k : ℕ) (hjk : j < k) (hk : k < n) : {p : Fin n × Fin n // p.1 < p.2} → R :=
  Pi.single ⟨(⟨j, hjk.trans hk⟩, ⟨k, hk⟩), hjk⟩ 1

/-- The coordinates of a basis vector. -/
theorem basisVec_apply (n j k : ℕ) (hjk : j < k) (hk : k < n)
    (β : {p : Fin n × Fin n // p.1 < p.2}) :
    basisVec (R := R) n j k hjk hk β = if (j, k) = ((β.1.1 : ℕ), (β.1.2 : ℕ)) then 1 else 0 := by
  unfold basisVec
  rw [Pi.single_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro rfl
    rfl
  · intro h
    have h' := (Prod.mk.injEq _ _ _ _).mp h
    exact Subtype.ext (Prod.ext (Fin.ext h'.1.symm) (Fin.ext h'.2.symm))

/-- The image of a basis vector is the corresponding column of the matrix. -/
theorem mulVec_basisVec (q t : R) {n i : ℕ} (hi : i < n - 1) (j k : ℕ) (hjk : j < k)
    (hk : k < n) (β : {p : Fin n × Fin n // p.1 < p.2}) :
    (genMatrix q t n ⟨i, hi⟩ *ᵥ basisVec n j k hjk hk) β = coeff q t i j k β.1.1 β.1.2 := by
  unfold basisVec
  rw [Matrix.mulVec_single_one]
  rfl

/-- The matrix of the generator `i` fixes `v_{j,k}` when `i ∉ {j - 1, j, k - 1, k}`, for every
number of strands. -/
theorem mulVec_basisVec_far (q t : R) {n i j k : ℕ} (hi : i + 1 < n) (hjk : j < k) (hk : k < n)
    (h : i + 1 ≠ j ∧ i ≠ j ∧ i + 1 ≠ k ∧ i ≠ k) :
    genMatrix q t n ⟨i, by omega⟩ *ᵥ basisVec n j k hjk hk = basisVec n j k hjk hk := by
  funext β
  rw [mulVec_basisVec, basisVec_apply, coeff, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The case `i = j - 1`: `σ_i v_{j,k} = q v_{i,k} + (q² - q) v_{i,j} + (1 - q) v_{j,k}`, for
every number of strands. -/
theorem mulVec_basisVec_pred_left (q t : R) {n i j k : ℕ} (hjk : j < k) (hk : k < n)
    (h : i + 1 = j) :
    genMatrix q t n ⟨i, by omega⟩ *ᵥ basisVec n j k hjk hk =
      q • basisVec n i k (by omega) hk + (q ^ 2 - q) • basisVec n i j (by omega) (by omega) +
        (1 - q) • basisVec n j k hjk hk := by
  funext β
  simp only [mulVec_basisVec, Pi.add_apply, Pi.smul_apply, basisVec_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, coeff]
  rw [if_pos h]

/-- The case `i = j ≠ k - 1`: `σ_i v_{j,k} = v_{j+1,k}`, for every number of strands. -/
theorem mulVec_basisVec_left (q t : R) {n i j k : ℕ} (hk : k < n) (h : i = j)
    (h' : i + 1 < k) :
    genMatrix q t n ⟨i, by omega⟩ *ᵥ basisVec n j k (by omega) hk =
      basisVec n (j + 1) k (by omega) hk := by
  funext β
  rw [mulVec_basisVec, basisVec_apply, coeff, if_neg (by omega), if_pos ⟨h, by omega⟩]

/-- The case `i = k - 1 ≠ j`: `σ_i v_{j,k} = q v_{j,i} + (1 - q) v_{j,k} - (q² - q) t v_{i,k}`,
for every number of strands. -/
theorem mulVec_basisVec_pred_right (q t : R) {n i j k : ℕ} (hk : k < n) (h : i + 1 = k)
    (h' : j < i) :
    genMatrix q t n ⟨i, by omega⟩ *ᵥ basisVec n j k (by omega) hk =
      q • basisVec n j i h' (by omega) + (1 - q) • basisVec n j k (by omega) hk -
        ((q ^ 2 - q) * t) • basisVec n i k (by omega) hk := by
  funext β
  simp only [mulVec_basisVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, basisVec_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, coeff]
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h, by omega⟩]

/-- The case `i = k`: `σ_i v_{j,k} = v_{j,k+1}`, for every number of strands. -/
theorem mulVec_basisVec_right (q t : R) {n i j k : ℕ} (hi : i + 1 < n) (hjk : j < k)
    (h : i = k) :
    genMatrix q t n ⟨i, by omega⟩ *ᵥ basisVec n j k hjk (by omega) =
      basisVec n j (k + 1) (by omega) (by omega) := by
  funext β
  rw [mulVec_basisVec, basisVec_apply, coeff, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h]

/-- The case `i = j = k - 1`: `σ_i v_{i,i+1} = -t q² v_{i,i+1}`, for every number of strands. -/
theorem mulVec_basisVec_self (q t : R) {n i : ℕ} (hi : i + 1 < n) :
    genMatrix q t n ⟨i, by omega⟩ *ᵥ basisVec n i (i + 1) (by omega) hi =
      (-(t * q ^ 2)) • basisVec n i (i + 1) (by omega) hi := by
  funext β
  simp only [mulVec_basisVec, Pi.smul_apply, basisVec_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, coeff]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨trivial, trivial⟩]

/-- The generator `i` sends the basis vector `v_{j,k}` into the span of the basis vectors
`v_{a,b}` with `a` and `b` among `i`, `i + 1`, `j`, `k` (Claim 4.2 of the source), for every
number of strands: an entry of its matrix that is not zero, in row `(a, b)` and column
`(j, k)`, has both `a` and `b` among these four numbers. -/
theorem genMatrix_apply_ne_zero (q t : R) {n : ℕ} (i : Fin (n - 1))
    (α β : {p : Fin n × Fin n // p.1 < p.2}) (h : genMatrix q t n i α β ≠ 0) :
    ((α.1.1 : ℕ) = i ∨ (α.1.1 : ℕ) = i + 1 ∨ α.1.1 = β.1.1 ∨ α.1.1 = β.1.2) ∧
      ((α.1.2 : ℕ) = i ∨ (α.1.2 : ℕ) = i + 1 ∨ α.1.2 = β.1.1 ∨ α.1.2 = β.1.2) := by
  simp only [Fin.ext_iff]
  by_contra hc
  apply h
  change coeff q t i β.1.1 β.1.2 α.1.1 α.1.2 = 0
  unfold coeff
  split_ifs <;> simp only [Prod.mk.injEq] at * <;> first | omega | simp

/-! ### Relations for three strands -/

omit [CommRing R] in
/-- Two matrices for three strands are equal when they agree along the list `pairs3`. -/
theorem eq_of_submatrix_three {M N : Matrix {p : Fin 3 × Fin 3 // p.1 < p.2}
    {p : Fin 3 × Fin 3 // p.1 < p.2} R}
    (h : M.submatrix pairs3 pairs3 = N.submatrix pairs3 pairs3) : M = N := by
  ext a b
  obtain ⟨i, rfl⟩ := pairs3_bijective.2 a
  obtain ⟨j, rfl⟩ := pairs3_bijective.2 b
  exact congrFun (congrFun h i) j

/-- Three strands: the braid relation `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2`, over every commutative
ring. -/
theorem braid_three (q t : R) :
    genMatrix q t 3 0 * genMatrix q t 3 1 * genMatrix q t 3 0 =
      genMatrix q t 3 1 * genMatrix q t 3 0 * genMatrix q t 3 1 := by
  apply eq_of_submatrix_three
  simp only [Matrix.submatrix_mul _ _ pairs3 pairs3 pairs3 pairs3_bijective, genMatrix_three_zero,
    genMatrix_three_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Three strands: each generator `σ` satisfies `(σ - 1)(σ + q)(σ + t q²) = 0`, so its
eigenvalues are `1`, `-q` and `-t q²`. -/
theorem cubic_three (q t : R) (i : Fin (3 - 1)) :
    (genMatrix q t 3 i - 1) * (genMatrix q t 3 i + q • (1 : Matrix _ _ R)) *
      (genMatrix q t 3 i + (t * q ^ 2) • (1 : Matrix _ _ R)) = 0 := by
  apply eq_of_submatrix_three
  have h1 : (1 : Matrix {p : Fin 3 × Fin 3 // p.1 < p.2} {p : Fin 3 × Fin 3 // p.1 < p.2}
      R).submatrix pairs3 pairs3 = 1 :=
    Matrix.submatrix_one _ pairs3_bijective.1
  have h0 : (0 : Matrix {p : Fin 3 × Fin 3 // p.1 < p.2} {p : Fin 3 × Fin 3 // p.1 < p.2}
      R).submatrix pairs3 pairs3 = 0 := rfl
  fin_cases i
  · simp only [Matrix.submatrix_mul _ _ pairs3 pairs3 pairs3 pairs3_bijective,
      Matrix.submatrix_add, Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, h1, h0]
    erw [genMatrix_three_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring
  · simp only [Matrix.submatrix_mul _ _ pairs3 pairs3 pairs3 pairs3_bijective,
      Matrix.submatrix_add, Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, h1, h0]
    erw [genMatrix_three_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

/-- Three strands: both matrices have determinant `t q³`, the product of the eigenvalues `1`,
`-q` and `-t q²`. -/
theorem det_three (q t : R) :
    ((genMatrix q t 3 0).submatrix pairs3 pairs3).det = t * q ^ 3 ∧
      ((genMatrix q t 3 1).submatrix pairs3 pairs3).det = t * q ^ 3 := by
  rw [genMatrix_three_zero, genMatrix_three_one]
  constructor <;> simp [Matrix.det_fin_three] <;> ring

/-- Three strands: the full twist `(σ_1 σ_2)³` acts by the scalar `q⁶ t²`. -/
theorem fullTwist_three (q t : R) :
    genMatrix q t 3 0 * genMatrix q t 3 1 * (genMatrix q t 3 0 * genMatrix q t 3 1) *
        (genMatrix q t 3 0 * genMatrix q t 3 1) = (q ^ 6 * t ^ 2) • (1 : Matrix _ _ R) := by
  apply eq_of_submatrix_three
  have h1 : (1 : Matrix {p : Fin 3 × Fin 3 // p.1 < p.2} {p : Fin 3 × Fin 3 // p.1 < p.2}
      R).submatrix pairs3 pairs3 = 1 :=
    Matrix.submatrix_one _ pairs3_bijective.1
  simp only [Matrix.submatrix_mul _ _ pairs3 pairs3 pairs3 pairs3_bijective, genMatrix_three_zero,
    genMatrix_three_one, Matrix.submatrix_smul, Pi.smul_apply, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### The full twist for two and four strands -/

/-- Two strands: the full twist `σ_1²` acts by the scalar `q⁴ t²`. -/
theorem fullTwist_two (q t : R) :
    genMatrix q t 2 0 * genMatrix q t 2 0 = (q ^ 4 * t ^ 2) • (1 : Matrix _ _ R) := by
  have hs : Subsingleton {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨by decide⟩
  ext a b
  obtain rfl := Subsingleton.elim a b
  simp only [Matrix.mul_apply, Fintype.sum_subsingleton _ a, genMatrix_two, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  ring

/-- Four strands at `q = 3`, `t = 5`: the full twist `(σ_1 σ_2 σ_3)⁴` acts by the scalar
`q⁸ t² = 164025`. With the values for two and three strands this is the scalar `q^{2n} t²` of
the source for `n = 2, 3, 4`. -/
theorem fullTwist_four_int :
    (genMatrix (3 : ℤ) 5 4 0 * genMatrix (3 : ℤ) 5 4 1 * genMatrix (3 : ℤ) 5 4 2) ^ 4 =
      (164025 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide

/-! ### The parameters `q = 1`, `t = -1` -/

/-- At `q = 1`, `t = -1` the matrices for three strands are the permutation matrices of the
action of the transpositions `(1 2)` and `(2 3)` on the pairs `{1,2}, {1,3}, {2,3}`. -/
theorem genMatrix_three_one_neg_one :
    (genMatrix (1 : R) (-1) 3 0).submatrix pairs3 pairs3 = !![1, 0, 0; 0, 0, 1; 0, 1, 0] ∧
      (genMatrix (1 : R) (-1) 3 1).submatrix pairs3 pairs3 = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
  rw [genMatrix_three_zero, genMatrix_three_one]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-! ### Failures -/

/-- At `t = 0` the matrix for two strands is zero, so the matrices are not invertible without
a condition on `t`. -/
theorem genMatrix_two_at_zero (q : R) : genMatrix q 0 2 0 = 0 := by
  ext a b
  rw [genMatrix_two]
  simp

/-- The matrix obtained from that of the second generator for three strands, in the basis
`v_{1,2}, v_{1,3}, v_{2,3}`, by changing the coefficient `-(q² - q) t` of the case
`i = k - 1 ≠ j` to `(q² - q) t`. -/
def plusSign (q t : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, q, 0; 1, 1 - q, 0; 0, (q ^ 2 - q) * t, -(t * q ^ 2)]

/-- With the sign `+ (q² - q) t` in the case `i = k - 1 ≠ j` the braid relation fails for three
strands at `q = 3`, `t = 5`, while it holds for the matrices of `genMatrix`. -/
theorem plusSign_not_braid :
    (genMatrix (3 : ℤ) 5 3 0).submatrix pairs3 pairs3 * plusSign 3 5 *
        (genMatrix (3 : ℤ) 5 3 0).submatrix pairs3 pairs3 ≠
      plusSign 3 5 * (genMatrix (3 : ℤ) 5 3 0).submatrix pairs3 pairs3 * plusSign 3 5 := by
  decide

/-- With the sign `+ (q² - q) t` the two sides of the braid relation for three strands send
`v_{1,3}` to vectors whose coefficients of `v_{1,2}` are `-t q² (q² - q)` and `t q² (q² - q)`,
over every commutative ring. -/
theorem plusSign_braid_coeff (q t : R) :
    ((genMatrix q t 3 0).submatrix pairs3 pairs3 * plusSign q t *
        (genMatrix q t 3 0).submatrix pairs3 pairs3) 0 1 = -(t * q ^ 2 * (q ^ 2 - q)) ∧
      (plusSign q t * (genMatrix q t 3 0).submatrix pairs3 pairs3 * plusSign q t) 0 1 =
        t * q ^ 2 * (q ^ 2 - q) := by
  rw [genMatrix_three_zero]
  constructor <;> simp [plusSign, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For the matrices of `genMatrix` both sides of the braid relation for three strands send
`v_{1,3}` to a vector whose coefficient of `v_{1,2}` is `-t q² (q² - q)`. -/
theorem braid_three_coeff (q t : R) :
    ((genMatrix q t 3 0 * genMatrix q t 3 1 * genMatrix q t 3 0).submatrix pairs3 pairs3) 0 1 =
        -(t * q ^ 2 * (q ^ 2 - q)) ∧
      ((genMatrix q t 3 1 * genMatrix q t 3 0 * genMatrix q t 3 1).submatrix pairs3 pairs3) 0 1 =
        -(t * q ^ 2 * (q ^ 2 - q)) := by
  simp only [Matrix.submatrix_mul _ _ pairs3 pairs3 pairs3 pairs3_bijective, genMatrix_three_zero,
    genMatrix_three_one]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### Relations and the full twist for every number of strands -/

/-- The coefficients of the formula are the values of the columns `LawrenceKrammer.column` of
`Canon.Lemmas.LawrenceKrammer.Action`, where the relations between matrices with these columns
are proved without the definition of the matrices. -/
theorem coeff_eq_column (q t : R) (i j k a b : ℕ) :
    coeff q t i j k a b = column q t i j k (a, b) := by
  unfold column coeff
  split_ifs <;> simp [*]

/-- Every number of strands: the matrices of generators that are not neighbours commute. -/
theorem comm (q t : R) {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    genMatrix q t n i * genMatrix q t n j = genMatrix q t n j * genMatrix q t n i :=
  mul_comm_of_column (by have := j.isLt; omega) h (fun _ _ => coeff_eq_column q t i _ _ _ _)
    fun _ _ => coeff_eq_column q t j _ _ _ _

/-- Every number of strands: the braid relation `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}`. -/
theorem braid (q t : R) {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    genMatrix q t n i * genMatrix q t n j * genMatrix q t n i =
      genMatrix q t n j * genMatrix q t n i * genMatrix q t n j :=
  braid_of_column (by have := j.isLt; omega) (fun _ _ => coeff_eq_column q t i _ _ _ _)
    (by rw [h]; exact fun _ _ => coeff_eq_column q t j _ _ _ _)

/-- Every number of strands: each generator `σ` satisfies `(σ - 1)(σ + q)(σ + t q²) = 0`. -/
theorem cubic (q t : R) {n : ℕ} (i : Fin (n - 1)) :
    (genMatrix q t n i - 1) * (genMatrix q t n i + q • (1 : Matrix _ _ R)) *
      (genMatrix q t n i + (t * q ^ 2) • (1 : Matrix _ _ R)) = 0 := by
  have h := cubic_of_column (n := n) (A := genMatrix q t n i) (by have := i.isLt; omega)
    fun _ _ => coeff_eq_column q t i _ _ _ _
  simp only [sub_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul]
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  module

/-- Every number of strands: the full twist `(σ_{n-1} ⋯ σ_1)^n`, the `n`-th power of the product
of the matrices of all generators in decreasing order, is the scalar matrix `q^{2n} t²`. -/
theorem fullTwist (q t : R) (n : ℕ) :
    (List.ofFn (genMatrix q t n)).reverse.prod ^ n = (q ^ (2 * n) * t ^ 2) • (1 : Matrix _ _ R) :=
  fullTwist_of_column fun i _ _ => coeff_eq_column q t i _ _ _ _

/-- Every number of strands, over a field, for non-zero `q` and `t`: the matrix `σ` of a
generator is invertible, with inverse `(t q³)⁻¹ (σ² + (q + t q² - 1) σ + (t q³ - q - t q²))`,
so its rank is the number `n (n - 1) / 2` of the basis vectors `v_{j,k}`. -/
theorem rank_genMatrix {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (n : ℕ)
    (i : Fin (n - 1)) : (genMatrix q t n i).rank = n * (n - 1) / 2 := by
  have h := cubic_of_column (n := n) (A := genMatrix q t n i) (by have := i.isLt; omega)
    fun _ _ => coeff_eq_column q t i _ _ _ _
  have hc : t * q ^ 3 ≠ 0 := mul_ne_zero ht (pow_ne_zero 3 hq)
  have hu : IsUnit (genMatrix q t n i) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse
      (B := (t * q ^ 3)⁻¹ • (genMatrix q t n i * genMatrix q t n i +
        (q + t * q ^ 2 - 1) • genMatrix q t n i +
        (t * q ^ 3 - q - t * q ^ 2) • (1 : Matrix _ _ K))) ?_)
    rw [Matrix.mul_smul, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      ← mul_assoc, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [Matrix.rank_of_isUnit _ hu, card_index]

end LawrenceKrammer.MatrixSanity
