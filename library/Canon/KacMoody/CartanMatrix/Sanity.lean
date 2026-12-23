/-
Tests for Cartan matrices in the sense of Kac–Moody theory.
-/
import Canon.KacMoody.CartanMatrix
import Canon.QuantumGroup.CartanDatum
import Canon.LinearAlgebra.Matrix.CartanMatrix
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for `KacMoody.IsCartanMatrix`

* Examples: the Cartan matrix of every Cartan datum (the symmetrizable case), the matrix
  `2 (i · j) / (i · i)` of a symmetric pairing, Mathlib's matrices
  of types `A_n` and `G₂`, the matrix of affine type `A₁`, and a matrix of rank three that has
  no symmetrizer.
* Matrices that are not Cartan matrices: a zero entry opposite a nonzero one, a positive entry
  off the diagonal, a diagonal entry other than `2`.
* Agreement with the predicate `Matrix.IsCartanMatrix` of linear algebra.
* Consequences: the entries off the diagonal are negative in symmetric positions, the transpose
  and every principal submatrix of a Cartan matrix are Cartan matrices, and a matrix with a
  symmetrizer is a Cartan matrix as soon as the first two conditions hold.
-/

namespace KacMoody

namespace IsCartanMatrix

variable {I : Type*}

/-- The Cartan matrix of a Cartan datum is a Cartan matrix: with positive symmetrizers `d i` and
`d i * a i j = d j * a j i`, an entry vanishes exactly when the symmetric one does. -/
theorem of_cartanDatum (C : QuantumGroup.CartanDatum I) : IsCartanMatrix C.cartan where
  diag := C.cartan_diag
  nonpos := C.cartan_nonpos
  zero_iff i j := by
    have hi : (C.d i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (C.d_pos i).ne'
    have hj : (C.d j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (C.d_pos j).ne'
    have h := C.symm i j
    constructor
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hj
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hi

/-- A matrix with `a i i = 2`, nonpositive entries off the diagonal and positive symmetrizers
is a Cartan matrix: the third condition follows from the symmetrizers. -/
theorem of_symmetrizer (a : Matrix I I ℤ) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (h2 : ∀ i, a i i = 2) (hneg : ∀ i j, i ≠ j → a i j ≤ 0)
    (hs : ∀ i j, (d i : ℤ) * a i j = (d j : ℤ) * a j i) : IsCartanMatrix a :=
  of_cartanDatum ⟨a, d, h2, hneg, hd, hs⟩

/-- The matrix `a i j = 2 (i · j) / (i · i)` of a symmetric integer pairing with `i · i > 0` is a
Cartan matrix as soon as its entries off the diagonal are nonpositive: this is the Cartan matrix
of a Cartan datum given by its pairing. -/
theorem of_pairing (b : I → I → ℤ) (hs : ∀ i j, b i j = b j i) (hpos : ∀ i, 0 < b i i)
    (a : Matrix I I ℤ) (ha : ∀ i j, 2 * b i j = b i i * a i j)
    (hneg : ∀ i j, i ≠ j → a i j ≤ 0) : IsCartanMatrix a where
  diag i := by
    have h := ha i i
    have h0 := (hpos i).ne'
    exact (mul_left_cancel₀ h0 (by rw [← h, mul_comm])).symm
  nonpos := hneg
  zero_iff i j := by
    have key : ∀ i j, a i j = 0 ↔ b i j = 0 := by
      intro i j
      have h := ha i j
      have h0 := (hpos i).ne'
      constructor
      · intro h1
        rw [h1, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left two_ne_zero
      · intro h1
        rw [h1, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left h0
    rw [key i j, key j i, hs i j]

/-- Mathlib's Cartan matrix of type `A_n` is a Cartan matrix. -/
theorem cartanMatrix_A (n : ℕ) : IsCartanMatrix (CartanMatrix.A n) where
  diag i := congrFun (CartanMatrix.A_diag n) i
  nonpos := CartanMatrix.A_apply_le_zero_of_ne n
  zero_iff i j := by rw [(CartanMatrix.A_isSymm n).apply i j]

/-- Mathlib's Cartan matrix of type `G₂`, of rows `(2, -3)` and `(-1, 2)`, is a Cartan matrix. -/
theorem cartanMatrix_G₂ : IsCartanMatrix CartanMatrix.G₂ where
  diag := by decide
  nonpos := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  zero_iff := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- The matrix of affine type `A₁`, of rows `(2, -2)` and `(-2, 2)`, is a Cartan matrix. -/
theorem affine_A_one : IsCartanMatrix (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) where
  diag := by decide
  nonpos := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  zero_iff := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- The matrix of rows `(2, -1, -2)`, `(-2, 2, -1)`, `(-1, -2, 2)` is a Cartan matrix. -/
theorem cyclic :
    IsCartanMatrix (!![2, -1, -2; -2, 2, -1; -1, -2, 2] : Matrix (Fin 3) (Fin 3) ℤ) where
  diag := by decide
  nonpos := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  zero_iff := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- The Cartan matrix of rows `(2, -1, -2)`, `(-2, 2, -1)`, `(-1, -2, 2)` has no symmetrizer:
it is not the Cartan matrix of a Cartan datum, so Cartan matrices are more general than Cartan
data. -/
theorem cyclic_ne_cartan (C : QuantumGroup.CartanDatum (Fin 3)) :
    C.cartan ≠ !![2, -1, -2; -2, 2, -1; -1, -2, 2] := by
  intro h
  have h01 := C.symm 0 1
  have h12 := C.symm 1 2
  have h20 := C.symm 2 0
  rw [h] at h01 h12 h20
  have h0 : (0 : ℤ) < C.d 0 := Int.natCast_pos.mpr (C.d_pos 0)
  simp [Matrix.of_apply] at h01 h12 h20
  linarith

/-- A zero entry opposite a nonzero entry: the matrix of rows `(2, -1)` and `(0, 2)` is not a
Cartan matrix. -/
theorem not_of_zero_opposite :
    ¬ IsCartanMatrix (!![2, -1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  absurd ((h.zero_iff 1 0).mp rfl) (by decide)

/-- A positive entry off the diagonal: the matrix of rows `(2, 1)` and `(1, 2)` is not a Cartan
matrix. -/
theorem not_of_pos : ¬ IsCartanMatrix (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  absurd (h.nonpos 0 1 (by decide)) (by decide)

/-- A diagonal entry other than `2`: the identity matrix of size one is not a Cartan matrix. -/
theorem not_of_diag : ¬ IsCartanMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℤ) := fun h =>
  absurd (h.diag 0) (by decide)

/-- The zero matrix on a nonempty index set is not a Cartan matrix. -/
theorem not_zero [Nonempty I] : ¬ IsCartanMatrix (0 : Matrix I I ℤ) := fun h =>
  absurd (h.diag (Classical.arbitrary I)) (by simp)

/-- In a Cartan matrix the entries off the diagonal are negative in symmetric positions. -/
theorem neg_iff {a : Matrix I I ℤ} (h : IsCartanMatrix a) {i j : I} (hij : i ≠ j) :
    a i j < 0 ↔ a j i < 0 := by
  have h1 := h.nonpos i j hij
  have h2 := h.nonpos j i hij.symm
  have h3 := h.zero_iff i j
  constructor
  · intro h4
    exact lt_of_le_of_ne h2 fun h5 => h4.ne (h3.mpr h5)
  · intro h4
    exact lt_of_le_of_ne h1 fun h5 => h4.ne (h3.mp h5)

/-- A matrix is a Cartan matrix in the sense of Kac–Moody theory exactly when it is one in the
sense of `Matrix.IsCartanMatrix`: the two predicates are the same notion. -/
theorem iff_matrix_isCartanMatrix (a : Matrix I I ℤ) :
    IsCartanMatrix a ↔ Matrix.IsCartanMatrix a :=
  ⟨fun h => ⟨h.diag, h.nonpos, h.zero_iff⟩, fun h => ⟨h.diag, h.nonpos, h.eq_zero_iff⟩⟩

/-- The transpose of a Cartan matrix is a Cartan matrix. -/
theorem transpose {a : Matrix I I ℤ} (h : IsCartanMatrix a) : IsCartanMatrix a.transpose where
  diag := h.diag
  nonpos i j hij := h.nonpos j i hij.symm
  zero_iff i j := h.zero_iff j i

/-- The principal submatrix of a Cartan matrix on a subset of the index set, and more generally
its pull-back along an injective map of index sets, is a Cartan matrix. -/
theorem submatrix {J : Type*} {a : Matrix I I ℤ} (h : IsCartanMatrix a) (f : J → I)
    (hf : Function.Injective f) : IsCartanMatrix (a.submatrix f f) where
  diag j := h.diag (f j)
  nonpos i j hij := h.nonpos (f i) (f j) (hf.ne hij)
  zero_iff i j := h.zero_iff (f i) (f j)

/-- A Cartan matrix of size one is the matrix `(2)`. -/
theorem eq_of_fin_one {a : Matrix (Fin 1) (Fin 1) ℤ} (h : IsCartanMatrix a) : a = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  exact h.diag 0

end IsCartanMatrix

end KacMoody
