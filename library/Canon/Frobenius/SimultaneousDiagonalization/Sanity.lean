import Canon.Frobenius.SimultaneousDiagonalization
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for simultaneous diagonalizations of the structure-constant matrices

A metric with a simultaneous diagonalization is the sum of the products of the entries of two
rows of the diagonalizing matrix, and it is symmetric, nondegenerate and invariant under
multiplication. The columns of the diagonalizing matrix are orthonormal for the inverse metric,
and a symmetric diagonalizing matrix has the matrix of the metric as its square. The
structure-constant matrices are the transposes of the matrices of the regular representation,
the multiplication by every element is conjugated to a diagonal matrix, the eigenvalues form
characters, and the algebra is reduced.

In the algebra of functions on a finite set with the dot product every basis has a simultaneous
diagonalization, computed for the basis of the idempotents and for the basis `(1, 1)`, `(0, 1)`
of the plane. On the algebra `ℂ` with the metric `-(x * y)` the diagonalizing matrix has the
entry `I` or `-I`. The algebra of dual numbers has no simultaneous diagonalization.
-/

namespace Module.Basis.SimultaneousDiagonalization

open Matrix

section General

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [CommRing H] [Algebra ℂ H]
  {φ : Module.Basis ι ℂ H} {g : LinearMap.BilinForm ℂ H}

/-- The metric at two basis vectors is the sum of the products of the entries of two rows of the
diagonalizing matrix. -/
theorem apply_basis (D : φ.SimultaneousDiagonalization g) (i j : ι) :
    g (φ i) (φ j) = ∑ n, D.S i n * D.S j n := by
  have h := congrFun (congrFun D.mul_transpose i) j
  rw [LinearMap.BilinForm.toMatrix_apply] at h
  rw [← h, Matrix.mul_apply]
  rfl

/-- A metric with a simultaneous diagonalization is symmetric. -/
theorem apply_comm (D : φ.SimultaneousDiagonalization g) (a b : H) : g a b = g b a := by
  have h : g = LinearMap.flip g := by
    refine φ.ext fun i => φ.ext fun j => ?_
    rw [LinearMap.flip_apply, D.apply_basis, D.apply_basis]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [← LinearMap.flip_apply g b a, ← h]

/-- A metric with a simultaneous diagonalization is nondegenerate. -/
theorem nondegenerate (D : φ.SimultaneousDiagonalization g) : g.Nondegenerate := by
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero φ).2 ?_
  rw [← D.mul_transpose, det_mul, det_transpose]
  exact mul_ne_zero D.isUnit_det.ne_zero D.isUnit_det.ne_zero

/-- The structure-constant matrix `C j` is the transpose of the matrix of the multiplication by
`φ j` in the regular representation, and it is conjugated by `S` to the diagonal matrix of the
eigenvalues. -/
theorem leftMulMatrix_transpose (D : φ.SimultaneousDiagonalization g) (j : ι) :
    (Algebra.leftMulMatrix φ (φ j))ᵀ = D.S * diagonal (fun n => D.eigenvalue n j) * D.S⁻¹ := by
  ext i k
  rw [transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, D.repr_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.mul_diagonal]

/-- The multiplication by any element of `H` is conjugated by `S` to a diagonal matrix. -/
theorem conj_leftMulMatrix (D : φ.SimultaneousDiagonalization g) (a : H) :
    D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S =
      diagonal fun n => ∑ j, φ.repr a j * D.eigenvalue n j := by
  have hS : D.S⁻¹ * D.S = 1 := Matrix.nonsing_inv_mul _ D.isUnit_det
  have hj : ∀ j, D.S⁻¹ * (Algebra.leftMulMatrix φ (φ j))ᵀ * D.S =
      diagonal fun n => D.eigenvalue n j := by
    intro j
    rw [D.leftMulMatrix_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, Matrix.one_mul,
      Matrix.mul_assoc, hS, Matrix.mul_one]
  conv_lhs => rw [← φ.sum_repr a]
  rw [map_sum, transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [map_smul, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, hj]
  ext m n
  rw [Matrix.sum_apply]
  by_cases hmn : m = n
  · subst hmn
    simp
  · simp [hmn]

/-- For fixed `n` the eigenvalues `eigenvalue n` form a character of `H`: their products are
given by the structure constants. -/
theorem eigenvalue_mul (D : φ.SimultaneousDiagonalization g) (n i j : ι) :
    D.eigenvalue n i * D.eigenvalue n j = ∑ k, φ.repr (φ i * φ j) k * D.eigenvalue n k := by
  have hS : D.S * D.S⁻¹ = 1 := Matrix.mul_nonsing_inv _ D.isUnit_det
  have h := D.conj_leftMulMatrix (φ i * φ j)
  have hi := D.conj_leftMulMatrix (φ i)
  have hj := D.conj_leftMulMatrix (φ j)
  simp only [φ.repr_self, Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hi hj
  rw [map_mul, transpose_mul] at h
  have h2 : D.S⁻¹ * ((Algebra.leftMulMatrix φ (φ j))ᵀ * (Algebra.leftMulMatrix φ (φ i))ᵀ) * D.S =
      (D.S⁻¹ * (Algebra.leftMulMatrix φ (φ j))ᵀ * D.S) *
        (D.S⁻¹ * (Algebra.leftMulMatrix φ (φ i))ᵀ * D.S) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.S D.S⁻¹, hS, Matrix.one_mul]
  rw [h2, hj, hi, diagonal_mul_diagonal] at h
  have h3 := congrFun (congrFun h n) n
  simp only [diagonal_apply_eq] at h3
  rw [mul_comm]
  exact h3

/-- An algebra with a simultaneous diagonalization is reduced: an element of square zero
vanishes. -/
theorem eq_zero_of_mul_self (D : φ.SimultaneousDiagonalization g) (a : H) (ha : a * a = 0) :
    a = 0 := by
  have hS : D.S * D.S⁻¹ = 1 := Matrix.mul_nonsing_inv _ D.isUnit_det
  have h := D.conj_leftMulMatrix a
  have hL : Algebra.leftMulMatrix φ a * Algebra.leftMulMatrix φ a = 0 := by
    rw [← map_mul, ha, map_zero]
  have h2 : (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) *
      (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) = 0 := by
    have h0 : (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) *
        (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) =
        D.S⁻¹ * (Algebra.leftMulMatrix φ a * Algebra.leftMulMatrix φ a)ᵀ * D.S := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.S D.S⁻¹, hS, Matrix.one_mul]
    rw [h0, hL, transpose_zero, Matrix.mul_zero, Matrix.zero_mul]
  rw [h, diagonal_mul_diagonal] at h2
  have h3 : ∀ n, ∑ j, φ.repr a j * D.eigenvalue n j = 0 := by
    intro n
    have h4 := congrFun (congrFun h2 n) n
    simp only [diagonal_apply_eq, Matrix.zero_apply] at h4
    exact mul_self_eq_zero.1 h4
  have h5 : (Algebra.leftMulMatrix φ a)ᵀ = 0 := by
    have h6 : (Algebra.leftMulMatrix φ a)ᵀ =
        D.S * (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) * D.S⁻¹ := by
      simp only [← Matrix.mul_assoc]
      rw [hS, Matrix.one_mul, Matrix.mul_assoc, hS, Matrix.mul_one]
    rw [h6, h]
    simp only [h3]
    rw [show (diagonal fun _ : ι => (0 : ℂ)) = 0 from diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul]
  have h7 : Algebra.leftMulMatrix φ a = 0 := by
    rw [← transpose_transpose (Algebra.leftMulMatrix φ a), h5, transpose_zero]
  exact Algebra.leftMulMatrix_injective φ (h7.trans (map_zero _).symm)

/-- The metric at a product of two basis vectors and a third basis vector is a sum of products
of entries of `S` and an eigenvalue. -/
theorem apply_mul_basis (D : φ.SimultaneousDiagonalization g) (i j l : ι) :
    g (φ i * φ j) (φ l) = ∑ n, D.S i n * D.eigenvalue n j * D.S l n := by
  have hS : D.S⁻¹ * D.S = 1 := Matrix.nonsing_inv_mul _ D.isUnit_det
  have h1 : g (φ i * φ j) (φ l) = ∑ k, φ.repr (φ i * φ j) k * g (φ k) (φ l) := by
    conv_lhs => rw [← φ.sum_repr (φ i * φ j)]
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : ∀ k, φ.repr (φ i * φ j) k =
      (D.S * diagonal (fun n => D.eigenvalue n j) * D.S⁻¹) i k := by
    intro k
    rw [← D.leftMulMatrix_transpose, transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
  have h3 : ∀ k, g (φ k) (φ l) = (D.S * D.Sᵀ) k l := by
    intro k
    rw [D.mul_transpose, LinearMap.BilinForm.toMatrix_apply]
  rw [h1]
  simp only [h2, h3]
  rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc D.S⁻¹, hS, Matrix.one_mul,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.mul_diagonal, transpose_apply]

/-- A metric with a simultaneous diagonalization is invariant under multiplication. -/
theorem apply_mul (D : φ.SimultaneousDiagonalization g) (a b c : H) :
    g (a * b) c = g a (b * c) := by
  have h0 : ∀ i j l, g (φ i * φ j) (φ l) = g (φ i) (φ j * φ l) := by
    intro i j l
    rw [D.apply_comm (φ i), mul_comm (φ j), D.apply_mul_basis, D.apply_mul_basis]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h1 : ∀ i j (c : H), g (φ i * φ j) c = g (φ i) (φ j * c) := by
    intro i j c
    have h : g (φ i * φ j) = (g (φ i)).comp (LinearMap.mulLeft ℂ (φ j)) :=
      φ.ext fun l => by simpa using h0 i j l
    rw [h]
    rfl
  have h2 : ∀ i (b c : H), g (φ i * b) c = g (φ i) (b * c) := by
    intro i b c
    have h : (LinearMap.flip g c).comp (LinearMap.mulLeft ℂ (φ i)) =
        (g (φ i)).comp (LinearMap.mulRight ℂ c) :=
      φ.ext fun j => by simpa using h1 i j c
    exact LinearMap.congr_fun h b
  have h : (LinearMap.flip g c).comp (LinearMap.mulRight ℂ b) = LinearMap.flip g (b * c) :=
    φ.ext fun i => by simpa using h2 i b c
  exact LinearMap.congr_fun h a

/-- For fixed `n` the eigenvalues `eigenvalue n` are the values at the basis of a homomorphism
of algebras from `H` to `ℂ`, a one-dimensional representation of `H`. -/
theorem exists_algHom (D : φ.SimultaneousDiagonalization g) (n : ι) :
    ∃ χ : H →ₐ[ℂ] ℂ, ∀ j, χ (φ j) = D.eigenvalue n j := by
  have hS : D.S * D.S⁻¹ = 1 := Matrix.mul_nonsing_inv _ D.isUnit_det
  have hS' : D.S⁻¹ * D.S = 1 := Matrix.nonsing_inv_mul _ D.isUnit_det
  have key : ∀ a : H, φ.constr ℂ (fun j => D.eigenvalue n j) a =
      (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) n n := by
    intro a
    rw [D.conj_leftMulMatrix, diagonal_apply_eq, Module.Basis.constr_apply_fintype]
    rfl
  refine ⟨AlgHom.ofLinearMap (φ.constr ℂ fun j => D.eigenvalue n j) ?_ fun a b => ?_,
    fun j => φ.constr_basis ℂ _ j⟩
  · rw [key, map_one, transpose_one, Matrix.mul_one, hS', Matrix.one_apply_eq]
  · rw [key, key, key, map_mul, transpose_mul]
    have h2 : D.S⁻¹ * ((Algebra.leftMulMatrix φ b)ᵀ * (Algebra.leftMulMatrix φ a)ᵀ) * D.S =
        (D.S⁻¹ * (Algebra.leftMulMatrix φ b)ᵀ * D.S) *
          (D.S⁻¹ * (Algebra.leftMulMatrix φ a)ᵀ * D.S) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.S D.S⁻¹, hS, Matrix.one_mul]
    rw [h2, D.conj_leftMulMatrix, D.conj_leftMulMatrix, diagonal_mul_diagonal, diagonal_apply_eq,
      diagonal_apply_eq, diagonal_apply_eq, mul_comm]

/-- The columns of the diagonalizing matrix are orthonormal for the inverse metric: for the
inverse `G⁻¹` of the matrix of the metric in the basis, the sum over `i` and `j` of
`S i n * G⁻¹ i j * S j m` is `1` for `n = m` and `0` otherwise. -/
theorem sum_mul_inv_toMatrix_mul (D : φ.SimultaneousDiagonalization g) (n m : ι) :
    ∑ j, (∑ i, D.S i n * (LinearMap.BilinForm.toMatrix φ g)⁻¹ i j) * D.S j m =
      if n = m then 1 else 0 := by
  have hT : IsUnit D.Sᵀ.det := by
    rw [det_transpose]
    exact D.isUnit_det
  have h : D.Sᵀ * (LinearMap.BilinForm.toMatrix φ g)⁻¹ * D.S = 1 := by
    rw [← D.mul_transpose, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ D.isUnit_det]
  have h1 := congrFun (congrFun h n) m
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply]; rfl

/-- When the diagonalizing matrix is symmetric, as it is for an orthonormal basis with the
charge conjugation matrix `C` as the matrix of the metric, its square is the matrix of the
metric: `S² = C`. -/
theorem mul_self_of_transpose_eq (D : φ.SimultaneousDiagonalization g) (h : D.Sᵀ = D.S) :
    D.S * D.S = LinearMap.BilinForm.toMatrix φ g := by
  rw [← D.mul_transpose, h]

end General

section Functions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the values of a basis of the algebra of functions on a finite set is
invertible. -/
theorem isUnit_det_of_values (φ : Module.Basis ι ℂ (ι → ℂ)) :
    IsUnit (Matrix.of fun i n => φ i n).det := by
  have h : (Matrix.of fun i n => φ i n) = ((Pi.basisFun ℂ ι).toMatrix φ)ᵀ := by
    ext i n
    rw [transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rfl
  rw [h]
  have := Module.Basis.invertibleToMatrix (Pi.basisFun ℂ ι) φ
  exact isUnit_det_transpose _ (isUnit_det_of_invertible _)

/-- The coordinates of a function in a basis of the algebra of functions are computed with the
inverse of the matrix of the values of the basis. -/
theorem repr_eq_sum (φ : Module.Basis ι ℂ (ι → ℂ)) (x : ι → ℂ) (k : ι) :
    φ.repr x k = ∑ n, x n * (Matrix.of fun i n => φ i n)⁻¹ n k := by
  have h1 : x = (φ.repr x : ι → ℂ) ᵥ* (Matrix.of fun i n => φ i n) := by
    funext n
    conv_lhs => rw [← φ.sum_repr x]
    rw [Finset.sum_apply]
    rfl
  have h2 : (φ.repr x : ι → ℂ) = x ᵥ* (Matrix.of fun i n => φ i n)⁻¹ := by
    conv_rhs => rw [h1]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_det_of_values φ), Matrix.vecMul_one]
  rw [h2]
  rfl

/-- In the algebra of functions on a finite set with the dot product, every basis has a
simultaneous diagonalization: the diagonalizing matrix is the matrix of the values of the basis,
and the characters are the evaluations at the points. -/
noncomputable def ofFunctions (φ : Module.Basis ι ℂ (ι → ℂ)) :
    φ.SimultaneousDiagonalization (Matrix.toBilin' 1) where
  S := Matrix.of fun i n => φ i n
  eigenvalue n j := φ j n
  isUnit_det := isUnit_det_of_values φ
  mul_transpose := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.toBilin'_apply', Matrix.one_mulVec,
      Matrix.mul_apply]
    rfl
  repr_mul i j k := by
    rw [repr_eq_sum]
    rfl

/-- For the basis of the idempotents the diagonalizing matrix is the identity matrix. -/
theorem ofFunctions_basisFun_S : (ofFunctions (Pi.basisFun ℂ ι)).S = 1 := by
  ext i n
  simp [ofFunctions, Matrix.one_apply, Pi.single_apply, eq_comm]

end Functions

section Plane

/-- The linear automorphism `y ↦ (y 0, y 1 - y 0)` of the plane. -/
def shearEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun y := ![y 0, y 1 - y 0]
  invFun x := ![x 0, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  map_smul' c x := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  left_inv y := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

/-- The basis `(1, 1)`, `(0, 1)` of the algebra of functions on two points: the unit and an
idempotent. -/
noncomputable def unitBasis : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  Module.Basis.ofEquivFun shearEquiv

/-- The first vector of the basis is the unit `(1, 1)`. -/
theorem unitBasis_zero : unitBasis 0 = ![1, 1] := by
  rw [unitBasis, Module.Basis.coe_ofEquivFun]
  ext i
  fin_cases i <;> simp [shearEquiv]

/-- The second vector of the basis is the idempotent `(0, 1)`. -/
theorem unitBasis_one : unitBasis 1 = ![0, 1] := by
  rw [unitBasis, Module.Basis.coe_ofEquivFun]
  ext i
  fin_cases i <;> simp [shearEquiv]

/-- For the basis `(1, 1)`, `(0, 1)` the diagonalizing matrix is not symmetric. -/
theorem ofFunctions_unitBasis_S : (ofFunctions unitBasis).S = !![1, 1; 0, 1] := by
  ext i n
  fin_cases i <;> fin_cases n <;> simp [ofFunctions, unitBasis_zero, unitBasis_one]

/-- The characters of the basis `(1, 1)`, `(0, 1)` are `(1, 0)` and `(1, 1)`. -/
theorem ofFunctions_unitBasis_eigenvalue :
    (ofFunctions unitBasis).eigenvalue = !![1, 0; 1, 1] := by
  ext n j
  fin_cases n <;> fin_cases j <;> simp [ofFunctions, unitBasis_zero, unitBasis_one]

/-- The dot product in the basis `(1, 1)`, `(0, 1)` has the matrix with rows `(2, 1)` and
`(1, 1)`. -/
theorem toMatrix_unitBasis :
    LinearMap.BilinForm.toMatrix unitBasis (Matrix.toBilin' 1) = !![2, 1; 1, 1] := by
  rw [← (ofFunctions unitBasis).mul_transpose, ofFunctions_unitBasis_S]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end Plane

section Line

/-- On the algebra `ℂ` with the metric `-(x * y)` the matrix with the entry `I` is a
simultaneous diagonalization. -/
noncomputable def negMul :
    (Module.Basis.singleton (Fin 1) ℂ).SimultaneousDiagonalization (-LinearMap.mul ℂ ℂ) where
  S := Matrix.of fun _ _ => Complex.I
  eigenvalue _ _ := 1
  isUnit_det := by
    rw [Matrix.det_unique]
    exact isUnit_iff_ne_zero.2 Complex.I_ne_zero
  mul_transpose := by
    ext i j
    simp [Matrix.mul_apply, LinearMap.BilinForm.toMatrix_apply]
  repr_mul i j k := by
    have h : (Matrix.of fun _ _ : Fin 1 => Complex.I)⁻¹ = Matrix.of fun _ _ => -Complex.I :=
      Matrix.inv_eq_right_inv (by
        ext a b
        simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b])
    rw [h]
    simp

/-- On the algebra `ℂ` with the metric `-(x * y)` the entry of the diagonalizing matrix is a
square root of `-1`: it is not a real number. -/
theorem S_sq_of_negMul
    (D : (Module.Basis.singleton (Fin 1) ℂ).SimultaneousDiagonalization (-LinearMap.mul ℂ ℂ)) :
    D.S 0 0 ^ 2 = -1 := by
  have h := congrFun (congrFun D.mul_transpose 0) 0
  simp [Matrix.mul_apply, LinearMap.BilinForm.toMatrix_apply] at h
  rw [pow_two, h]

end Line

section DualNumber

open DualNumber

/-- The algebra of dual numbers has no simultaneous diagonalization, for any basis and any
metric: multiplication by `ε` is nilpotent. -/
theorem isEmpty_dualNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Module.Basis ι ℂ (DualNumber ℂ)) (g : LinearMap.BilinForm ℂ (DualNumber ℂ)) :
    IsEmpty (φ.SimultaneousDiagonalization g) := by
  refine ⟨fun D => ?_⟩
  have h := D.eq_zero_of_mul_self ε eps_mul_eps
  have h1 := congrArg TrivSqZeroExt.snd h
  rw [snd_eps] at h1
  exact one_ne_zero h1

end DualNumber

end Module.Basis.SimultaneousDiagonalization
