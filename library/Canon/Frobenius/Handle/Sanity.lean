/-
Tests for the handle element of a Frobenius algebra.
-/
import Canon.Frobenius.Handle
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.HandleTwisted
import Canon.Lemmas.Frobenius.Diagonal

/-!
# Tests for the handle element

* General properties in a Frobenius algebra: the handle element is `∑ xᵢ * yᵢ` for any dual
  bases of the trace form, so it depends on the product and the trace alone; it is central, `μ (Δ a) = a * h`, and in a commutative Frobenius algebra that is free as
  a module its counit is the rank (the invariant of the torus is the dimension of the algebra).
* Values: `1` for the ground ring, `∑ θᵢ⁻¹ Pᵢ` for the algebra of functions on a finite set with
  weights `θᵢ` (the semisimple case), where the counit of its `g`-th power is `∑ θᵢ ^ (1 - g)`;
  the order of the group for a group algebra; the size of the matrices for a matrix algebra;
  `2 ε` for the dual numbers, the cohomology ring of the sphere.
* The handle element of the dual numbers is nilpotent and not invertible, while that of a
  weighted algebra of functions is invertible.
* A Frobenius algebra that is not symmetric, the matrices with the twisted trace
  `a ↦ tr (a * u)`: the handle element is the trace of `u⁻¹` times the identity, and for
  `u = !![1, 1; 0, 1]` it is not the product of the two legs of `Δ 1` in the other order.
-/

namespace FrobeniusAlgebra

open scoped TensorProduct
open Coalgebra

section General

variable {R : Type*} {A : Type*} {ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Coalgebra R A] [FrobeniusAlgebra R A]

/-- The handle element is `∑ x i * y i` for every finite family of pairs with
`∑ ε (a * x i) • y i = a`, that is for every pair of dual bases of the Frobenius form. -/
theorem handleElement_eq_sum_mul (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, (counit (a * x i) : R) • y i = a) :
    handleElement R A = ∑ i ∈ s, x i * y i :=
  mul'_comul_one_eq_sum_mul s x y h₁

/-- Multiplying the two legs of the coproduct of `a` gives `a` times the handle element. -/
theorem mul'_comul_eq_mul_handleElement (a : A) :
    LinearMap.mul' R A (comul a) = a * handleElement R A :=
  mul'_comul_eq_mul_left a

/-- The handle element of a Frobenius algebra is central. -/
theorem handleElement_comm (a : A) : a * handleElement R A = handleElement R A * a :=
  mul'_comul_one_comm a

/-- The handle element from a basis and its dual for the trace form: if `b` is a basis and
`ε (b i * c j)` is `1` for `i = j` and `0` otherwise, it is `∑ c i * b i`.  It is thus determined
by the product and the trace. -/
theorem handleElement_eq_sum_dualBasis [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A)
    (c : ι → A) (h : ∀ i j, (counit (b i * c j) : R) = if i = j then 1 else 0) :
    handleElement R A = ∑ i, c i * b i :=
  handleElement_eq_sum_mul Finset.univ c b fun a => by
    conv_rhs => rw [← b.sum_repr a]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
    conv_lhs => rw [← b.sum_repr a]
    rw [Finset.sum_mul, map_sum]
    simp [h]

/-- The trace alone determines the handle element: two Frobenius coalgebra structures on an
algebra with the same counit have the same handle element. -/
theorem handleElement_eq_of_counit_eq {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (c₁ c₂ : Coalgebra R A) (h₁ : @FrobeniusAlgebra R A _ _ _ c₁)
    (h₂ : @FrobeniusAlgebra R A _ _ _ c₂) (h : c₁.counit = c₂.counit) :
    @handleElement R A _ _ _ c₁ h₁ = @handleElement R A _ _ _ c₂ h₂ := by
  obtain rfl := coalgebra_eq_of_counit_eq c₁ c₂ h₁ h₂ h
  rfl

end General

section Trace

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- In a commutative Frobenius algebra that is free as a module, the counit of the handle
element is the rank of the algebra: the invariant of the torus is the dimension of the space
of the circle. -/
theorem counit_handleElement_eq_finrank [Module.Free R A] :
    (counit (handleElement R A) : R) = (Module.finrank R A : R) :=
  counit_mul'_comul_one_eq_finrank

end Trace

section GroundRing

variable (R : Type*) [CommSemiring R]

/-- The handle element of the ground ring, with its standard coalgebra structure, is `1`. -/
theorem handleElement_self : @handleElement R R _ _ _ _ (FrobeniusAlgebra.self R) = 1 := by
  simp [handleElement]

end GroundRing

section Diagonal

variable {ι : Type*} {R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] (u : ι → Rˣ)

/-- The semisimple case: for the algebra of functions on a finite set whose `i`-th idempotent has
trace `u i`, the handle element is the function `i ↦ (u i)⁻¹`. -/
theorem handleElement_diagonal :
    @handleElement R (ι → R) _ _ _ (Frobenius.Diagonal.coalgebra u)
      (Frobenius.Diagonal.frobeniusAlgebra u) =
      fun i => (((u i)⁻¹ : Rˣ) : R) :=
  Frobenius.Diagonal.mul'_comul_one u

/-- The semisimple case: the handle element is `∑ θᵢ⁻¹ Pᵢ`, for the idempotents `Pᵢ` of
traces `θᵢ = u i`. -/
theorem handleElement_diagonal_eq_sum :
    @handleElement R (ι → R) _ _ _ (Frobenius.Diagonal.coalgebra u)
      (Frobenius.Diagonal.frobeniusAlgebra u) =
      ∑ i, (((u i)⁻¹ : Rˣ) : R) • (Pi.single i 1 : ι → R) := by
  rw [handleElement_diagonal]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The semisimple case: the counit of the `g`-th power of the handle element is
`∑ θᵢ ^ (1 - g)`, written `∑ θᵢ * (θᵢ⁻¹) ^ g`. -/
theorem counit_handleElement_pow_diagonal (g : ℕ) :
    (Frobenius.Diagonal.coalgebra u).counit
        (@handleElement R (ι → R) _ _ _ (Frobenius.Diagonal.coalgebra u)
      (Frobenius.Diagonal.frobeniusAlgebra u) ^ g) =
      ∑ i, (u i : R) * (((u i)⁻¹ : Rˣ) : R) ^ g := by
  rw [handleElement_diagonal]
  change Frobenius.Diagonal.counit u _ = _
  rw [Frobenius.Diagonal.counit_apply]
  simp

/-- The handle element of a weighted algebra of functions is invertible. -/
theorem isUnit_handleElement_diagonal :
    IsUnit (@handleElement R (ι → R) _ _ _ (Frobenius.Diagonal.coalgebra u)
      (Frobenius.Diagonal.frobeniusAlgebra u)) := by
  rw [handleElement_diagonal]
  exact ⟨⟨fun i => (((u i)⁻¹ : Rˣ) : R), fun i => (u i : R), by ext i; simp, by ext i; simp⟩, rfl⟩

/-- With all traces equal to `1` the handle element is `1`. -/
theorem handleElement_diagonal_one :
    @handleElement R (ι → R) _ _ _ (Frobenius.Diagonal.coalgebra fun _ : ι => (1 : Rˣ))
      (Frobenius.Diagonal.frobeniusAlgebra _) = 1 := by
  rw [handleElement_diagonal]
  ext i
  simp

end Diagonal

section Examples

variable (R : Type*) [CommSemiring R]

/-- The handle element of the group algebra of a finite group, with the coefficient of the
identity as counit, is the order of the group times the identity. -/
theorem handleElement_groupAlgebra (G : Type*) [Group G] [Fintype G] :
    @handleElement R (MonoidAlgebra R G) _ _ _ (Frobenius.groupCoalgebra R G)
      (of_copairing _ _ _ _ _ _) =
      Fintype.card G • (1 : MonoidAlgebra R G) :=
  Frobenius.mul'_comul_one_groupAlgebra R G

/-- The handle element of the matrix algebra, with the trace as counit, is the size of the
matrices times the identity. -/
theorem handleElement_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    @handleElement R (Matrix n n R) _ _ _ (Frobenius.matrixCoalgebra R n)
      (of_copairing _ _ _ _ _ _) =
      Fintype.card n • (1 : Matrix n n R) :=
  Frobenius.mul'_comul_one_matrix R n

/-- The handle element of the dual numbers, with the coefficient of `ε` as counit, is `2 ε`:
the Euler class of the sphere, whose cohomology ring this is. -/
theorem handleElement_dualNumber :
    @handleElement R (DualNumber R) _ _ _ (Frobenius.dualNumberCoalgebra R)
      (of_copairing _ _ _ _ _ _) =
      2 • (DualNumber.eps : DualNumber R) :=
  Frobenius.mul'_comul_one_dualNumber R

/-- The counit of the handle element of the dual numbers is `2`, the Euler characteristic of the
sphere and the rank of the algebra. -/
theorem counit_handleElement_dualNumber :
    (Frobenius.dualNumberCoalgebra R).counit
      (@handleElement R (DualNumber R) _ _ _ (Frobenius.dualNumberCoalgebra R)
      (of_copairing _ _ _ _ _ _)) = 2 := by
  rw [handleElement_dualNumber]
  change Frobenius.dualNumberForm R _ = _
  simp [Frobenius.dualNumberForm_apply, two_smul, one_add_one_eq_two]

/-- The handle element of the dual numbers squares to zero. -/
theorem handleElement_dualNumber_sq :
    @handleElement R (DualNumber R) _ _ _ (Frobenius.dualNumberCoalgebra R)
      (of_copairing _ _ _ _ _ _) ^ 2 = 0 := by
  rw [handleElement_dualNumber, pow_two, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

/-- The handle element of the dual numbers over a nontrivial ring is not invertible: the dual
numbers are not semisimple. -/
theorem not_isUnit_handleElement_dualNumber [Nontrivial R] :
    ¬ IsUnit (@handleElement R (DualNumber R) _ _ _ (Frobenius.dualNumberCoalgebra R)
      (of_copairing _ _ _ _ _ _)) := by
  intro h
  have h2 := h.pow 2
  rw [handleElement_dualNumber_sq] at h2
  exact not_isUnit_zero h2

/-- The handle element of the `2 × 2` rational matrices, with the trace as counit, is twice the
identity, while the invariant of the torus, the counit of the handle element, is `4`. -/
theorem handleElement_matrix_two :
    @handleElement ℚ (Matrix (Fin 2) (Fin 2) ℚ) _ _ _ (Frobenius.matrixCoalgebra ℚ (Fin 2))
      (of_copairing _ _ _ _ _ _) =
      2 • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [handleElement_matrix, Fintype.card_fin]

/-- The handle element of the `2 × 2` rational matrices is not the identity. -/
theorem handleElement_matrix_two_ne_one :
    @handleElement ℚ (Matrix (Fin 2) (Fin 2) ℚ) _ _ _ (Frobenius.matrixCoalgebra ℚ (Fin 2))
      (of_copairing _ _ _ _ _ _) ≠ 1 := by
  rw [handleElement_matrix]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

/-- A Frobenius algebra that is not symmetric: for the matrix algebra with the twisted trace
`a ↦ tr (a * u)` of an invertible matrix `u`, whose coproduct is
`a ↦ ∑ i j, (a * E i j * u⁻¹) ⊗ E j i`, the handle element is the trace of `u⁻¹` times the
identity. -/
theorem handleElement_twistedMatrix (n : Type*) [Fintype n] [DecidableEq n]
    (u : (Matrix n n R)ˣ) :
    @handleElement R (Matrix n n R) _ _ _ (Frobenius.twistedMatrixCoalgebra R n u)
      (of_copairing _ _ _ _ _ _) =
      Matrix.trace (↑u⁻¹ : Matrix n n R) • (1 : Matrix n n R) :=
  Frobenius.mul'_comul_one_twistedMatrix R n u

/-- The handle element of the `2 × 2` integer matrices with the twisted trace `a ↦ tr (a * u)`,
`u = !![1, 1; 0, 1]`, is twice the identity: the trace of `u⁻¹ = !![1, -1; 0, 1]` is `2`. -/
theorem handleElement_twistedMatrix_shear :
    @handleElement ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _
        (Frobenius.twistedMatrixCoalgebra ℤ (Fin 2) (Frobenius.MatrixWitness.shear ℤ))
      (of_copairing _ _ _ _ _ _) =
      2 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [handleElement_twistedMatrix]
  have h : Matrix.trace (↑(Frobenius.MatrixWitness.shear ℤ)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
    change Matrix.trace (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 2
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **The order of the two legs matters.**  In the Frobenius algebra of the `2 × 2` integer
matrices with the twisted trace of `u = !![1, 1; 0, 1]`, which is not symmetric, the handle
element is not the product of the two legs of `Δ 1` in the other order: that product is
`2 u⁻¹ = !![2, -2; 0, 2]`. -/
theorem handleElement_twistedMatrix_shear_ne :
    @handleElement ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _
        (Frobenius.twistedMatrixCoalgebra ℤ (Fin 2) (Frobenius.MatrixWitness.shear ℤ))
      (of_copairing _ _ _ _ _ _) ≠
      LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) (TensorProduct.comm ℤ _ _
        ((Frobenius.twistedMatrixCoalgebra ℤ (Fin 2) (Frobenius.MatrixWitness.shear ℤ)).comul
          1)) := by
  rw [handleElement_twistedMatrix_shear, Frobenius.mul'_comm_comul_one_twistedMatrix_shear]
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this

end Examples

end FrobeniusAlgebra
