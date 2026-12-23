/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Lie.Bialgebra.Dressing
import Canon.Algebra.Lie.Bialgebra.RMatrix
import Canon.Skein.Stated.PoissonLie

/-!
# The Sklyanin bracket of an affine group on matrix entries

The Sklyanin bracket of a tensor `t` on the functions of an affine group is a biderivation. On the
entries of a matrix representation it has the values `U₁ U₂ r - r U₁ U₂`, where `r` is `t` in the
representation.

## Main results

* `ComplementaryLemmas.Sklyanin.sklyaninBracket_tmul_eq`: the bracket in terms of invariant fields.
* `ComplementaryLemmas.Sklyanin.sklyaninBracket_aeval`: the bracket of two polynomials in given functions.
* `ComplementaryLemmas.Sklyanin.aeval_bivectorBracket`: comparison with the bracket of polynomials.
-/

open MvPolynomial TensorProduct
open scoped Kronecker

noncomputable section

universe u

namespace ComplementaryLemmas.Sklyanin

open HopfAlgebra

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- The Sklyanin bracket of `Y ⊗ Z` is the product of the left-invariant fields less that of the
right-invariant fields. -/
theorem sklyaninBracket_tmul_eq (Y Z : TangentLieAlgebra R G) (a b : FunctionAlgebra R G) :
    sklyaninBracket R G (Y ⊗ₜ[R] Z) a b =
      leftInvariantField G Y a * leftInvariantField G Z b -
        rightInvariantField G Y a * rightInvariantField G Z b := by
  obtain ⟨k, a₁, a₂, ha⟩ := TensorProduct.exists_sum_tmul_eq (Coalgebra.comul (R := R) a)
  obtain ⟨l, b₁, b₂, hb⟩ := TensorProduct.exists_sum_tmul_eq (Coalgebra.comul (R := R) b)
  simp only [sklyaninBracket, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lcurry_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    leftInvariantField, rightInvariantField, coactionField, LinearMap.mk₂_apply,
    ha, hb, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply,
    TensorProduct.dualDistrib_apply, TensorProduct.rid_tmul, TensorProduct.lid_tmul,
    TensorProduct.comm_tmul, LinearMap.rTensor_tmul, Finset.sum_mul_sum, smul_mul_smul_comm]
  exact congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm

/-- A derivation along a map of algebras from polynomials is the sum over the variables. -/
theorem map_aeval_of_leibniz {A : Type*} [CommRing A] [Algebra R A] {σ : Type*} [Fintype σ]
    (x : σ → A) (D : A →ₗ[R] A) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (f : MvPolynomial σ R) : D (aeval x f) = ∑ v, aeval x (pderiv v f) * D (x v) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h₁ := hD 1 1
    rw [mul_one, one_mul, mul_one, left_eq_add] at h₁
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, h₁, smul_zero]
    simp
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f w hf =>
    rw [map_mul, aeval_X, hD, hf]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, aeval_X, pderiv_X, add_mul,
      Finset.sum_add_distrib]
    have h₂ : ∑ v, aeval x f * aeval x ((Pi.single v 1 : σ → MvPolynomial σ R) w) * D (x v) =
        aeval x f * D (x w) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hv
        simp [hv.symm]
      · simp
    rw [h₂, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun v _ => by ring)

/-- The Sklyanin bracket is a biderivation along a map of algebras from polynomials. -/
theorem sklyaninBracket_aeval {σ : Type*} [Fintype σ]
    (t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (x : σ → FunctionAlgebra R G)
    (f g : MvPolynomial σ R) :
    sklyaninBracket R G t (aeval x f) (aeval x g) =
      ∑ v, ∑ w,
        sklyaninBracket R G t (x v) (x w) * aeval x (pderiv v f) * aeval x (pderiv w g) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h', add_mul, Finset.sum_add_distrib]
  | tmul Y Z =>
    simp only [sklyaninBracket_tmul_eq]
    rw [map_aeval_of_leibniz x _ (leftInvariantField_mul G Y),
      map_aeval_of_leibniz x _ (leftInvariantField_mul G Z),
      map_aeval_of_leibniz x _ (rightInvariantField_mul G Y),
      map_aeval_of_leibniz x _ (rightInvariantField_mul G Z), Finset.sum_mul_sum,
      Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring

/-- **The Sklyanin bracket on matrix entries.** For a matrix representation `u` of the group, with
`Δ u = u ⊗ u`, the polynomials in the entries carry the biderivation with the values
`U₁ U₂ r - r U₁ U₂` to the Sklyanin bracket of `t`, where `r` is `t` in the representation. -/
theorem aeval_bivectorBracket {n : Type*} [Fintype n] [DecidableEq n]
    (t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (u : Matrix n n (FunctionAlgebra R G))
    (hu : ∀ a b, Coalgebra.comul (R := R) (u a b) = ∑ c, u a c ⊗ₜ[R] u c b)
    (f g : MvPolynomial (n × n) R) :
    let r : Matrix (n × n) (n × n) R := .of fun x y =>
      TensorProduct.dualDistrib R _ _ (TensorProduct.map (TangentLieAlgebra.toDual R G)
        (TangentLieAlgebra.toDual R G) t) (u x.1 y.1 ⊗ₜ u x.2 y.2)
    let U : Matrix n n (MvPolynomial (n × n) R) := .of fun a b => X (a, b)
    let P : Matrix (n × n) (n × n) (MvPolynomial (n × n) R) :=
      (U ⊗ₖ 1) * (1 ⊗ₖ U) * r.map C - r.map C * (U ⊗ₖ 1) * (1 ⊗ₖ U)
    let φ : MvPolynomial (n × n) R →ₐ[R] FunctionAlgebra R G := aeval fun v => u v.1 v.2
    φ (bivectorBracket (fun v w => P (v.1, w.1) (v.2, w.2)) f g) =
      sklyaninBracket R G t (φ f) (φ g) := by
  intro r U P φ
  have hP : ∀ v w : n × n, φ (P (v.1, w.1) (v.2, w.2)) =
      sklyaninBracket R G t (u v.1 v.2) (u w.1 w.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    have hU : (U ⊗ₖ 1) * (1 ⊗ₖ U) = U ⊗ₖ U := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hP : P = (U ⊗ₖ U) * r.map C - r.map C * (U ⊗ₖ U) := by rw [← hU, ← mul_assoc]
    rw [hP, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [sklyaninBracket, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lcurry_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, hu,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, map_sub,
      TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul,
      TensorProduct.lid_tmul, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun e f => φ (r.map C (a, c) (e, f) * _))]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_)
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_)
    · simp [φ, U, r, Algebra.smul_def, mul_comm]
    · simp [φ, U, r, Algebra.smul_def]
  rw [sklyaninBracket_aeval, bivectorBracket, LinearMap.mk₂_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_mul, hP]

end ComplementaryLemmas.Sklyanin
