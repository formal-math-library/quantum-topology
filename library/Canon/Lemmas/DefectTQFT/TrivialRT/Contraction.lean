/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.Frobenius.Separable
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Contractions with the copairing of a symmetric Frobenius algebra

For a symmetric Frobenius structure with counit `ε` and copairing `e` on an algebra `A`, and a
basis `b` of `A`, the coordinates `g` of `e` in `b ⊗ b` are the edge tensor of a two-dimensional
state sum and `ε (x * y * z)` is its triangle tensor.  We prove the identities that contract an
edge tensor with a counit.

## Main results

* `DefectTQFT.SurfaceContraction.sum_counit_mul_smul`: contracting through the counit.
* `DefectTQFT.SurfaceContraction.repr_eq_counit_mul`,
  `DefectTQFT.SurfaceContraction.repr_copairing_comm`: coordinates and the symmetry of the edge
  tensor.
-/

namespace DefectTQFT.SurfaceContraction

open TensorProduct Algebra

universe u v w

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]

section Copairing

variable (S : SymmetricFrobeniusStructure k A)

/-- The counit against the first leg of the copairing recovers an element. -/
theorem lid_rTensor_counit_tmul_mul_copairing (x : A) :
    TensorProduct.lid k A (S.counit.rTensor A ((x ⊗ₜ[k] 1) * S.copairing)) = x := by
  rw [S.isBimoduleCentral x]
  have key : ∀ e : A ⊗[k] A, TensorProduct.lid k A (S.counit.rTensor A (e * (1 ⊗ₜ x))) =
      TensorProduct.lid k A (S.counit.rTensor A e) * x := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, map_add, map_add, add_mul]
  rw [key, S.lid_rTensor_copairing, one_mul]

variable {ι : Type w} [Fintype ι] (b : Module.Basis ι k A)

/-- A bilinear map evaluated on the copairing, in coordinates. -/
theorem sum_repr_smul {M : Type*} [AddCommGroup M] [Module k M] (f : A →ₗ[k] A →ₗ[k] M) :
    ∑ i, ∑ j, (b.tensorProduct b).repr S.copairing (i, j) • f (b i) (b j) =
      TensorProduct.lift f S.copairing := by
  conv_rhs => rw [← (b.tensorProduct b).sum_repr S.copairing]
  simp only [map_sum, map_smul, Module.Basis.tensorProduct_apply', TensorProduct.lift.tmul,
    Fintype.sum_prod_type]

/-- Contracting the edge tensor with the counit recovers an element. -/
theorem sum_counit_smul (x : A) :
    ∑ i, ∑ j, ((b.tensorProduct b).repr S.copairing (i, j) * S.counit (x * b i)) • b j = x := by
  have key : ∀ e : A ⊗[k] A,
      TensorProduct.lift ((LinearMap.lsmul k A).comp (S.counit ∘ₗ LinearMap.mulLeft k x)) e =
        TensorProduct.lid k A (S.counit.rTensor A ((x ⊗ₜ[k] 1) * e)) := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp [mul_add, map_add, hp, hq]
  have h := sum_repr_smul S b ((LinearMap.lsmul k A).comp (S.counit ∘ₗ LinearMap.mulLeft k x))
  rw [key, lid_rTensor_counit_tmul_mul_copairing] at h
  simpa [smul_smul] using h

/-- Contracting the edge tensor with the counit of a product in which the edge stands between
`P` and `Q` gives `Q * P`. -/
theorem sum_counit_mul_smul (P Q : A) :
    ∑ i, ∑ j, ((b.tensorProduct b).repr S.copairing (i, j) * S.counit (P * b i * Q)) • b j =
      Q * P := by
  have h : ∀ y, S.counit (P * y * Q) = S.counit (Q * P * y) := fun y => by
    rw [S.counit_mul_comm, mul_assoc Q P y]
  simp only [h, sum_counit_smul]

/-- A coordinate in the basis `b` is a counit pairing. -/
theorem repr_eq_counit_mul (x : A) (j : ι) :
    b.repr x j = S.counit (x * ∑ i, (b.tensorProduct b).repr S.copairing (i, j) • b i) := by
  conv_lhs => rw [← sum_counit_smul S b x, Finset.sum_comm]
  simp only [← Finset.sum_smul, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Module.Basis.repr_self]
  rw [Finset.sum_eq_single j (fun c _ h => by simp [h]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- The edge tensor is symmetric: the two sides of an edge play the same part. -/
theorem repr_copairing_comm (i j : ι) :
    (b.tensorProduct b).repr S.copairing (i, j) = (b.tensorProduct b).repr S.copairing (j, i) := by
  have h : ∀ i j, (b.tensorProduct b).repr S.copairing (i, j) =
      S.counit ((∑ l, (b.tensorProduct b).repr S.copairing (l, j) • b l) *
        ∑ l, (b.tensorProduct b).repr S.copairing (l, i) • b l) := fun i j => by
    rw [← repr_eq_counit_mul]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Module.Basis.repr_self]
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp
  rw [h, h, S.counit_mul_comm]

variable (he : LinearMap.mul' k A S.copairing = 1)
include he

end Copairing

end DefectTQFT.SurfaceContraction
