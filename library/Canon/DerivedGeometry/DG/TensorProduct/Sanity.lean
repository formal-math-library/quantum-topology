import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.TensorProduct
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TensorCoproduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Checks of the tensor product of commutative dg algebras

The tensor product is the coproduct of commutative dg algebras; it is associative, the ground ring
is its unit and the exchange of the factors carries the Koszul sign.  For algebras in degree zero
it is the ordinary tensor product.

Two odd elements anticommute across the factors, and on two copies of the dual numbers with
`dε = 1` the differential of `ε ⊗ ε` is `1 ⊗ ε - ε ⊗ 1`, which is not zero.  The four tensors of
`1` and `ε` are told apart by taking coefficients in the two factors.
-/

namespace DerivedGeometry.DGTensorSanity

universe u v

open CategoryTheory Limits DGExamples CommDGAlgCat TrivSqZeroExt
open scoped TensorProduct

section Laws

variable {k : Type u} [CommRing k]

/-- With the maps `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` the tensor product is the coproduct of the two
algebras among all commutative dg algebras. -/
theorem exists_coproduct (A B : CommDGAlgCat.{v} k) :
    ∃ (f : A ⟶ tensor A B) (g : B ⟶ tensor A B),
      (∀ a, f.hom.toAlgHom a = tm a (1 : B.obj.carrier)) ∧
        (∀ b, g.hom.toAlgHom b = tm (1 : A.obj.carrier) b) ∧
          Nonempty (IsColimit (BinaryCofan.mk f g)) :=
  ⟨tensorLeft A B, tensorRight A B, fun _ => rfl, fun _ => rfl,
    SatakeTheory.DGTensor.nonempty_isColimit_tensor A B⟩

/-- The factors may be exchanged, with the Koszul sign. -/
theorem exists_swap (A B : CommDGAlgCat.{v} k) : ∃ e : tensor A B ≅ tensor B A,
    ∀ (i j : ℤ) (a : A.obj.carrier) (b : B.obj.carrier), a ∈ A.obj.deg i → b ∈ B.obj.deg j →
      e.hom.hom.toAlgHom (tm a b) = ((i * j).negOnePow : ℤ) • tm b a :=
  SatakeTheory.DGTensor.exists_swap A B

/-- The tensor product is associative. -/
theorem exists_associator (A B C : CommDGAlgCat.{v} k) :
    ∃ e : tensor (tensor A B) C ≅ tensor A (tensor B C),
      ∀ (a : A.obj.carrier) (b : B.obj.carrier) (c : C.obj.carrier),
        e.hom.hom.toAlgHom (tm (A := tensor A B) (tm a b) c) =
          tm (B := tensor B C) a (tm b c) :=
  SatakeTheory.DGTensor.exists_associator A B C

/-- The ground ring is the unit: `c ⊗ b ↦ c b` is an isomorphism. -/
theorem exists_leftUnitor (B : CommDGAlgCat.{u} k) : ∃ e : tensor (groundAlgebra k) B ≅ B,
    ∀ (c : k) (b : B.obj.carrier),
      e.hom.hom.toAlgHom (tm (A := groundAlgebra k) c b) = c • b :=
  SatakeTheory.DGTensor.exists_leftUnitor B

/-- On algebras in degree zero the tensor product is the ordinary one: every element has degree
zero, the differential vanishes and no sign occurs in the product. -/
theorem tensor_ofAlgebra (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] :
    (tensor (ofAlgebra k R) (ofAlgebra k S)).obj.deg 0 = ⊤ ∧
      (tensor (ofAlgebra k R) (ofAlgebra k S)).obj.d = 0 ∧
        ∃ e : R ⊗[k] S ≃ₐ[k] (tensor (ofAlgebra k R) (ofAlgebra k S)).obj.carrier,
          ∀ r s, e (r ⊗ₜ s) = tm (A := ofAlgebra k R) (B := ofAlgebra k S) r s := by
  refine ⟨eq_top_iff.2 fun x _ => ?_, LinearMap.ext fun x => ?_, ?_⟩
  · induction x using tensor_induction with
    | h0 => exact zero_mem _
    | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | h i j a b _ _ =>
      exact tm_mem (A := ofAlgebra k R) (B := ofAlgebra k S) (i := 0) (j := 0)
        (mem_degreeZeroDeg_zero _) (mem_degreeZeroDeg_zero _)
  · induction x using tensor_induction with
    | h0 => exact map_zero _
    | hadd x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
    | h i j a b ha _ =>
      refine (tensorD_tm (A := ofAlgebra k R) (B := ofAlgebra k S) b ha).trans ?_
      show tm (A := ofAlgebra k R) (B := ofAlgebra k S) 0 b +
        (i.negOnePow : ℤ) • tm (A := ofAlgebra k R) (B := ofAlgebra k S) a 0 = 0
      rw [zero_tm, tm_zero, smul_zero, add_zero]
  · have hmul : ∀ (r r' : R) (s s' : S), tm (A := ofAlgebra k R) (B := ofAlgebra k S) r s *
        tm (A := ofAlgebra k R) (B := ofAlgebra k S) r' s' =
          tm (A := ofAlgebra k R) (B := ofAlgebra k S) (r * r') (s * s') := fun r r' s s' => by
      rw [tm_mul (A := ofAlgebra k R) (B := ofAlgebra k S) (i := 0) (j := 0) r s'
        (mem_degreeZeroDeg_zero _) (mem_degreeZeroDeg_zero _), zero_mul, Int.negOnePow_zero,
        Units.val_one, one_smul]
    exact ⟨Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
      (GradedTensorProduct.of k (ofAlgebra k R).obj.deg (ofAlgebra k S).obj.deg)
      (fun r r' s s' => (hmul r r' s s').symm) rfl, fun r s => rfl⟩

end Laws

/-- The product of a coefficient of the first factor and a coefficient of the second. -/
noncomputable def coefficient (φ ψ : DualNumber ℚ →ₗ[ℚ] ℚ) :
    TensorCarrier oddDual oddDual →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ φ ψ) ∘ₗ
    (GradedTensorProduct.of ℚ oddDual.obj.deg oddDual.obj.deg).symm.toLinearMap

theorem coefficient_tm (φ ψ : DualNumber ℚ →ₗ[ℚ] ℚ) (a b : DualNumber ℚ) :
    coefficient φ ψ (tm (a : oddDual.obj.carrier) (b : oddDual.obj.carrier)) = φ a * ψ b :=
  rfl

/-- The Koszul sign of the product: `(1 ⊗ ε) (ε ⊗ 1) = - (ε ⊗ ε)`. -/
theorem swap_odd :
    (tm (1 : oddDual.obj.carrier) oddEps * tm oddEps (1 : oddDual.obj.carrier) :
      TensorCarrier oddDual oddDual) = -tm oddEps oddEps := by
  rw [tm_mul (1 : oddDual.obj.carrier) (i := 1) (j := 1) (1 : oddDual.obj.carrier)
    oddEps_mem oddEps_mem, one_mul, mul_one]
  simp [Int.negOnePow_one]

/-- The differential of `ε ⊗ ε` is `1 ⊗ ε - ε ⊗ 1`. -/
theorem d_eps_eps :
    (tensor oddDual oddDual).obj.d (tm oddEps oddEps) =
      tm (1 : oddDual.obj.carrier) oddEps - tm oddEps (1 : oddDual.obj.carrier) := by
  refine (tensorD_tm _ oddEps_mem).trans ?_
  rw [d_oddEps]
  simp [Int.negOnePow_one, sub_eq_add_neg]

/-- The differential restricts to that of each factor. -/
theorem d_eps_one :
    (tensor oddDual oddDual).obj.d (tm oddEps (1 : oddDual.obj.carrier)) = tm 1 1 ∧
      (tensor oddDual oddDual).obj.d (tm (1 : oddDual.obj.carrier) oddEps) = tm 1 1 := by
  refine ⟨(tensorD_tm _ oddEps_mem).trans ?_,
    (tensorD_tm _ (SetLike.one_mem_graded _)).trans ?_⟩
  · rw [d_oddEps, DGAlgCat.d_unit, tm_zero, smul_zero, add_zero]
  · rw [d_oddEps, DGAlgCat.d_unit, zero_tm, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The product of two tensors of even and odd generators: `(ε ⊗ 1) (1 ⊗ ε) = ε ⊗ ε`. -/
theorem mul_eps_eps :
    (tm oddEps (1 : oddDual.obj.carrier) * tm (1 : oddDual.obj.carrier) oddEps :
      TensorCarrier oddDual oddDual) = tm oddEps oddEps := by
  rw [tm_mul oddEps (i := 0) (j := 0) oddEps (SetLike.one_mem_graded _)
    (SetLike.one_mem_graded _), one_mul, mul_one]
  simp

/-- The tensor of two elements of degree one has degree two, and it is not zero. -/
theorem eps_eps_mem :
    tm oddEps oddEps ∈ (tensor oddDual oddDual).obj.deg 2 ∧
      (tm oddEps oddEps : TensorCarrier oddDual oddDual) ≠ 0 :=
  ⟨tm_mem (i := 1) (j := 1) oddEps_mem oddEps_mem, fun h => by
    simpa using (coefficient_tm (sndHom ℚ ℚ) (sndHom ℚ ℚ) DualNumber.eps DualNumber.eps).symm.trans
      ((congrArg (coefficient (sndHom ℚ ℚ) (sndHom ℚ ℚ)) h).trans (map_zero _))⟩

/-- The tensor product of two copies of the dual numbers has rank four. -/
theorem finrank_tensor_oddDual : Module.finrank ℚ (tensor oddDual oddDual).obj.carrier = 4 :=
  (GradedTensorProduct.of ℚ oddDual.obj.deg oddDual.obj.deg).symm.finrank_eq.trans
    (by rw [Module.finrank_tensorProduct, finrank_oddDual])

/-- The tensor product is graded commutative: `ε ⊗ 1` squares to zero. -/
theorem eps_one_sq :
    (tm oddEps (1 : oddDual.obj.carrier) * tm oddEps (1 : oddDual.obj.carrier) :
      TensorCarrier oddDual oddDual) = 0 := by
  rw [tm_mul oddEps (i := 1) (j := 0) (1 : oddDual.obj.carrier) (SetLike.one_mem_graded _)
    oddEps_mem, show oddEps * oddEps = 0 by exact DualNumber.eps_mul_eps, zero_tm, smul_zero]

end DerivedGeometry.DGTensorSanity
