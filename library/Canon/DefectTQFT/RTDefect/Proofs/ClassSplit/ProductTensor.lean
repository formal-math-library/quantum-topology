/-
Products over classes of families of tensor products.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.Product
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Products of two families

The tensor product of the products of two families is the product of the tensor products, the
identification being natural and compatible with enlarging the set of classes.

## Main definitions

* `FieldTheoryResults.RTDefect.classTensor`: the identification.
-/

open Function
open scoped TensorProduct

noncomputable section

universe w v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w}
  {V W V' W' : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)] [∀ r, AddCommGroup (V' r)] [∀ r, Module k (V' r)]
  [∀ r, AddCommGroup (W' r)] [∀ r, Module k (W' r)]

/-- Bilinear maps out of two products agree when they agree on pure tensors. -/
theorem classProduct_ext₂ {J J' : Finset K} {E : Type v} [AddCommGroup E] [Module k E]
    {f g : classProduct k J V ⊗[k] classProduct k J' W →ₗ[k] E}
    (h : ∀ (x : ∀ r, V r) (y : ∀ r, W r),
      f (classTprod k J x ⊗ₜ classTprod k J' y) = g (classTprod k J x ⊗ₜ classTprod k J' y)) :
    f = g :=
  TensorProduct.ext (classProduct_ext fun x => classProduct_ext fun y => h x y)

/-- For finitely many factors the tensor product of two tensor products is the tensor product of
the tensor products of the factors. -/
theorem exists_piTensorProduct_tensor {ι : Type*} [Finite ι] {s t : ι → Type v}
    [∀ i, AddCommGroup (s i)] [∀ i, Module k (s i)] [∀ i, AddCommGroup (t i)]
    [∀ i, Module k (t i)] :
    ∃ e : (⨂[k] i, s i) ⊗[k] (⨂[k] i, t i) ≃ₗ[k] ⨂[k] i, (s i ⊗[k] t i),
      ∀ (x : ∀ i, s i) (y : ∀ i, t i),
        e (PiTensorProduct.tprod k x ⊗ₜ PiTensorProduct.tprod k y) =
          PiTensorProduct.tprod k fun i => x i ⊗ₜ y i := by
  let b := fun i => Module.Basis.ofVectorSpace k (s i)
  let c := fun i => Module.Basis.ofVectorSpace k (t i)
  let e := ((Basis.piTensorProduct b).tensorProduct (Basis.piTensorProduct c)).equiv
    (Basis.piTensorProduct fun i => (b i).tensorProduct (c i))
    (Equiv.arrowProdEquivProdArrow ι _ _).symm
  have h : e.toLinearMap = TensorProduct.lift
      (PiTensorProduct.map₂ fun i => TensorProduct.mk k (s i) (t i)) := by
    refine ((Basis.piTensorProduct b).tensorProduct (Basis.piTensorProduct c)).ext fun p => ?_
    obtain ⟨p, q⟩ := p
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply',
      Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply,
      TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod]
    exact congrArg _ (funext fun i => Module.Basis.tensorProduct_apply' _ _ _)
  refine ⟨e, fun x y => ?_⟩
  rw [← LinearEquiv.coe_coe, h, TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod]
  rfl

variable (V W) in
/-- The tensor product of two products is the product of the tensor products. -/
def classTensor (J : Finset K) :
    classProduct k J V ⊗[k] classProduct k J W ≃ₗ[k] classProduct k J (fun r => V r ⊗[k] W r) :=
  exists_piTensorProduct_tensor.choose

/-- The identification of pure tensors. -/
@[simp]
theorem classTensor_tmul (J : Finset K) (x : ∀ r, V r) (y : ∀ r, W r) :
    classTensor V W J (classTprod k J x ⊗ₜ classTprod k J y) =
      classTprod k J fun r => x r ⊗ₜ y r :=
  exists_piTensorProduct_tensor.choose_spec _ _

variable {J J' : Finset K}

end FieldTheoryResults.RTDefect

end
