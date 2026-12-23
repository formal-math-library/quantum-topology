/-
A bimodule with short operations on a matrix over the tensor product.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Tensor
import Canon.BorderedKnot.Bimodule

/-!
# A bimodule on a type DD structure

A bimodule whose operations take at most two inputs sends a type DD structure, a matrix over the
tensor product, to the matrix of its operation without input, its operations on the first factors
of the entries and its operations on pairs of consecutive entries, whose second factors multiply.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DD.pushMatrix`: the matrix below a bimodule.
-/

open scoped TensorProduct

namespace BorderedKnot.DD

open SliceAlgebra

variable {m₃ k₃ m₂ k₂ n l : ℕ} {S₃ S₂ T : Finset ℕ}

/-- The operations with one input on the first factor. -/
noncomputable def opOne (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (x y : X.Gen) :
    Tensor m₂ k₂ S₂ n l T →ₗ[ZMod 2] Tensor m₃ k₃ S₃ n l T :=
  (extend fun b => X.op x [b] y).rTensor _

/-- The operations with two inputs on the first factors, times the product of the second ones. -/
noncomputable def opTwo (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (x y : X.Gen) :
    Tensor m₂ k₂ S₂ n l T →ₗ[ZMod 2] Tensor m₂ k₂ S₂ n l T →ₗ[ZMod 2] Tensor m₃ k₃ S₃ n l T :=
  TensorProduct.curry
    (TensorProduct.map (TensorProduct.lift (extend fun a => extend fun b => X.op x [a, b] y))
      (LinearMap.mul' (ZMod 2) _) ∘ₗ
        (TensorProduct.tensorTensorTensorComm (ZMod 2) _ _ _ _).toLinearMap)

variable (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (x y : X.Gen)

/-- One input at an elementary tensor. -/
theorem opOne_tmul (a : SliceAlgebra m₂ k₂ S₂) (u : SliceAlgebra n l T) :
    opOne X x y (a ⊗ₜ[ZMod 2] u) = extend (fun b => X.op x [b] y) a ⊗ₜ u := by
  simp [opOne]

/-- Two inputs at elementary tensors. -/
theorem opTwo_tmul (a b : SliceAlgebra m₂ k₂ S₂) (u v : SliceAlgebra n l T) :
    opTwo X x y (a ⊗ₜ[ZMod 2] u) (b ⊗ₜ v) =
      extend (fun p => extend fun q => X.op x [p, q] y) a b ⊗ₜ (u * v) := by
  simp [opTwo]

open Classical in
/-- The matrix below a bimodule with operations of at most two inputs; `idle` is the second factor
at an operation without input. -/
noncomputable def pushMatrix {Z : Type*} [Fintype Z] (idle : Z → SliceAlgebra n l T)
    (M : Matrix Z Z (Tensor m₂ k₂ S₂ n l T)) :
    Matrix (X.Gen × Z) (X.Gen × Z) (Tensor m₃ k₃ S₃ n l T) := fun p q =>
  (if p.2 = q.2 then X.op p.1 [] q.1 ⊗ₜ[ZMod 2] idle p.2 else 0) + opOne X p.1 q.1 (M p.2 q.2) +
    ∑ z, opTwo X p.1 q.1 (M p.2 z) (M z q.2)

end BorderedKnot.DD
