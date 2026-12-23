/-
The standard identification of a second tensor power with a binary tensor product.
-/
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The second tensor power

* `RefAgreement.tensorSquareEquiv R M`: the linear equivalence `M^{⊗2} ≃ M ⊗ M`.
-/

open scoped TensorProduct

namespace RefAgreement

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The standard linear equivalence between the second tensor power of a module, indexed by
`Fin 2`, and its tensor product with itself: the pure tensor with factors `x` at `0` and `y` at
`1` goes to `x ⊗ y`.

See more: standard textbooks -/
noncomputable def tensorSquareEquiv : ⨂[R]^2 M ≃ₗ[R] M ⊗[R] M :=
  (TensorPower.mulEquiv (n := 1) (m := 1)).symm ≪≫ₗ
    TensorProduct.congr (PiTensorProduct.subsingletonEquiv 0)
      (PiTensorProduct.subsingletonEquiv 0)

end RefAgreement
