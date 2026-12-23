/-
The convolution product of linear maps from a coalgebra to an algebra.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# The convolution product

Two linear maps from a coalgebra to an algebra are multiplied by splitting the argument in two,
applying one map to each part and multiplying the values. This is the product of Mathlib's ring
`WithConv (C →ₗ[k] A)`, for the linear maps themselves.

## Main definition

* `FurtherTheorems.convolution f g`: the convolution product `f ⋆ g`.
-/

namespace FurtherTheorems

variable {k C A : Type*} [CommRing k] [AddCommGroup C] [Module k C] [Coalgebra k C] [Ring A]
  [Algebra k A]

/-- The **convolution product** `f ⋆ g` of two linear maps from a coalgebra `C` to an algebra `A`:
the linear map `x ↦ ∑ f x₁ * g x₂`, where `∑ x₁ ⊗ x₂` is the comultiplication of `x`. The bilinear
forms on a coalgebra `H` are the case of the coalgebra `H ⊗ H` and of `A = k`.

See more: hazewinkel-formal-groups p.255 -/
noncomputable def convolution (f g : C →ₗ[k] A) : C →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map f g ∘ₗ Coalgebra.comul

end FurtherTheorems
