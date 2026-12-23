/-
The product of Lyubashenko's coend of the category of modules of a Hopf algebra, on the dual
space of the Hopf algebra.
-/
import Canon.Hopf.LMinus
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The product of the coend

For a Hopf algebra `A` over a field and a two-tensor `R`, the coend `F = ∫ X ⊗ X∨` of the
category of finite-dimensional `A`-modules is carried by the dual space of `A`, and its product
is dual to the braided comultiplication `∇` of `A`.

## Main definitions

* `Hopf.coendMul R f g`: the product `f g` of two elements of `F`.
-/

namespace Hopf

open TensorProduct

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The product of two linear forms `f`, `g` on `A` as elements of the coend `F`: the form
`x ↦ ∑ f x₍₂₎ g x₍₁₎` for `∇x = ∑ x₍₁₎ ⊗ x₍₂₎`. -/
noncomputable def coendMul (R : A ⊗[k] A) (f g : Module.Dual k A) : Module.Dual k A :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map g f ∘ₗ dualBraidedComul R

end Hopf
