/-
The balanced element of a ribbon Hopf algebra.
-/
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The balanced element of a ribbon Hopf algebra

Let `k` be a commutative ring, `I` an ideal of `k`, and `A` a `k`-algebra that is separated and
complete for the `I`-adic topology. The completed tensor square `A ⊗̂ A` is the `I`-adic completion
of `A ⊗ A`. For the ideal `I = 0` every algebra is complete and `A ⊗̂ A` is `A ⊗ A`: this is the
case of an ordinary Hopf algebra over `k`. For `k = ℂ⟦h⟧` and `I = (h)` it is the case of a
topological Hopf algebra, with its `h`-adically completed tensor square.

`Hopf.balancedElement I S R r` is the balanced element `g = u r⁻¹` of a ribbon Hopf algebra
`(A, R, r)` with antipode `S`, where `u = ∑ S(β) α` for `R = ∑ α ⊗ β` in `A ⊗̂ A`.
-/

open TensorProduct

namespace Hopf

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The balanced element `g = u r⁻¹` of a ribbon Hopf algebra `(A, R, r)` over a commutative
ring `k`, ordinary or complete, with antipode `S`.

Here `A` is separated and complete for an ideal `I` of `k`, the universal R-matrix `R = ∑ α ⊗ β`
is an element of the completed tensor square `A ⊗̂ A`, the `I`-adic completion of `A ⊗ A`, and
`r` is the ribbon element. The element `u = ∑ S(β) α` of `A` is the value at `R` of the extension
by continuity to `A ⊗̂ A` of the linear map `α ⊗ β ↦ S(β) α`, a convergent sum. For `I = 0` the
square `A ⊗̂ A` is `A ⊗ A` and the sum is finite; for `k = ℂ⟦h⟧` and `I = (h)` the tensor square
is the `h`-adically completed one.

Convention: the element is defined for every linear map `S`, every element `R` of the completed square and every element `r`, as the product of `u` and `Ring.inverse r`; it is `0` when `r` is not invertible, and a ribbon element is invertible.

See more: habiro-le-unified-simple-lie p.15 -/
noncomputable def balancedElement (I : Ideal k) [IsAdicComplete I A] (S : A →ₗ[k] A)
    (R : AdicCompletion I (A ⊗[k] A)) (r : A) : A :=
  (AdicCompletion.ofLinearEquiv I A).symm (AdicCompletion.map I
    (TensorProduct.lift ((LinearMap.mul k A).flip.compl₁₂ LinearMap.id S)) R) * Ring.inverse r

end Hopf
