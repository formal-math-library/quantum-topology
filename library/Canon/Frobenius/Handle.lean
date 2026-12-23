/-
The handle element of a Frobenius algebra.
-/
import Canon.Frobenius.Basic

/-!
# The handle element of a Frobenius algebra

In a Frobenius algebra `A` with product `μ` and coproduct `Δ`, the element `μ (Δ 1)` is called
the handle element, or Euler class.  In the two-dimensional field theory attached to a
commutative Frobenius algebra it is the vector assigned to the torus with one outgoing boundary
circle, and the closed surface of genus `g` is assigned the scalar `ε (h ^ g)`, where `ε` is the
counit.

## Main definition

* `FrobeniusAlgebra.handleElement R A`: the element `μ (Δ 1)` of `A`.
-/

open scoped TensorProduct

namespace FrobeniusAlgebra

/-- The **handle element** (Euler class) of a Frobenius algebra `A` over `R`, whose counit `ε` is
the trace and whose coproduct `Δ` is the one determined by the non-degenerate form
`(a, b) ↦ ε (a * b)`: the product `μ (Δ 1)` of the two legs of the coproduct of the identity.
If `Δ 1 = ∑ xᵢ ⊗ yᵢ`, that is if `(xᵢ)` and `(yᵢ)` are dual for this form, then it is
`∑ xᵢ * yᵢ`; for a semisimple algebra with orthogonal idempotents `Pᵢ` of traces `θᵢ` it is
`∑ θᵢ⁻¹ • Pᵢ`.

See more: teleman-five-lectures-tft p.3
Convention: `R` may be any commutative semiring, and `A` any Frobenius algebra over it, commutative or not; when the counit is not symmetric the first leg of `Δ 1` is multiplied on the left. -/
noncomputable def handleElement (R : Type*) (A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] : A :=
  LinearMap.mul' R A (Coalgebra.comul (1 : A))

end FrobeniusAlgebra
