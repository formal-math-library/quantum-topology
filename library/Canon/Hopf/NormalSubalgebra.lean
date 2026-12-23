/-
Normal subalgebras of a Hopf algebra.
-/
import Canon.Hopf.Adjoint

/-!
# Normal subalgebras

For a Hopf algebra `A` with `Δ x = ∑ x₁ ⊗ x₂` and antipode `S`, the right adjoint action is
`y ↦ ∑ S x₁ * y * x₂`.  A subalgebra is normal when it is stable under both adjoint actions of
`A` on itself.

## Main definitions

* `Hopf.adjointRight R x y = ∑ S x₁ * y * x₂`.
* `Hopf.IsNormalSubalgebra K`: `K` is stable under the left and the right adjoint action.
-/

open HopfAlgebra

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

variable (R) in
/-- The right adjoint action `x, y ↦ ∑ S x₁ * y * x₂` of a Hopf algebra on itself. -/
noncomputable def adjointRight (x y : A) : A :=
  LinearMap.mul' R A
    (TensorProduct.map (LinearMap.mulRight R y ∘ₗ antipode R) LinearMap.id (Coalgebra.comul x))

/-- A subalgebra `K` of a Hopf algebra `A` is **normal** when it is stable under the left and
under the right adjoint action of `A`: `∑ x₁ y S x₂ ∈ K` and `∑ S x₁ y x₂ ∈ K` for all `x` in
`A` and `y` in `K`.

See more: standard textbooks
Convention: both one-sided conditions are asked, as in Montgomery's book; `K` is any subalgebra, and a normal Hopf subalgebra is a Hopf subalgebra with this property. -/
def IsNormalSubalgebra (K : Subalgebra R A) : Prop :=
  ∀ (x : A), ∀ y ∈ K, adjoint R x y ∈ K ∧ adjointRight R x y ∈ K

end Hopf
