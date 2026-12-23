/-
The left adjoint action of a Hopf algebra on itself.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The adjoint action of a Hopf algebra

For a Hopf algebra `A` over `R` with coproduct `Δ x = ∑ x₁ ⊗ x₂` and antipode `S`:

* `Hopf.adjoint R x y = ∑ x₁ * y * S x₂`, the left adjoint action of `x` on `y`, as a bilinear map;
* `Hopf.IsAdInvariant R f`: the linear functional `f` on `A` satisfies
  `f (adjoint R x y) = ε x * f y`.

First properties (it is an action, group-like elements act by conjugation, the invariant elements
are the central ones) are in `Canon.Lemmas.Hopf.Adjoint`.
-/

open HopfAlgebra

namespace Hopf

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The left *adjoint action* of a Hopf algebra `A` on itself, as an `R`-bilinear map: for
`Δ x = ∑ x₁ ⊗ x₂`, the element `x` acts on `y` by `∑ x₁ * y * S x₂`. Concretely the product map is
applied to the image of `Δ x` under `(a ↦ a * y) ⊗ S`.

See more: habiro-le-unified-simple-lie p.18, habiro-bottom-tangles p.42 -/
noncomputable def adjoint : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y => LinearMap.mul' R A
      (TensorProduct.map (LinearMap.mulRight R y) (antipode R) (Coalgebra.comul x)))
    (fun x x' y => by simp only [map_add])
    (fun c x y => by simp only [map_smul])
    (fun x y y' => by
      have h : LinearMap.mulRight R (y + y') =
          LinearMap.mulRight R y + LinearMap.mulRight R y' := by
        ext a; simp [mul_add]
      rw [h, TensorProduct.map_add_left, LinearMap.add_apply, map_add])
    (fun c x y => by
      have h : LinearMap.mulRight R (c • y) = c • LinearMap.mulRight R y := by
        ext a; simp
      rw [h, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul])

/-- A linear functional `f` on a Hopf algebra `A` is invariant under the adjoint action when
`f (adjoint R x y) = ε x * f y` for all `x` and `y`: it is a homomorphism from the adjoint module
to the trivial one.

See more: habiro-le-unified-simple-lie p.20 -/
def IsAdInvariant (f : A →ₗ[R] R) : Prop :=
  ∀ x y : A, f (adjoint R x y) = Coalgebra.counit (R := R) x * f y

end Hopf
