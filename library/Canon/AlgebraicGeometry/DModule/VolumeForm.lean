import Canon.AlgebraicGeometry.DModule.Transfer
import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The formal adjoint of a volume form

Let `X = Spec A` be smooth over `k`. Its vector fields are the derivations of `A`, and a form of
degree `n` is an alternating `n`-linear form on vector fields. A volume form `ω` generates the
forms of top degree freely. The differential operators act on forms of top degree from the right:
a function multiplies a form, and a vector field `θ` acts by minus the Lie derivative. Written in
terms of `ω` this action is an anti-automorphism `P ↦ ᵗP` of the ring of differential operators,
the formal adjoint: `(f ω) · P = ᵗP(f) ω`.
-/

noncomputable section

open ClassicalLanglands MulOpposite

namespace ComplementaryLemmas.DirectImage

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The derivations of an algebra act on it by a flat connection. -/
theorem isFlatConnection_derivation : IsFlatConnection A (Derivation k A A) A where
  smul_lie _ _ _ := rfl
  lie_smul θ a b := by
    rw [smul_eq_mul, LieRinehartRing.leibniz_mul_right, smul_eq_mul, smul_eq_mul, add_comm]

attribute [local instance] isFlatConnection_derivation

/-- An isomorphism `t` of the opposite of `D_A` with `D_A` is the formal adjoint of a volume form
`ω` on `Spec A`: the degree of `ω` is the rank of the module of vector fields, each form of this
degree is a unique multiple of `ω`, and a vector field `θ` takes `ω` to `t(θ)(1) ω = -L_θ ω`. -/
def IsFormalAdjoint (t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A) : Prop :=
  ∃ ω : Derivation k A A [⋀^Fin (Module.finrank A (Derivation k A A))]→ₗ[A] A,
    (Function.Bijective fun a : A => a • ω) ∧
      ∀ (θ : Derivation k A A) (P : Algebra.diffOp k A), (∀ a, P.1 a = θ a) →
        (t (op P)).1 1 • ω = -DeRhamForm.lieDeriv _ θ ω

end ComplementaryLemmas.DirectImage
