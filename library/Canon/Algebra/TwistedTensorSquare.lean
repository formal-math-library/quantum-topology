/-
The twisted tensor square of a graded algebra.
-/
import Canon.Algebra.TwistedBialgebra
import Canon.Lemmas.Algebra.TwistedBialgebra

/-!
# The twisted tensor square of a graded algebra

Let `B` be an algebra over a commutative ring `R`, graded by an additive monoid `Γ`, let `q` be
a unit of `R` and let `b` be a biadditive pairing on `Γ` with integer values, written
`μ · ν`.  The twisted tensor square of `B` is the `R`-module `B ⊗[R] B` with the multiplication

`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(|x₂| · |x₁'|)) • (x₁ * x₁') ⊗ (x₂ * x₂')`

on tensors of homogeneous elements, and with the unit `1 ⊗ 1`.  In the sources `B` is the
Grothendieck group of the Khovanov–Lauda–Rouquier algebras of a Cartan datum, over
`ℤ[q, q⁻¹]` and graded by `ℕ[I]`, with the product induced by induction and the pairing of the
Cartan datum.

## Main definitions

* `TwistedBialgebra.TensorSquare q b ℬ`: the carrier, a copy of `B ⊗[R] B`, with the linear
  equivalence `TwistedBialgebra.TensorSquare.of` from the tensor product.
* `TwistedBialgebra.TensorSquare.instAlgebra`: the twisted tensor square as an `R`-algebra; its
  ring structure is `TwistedBialgebra.TensorSquare.ring`.
-/

open scoped TensorProduct

namespace TwistedBialgebra

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- The carrier of the twisted tensor square of the graded algebra `B`: a copy of
`B ⊗[R] B`. -/
@[nolint unusedArguments]
def TensorSquare (_q : Rˣ) (_b : Γ →+ Γ →+ ℤ) (_ℬ : Γ → Submodule R B) : Type _ :=
  B ⊗[R] B

namespace TensorSquare

/-- The twisted tensor square is an abelian group under the addition of `B ⊗[R] B`. -/
noncomputable instance addCommGroup : AddCommGroup (TensorSquare q b ℬ) :=
  inferInstanceAs (AddCommGroup (B ⊗[R] B))

/-- The twisted tensor square is an `R`-module as `B ⊗[R] B` is. -/
noncomputable instance module : Module R (TensorSquare q b ℬ) :=
  inferInstanceAs (Module R (B ⊗[R] B))

/-- The element of the twisted tensor square that an element of `B ⊗[R] B` is, as an `R`-linear
equivalence. -/
def of : B ⊗[R] B ≃ₗ[R] TensorSquare q b ℬ :=
  LinearEquiv.refl R (B ⊗[R] B)

/-- The ring structure of the twisted tensor square: the product of `s` and `t` is
`TwistedBialgebra.mul q b ℬ s t` and the unit is `1 ⊗ 1`. -/
noncomputable instance ring : Ring (TensorSquare q b ℬ) where
  __ := addCommGroup q b ℬ
  mul s t := of q b ℬ (mul q b ℬ ((of q b ℬ).symm s) ((of q b ℬ).symm t))
  one := of q b ℬ (1 ⊗ₜ[R] 1)
  mul_assoc := mul_assoc q b ℬ
  one_mul := one_mul q b ℬ
  mul_one := mul_one q b ℬ
  left_distrib s t u := map_add (mul q b ℬ s) t u
  right_distrib s t u := LinearMap.map_add₂ (mul q b ℬ) s t u
  zero_mul t := LinearMap.map_zero₂ (mul q b ℬ) t
  mul_zero s := map_zero (mul q b ℬ s)

/-- The twisted tensor square of a `Γ`-graded `R`-algebra `B`, for a unit `q` of `R` and a
biadditive pairing `μ · ν = b μ ν` on `Γ` with integer values: the `R`-algebra on the `R`-module
`B ⊗[R] B` whose multiplication is `R`-bilinear with

`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(μ · ν)) • (x₁ * x₁') ⊗ (x₂ * x₂')`

whenever `x₂` has degree `μ` and `x₁'` has degree `ν`, and whose unit is `1 ⊗ 1`.  Lusztig's
rule `v ^ (μ · ν)` is the case `q = v⁻¹`. -/
noncomputable instance instAlgebra : Algebra R (TensorSquare q b ℬ) :=
  Algebra.ofModule (fun r s t => LinearMap.map_smul₂ (mul q b ℬ) r s t)
    (fun r s t => map_smul (mul q b ℬ s) r t)

end TensorSquare

end TwistedBialgebra
