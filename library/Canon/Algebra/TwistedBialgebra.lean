import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Twisted bialgebras

Let `B` be an algebra over a commutative ring `R`, graded by an additive monoid `Γ` (in the
sources `Γ = ℕ[I]`), let `q` be a unit of `R` and let `b : Γ →+ Γ →+ ℤ` be a biadditive pairing
on degrees.
The tensor square `B ⊗[R] B` carries the twisted multiplication

`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-b |x₂| |x₁'|) • (x₁ * x₁') ⊗ (x₂ * x₂')`

on homogeneous elements.  A comultiplication `B → B ⊗[R] B` that is multiplicative for this
product makes `B` a twisted bialgebra: Lusztig's algebra `f` with its map `r`, its integral form,
and the Grothendieck ring of the Khovanov–Lauda–Rouquier algebras with the map induced by
restriction are of this kind.

## Main definitions

* `TwistedBialgebra.braiding q b ℬ`: the map `y ⊗ x ↦ q ^ (-b |y| |x|) • x ⊗ y`.
* `TwistedBialgebra.mul q b ℬ`: the twisted multiplication on `B ⊗[R] B`.
* `IsTwistedBialgebra q b ℬ Δ`: the comultiplication `Δ` makes the graded algebra `B` a
  `Γ`-graded twisted bialgebra.
-/

open scoped TensorProduct DirectSum

namespace TwistedBialgebra

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- The twisted exchange of the two factors of `B ⊗[R] B`: the `R`-linear map sending `y ⊗ x`
to `q ^ (-b μ ν) • x ⊗ y` for `y` of degree `μ` and `x` of degree `ν`. -/
noncomputable def braiding : B ⊗[R] B →ₗ[R] B ⊗[R] B :=
  (DirectSum.toModule R (Γ × Γ) (B ⊗[R] B) fun p =>
      ((q ^ (-b p.1 p.2) : Rˣ) : R) •
        (TensorProduct.map (ℬ p.2).subtype (ℬ p.1).subtype ∘ₗ
          (TensorProduct.comm R (ℬ p.1) (ℬ p.2)).toLinearMap)) ∘ₗ
    (TensorProduct.directSum R R (fun i => ℬ i) (fun i => ℬ i)).toLinearMap ∘ₗ
    TensorProduct.map (DirectSum.decomposeLinearEquiv ℬ).toLinearMap
      (DirectSum.decomposeLinearEquiv ℬ).toLinearMap

/-- The twisted multiplication on the tensor square `B ⊗[R] B` of a `Γ`-graded algebra: the
`R`-bilinear map with

`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-b μ ν) • (x₁ * x₁') ⊗ (x₂ * x₂')`

whenever `x₂` has degree `μ` and `x₁'` has degree `ν`.  Here `b μ ν` is the pairing `μ · ν` of
the two degrees, which is additive in each of them.

See more: khovanov-lauda-i p.36
Convention: the exponent is `-(μ · ν)`, as in the source; Lusztig's rule `v ^ (μ · ν)` is the case `q = v⁻¹`. -/
noncomputable def mul : B ⊗[R] B →ₗ[R] B ⊗[R] B →ₗ[R] B ⊗[R] B :=
  TensorProduct.curry
    (TensorProduct.map (LinearMap.mul' R B) (LinearMap.mul' R B) ∘ₗ
      (TensorProduct.tensorTensorTensorAssoc R B B B B).symm.toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map LinearMap.id (braiding q b ℬ)) LinearMap.id ∘ₗ
      (TensorProduct.tensorTensorTensorAssoc R B B B B).toLinearMap)

end TwistedBialgebra

/-- The comultiplication `Δ : B → B ⊗[R] B` makes the `Γ`-graded `R`-algebra `B` a `Γ`-graded
twisted bialgebra, for the unit `q` and the biadditive pairing `b` on degrees: `Δ` is
coassociative, it sends the part of degree `ν` into the sum of the `ℬ ν' ⊗ ℬ ν''` with
`ν' + ν'' = ν`, it is unital and multiplicative for the twisted multiplication
`TwistedBialgebra.mul q b ℬ` on `B ⊗[R] B`, and it has a counit: an algebra homomorphism
`ε : B → R` that vanishes in nonzero degrees with `(ε ⊗ id) ∘ Δ = id = (id ⊗ ε) ∘ Δ`.

See more: khovanov-lauda-i p.4
See more: khovanov-lauda-i p.36
See more: khovanov-lauda-i p.37
Convention: the counit is required to exist and is not part of the data; a counit is unique. -/
structure IsTwistedBialgebra {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ]
    [AddCommMonoid Γ] (b : Γ →+ Γ →+ ℤ) {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B)
    [GradedAlgebra ℬ] (Δ : B →ₗ[R] B ⊗[R] B) : Prop where
  /-- The comultiplication is coassociative. -/
  coassoc : (TensorProduct.assoc R B B B).toLinearMap ∘ₗ Δ.rTensor B ∘ₗ Δ = Δ.lTensor B ∘ₗ Δ
  /-- The comultiplication respects the grading. -/
  comul_mem : ∀ (ν : Γ) (x : B), x ∈ ℬ ν → Δ x ∈ ⨆ p : {p : Γ × Γ // p.1 + p.2 = ν},
    LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype)
  /-- The comultiplication is unital. -/
  comul_one : Δ 1 = 1 ⊗ₜ[R] 1
  /-- The comultiplication is multiplicative for the twisted product of the tensor square. -/
  comul_mul : ∀ x y : B, Δ (x * y) = TwistedBialgebra.mul q b ℬ (Δ x) (Δ y)
  /-- There is a counit. -/
  exists_counit : ∃ ε : B →ₐ[R] R, (∀ (ν : Γ) (x : B), ν ≠ 0 → x ∈ ℬ ν → ε x = 0) ∧
    ε.toLinearMap.rTensor B ∘ₗ Δ = TensorProduct.mk R R B 1 ∧
    ε.toLinearMap.lTensor B ∘ₗ Δ = (TensorProduct.mk R B R).flip 1
