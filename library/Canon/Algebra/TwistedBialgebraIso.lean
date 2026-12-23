/-
Isomorphisms of graded twisted bialgebras.
-/
import Canon.Algebra.TwistedBialgebra

/-!
# Isomorphisms of twisted bialgebras

A `Γ`-graded module `⨁ n, K n` is often a twisted bialgebra by maps given degree by degree: a
unit in `K 0`, products `K m ⊗ K n → K (m + n)` and coproducts `K (m + n) → K m ⊗ K n`, as the
Grothendieck groups of a family of algebras are by induction and restriction.

## Main definitions

* `IsTwistedBialgebraIso q b ℬ Δ one mul comul Φ`: the linear equivalence `Φ : ⨁ n, K n ≃ B` is
  an isomorphism of twisted bialgebras onto `(B, Δ)`.
-/

open scoped TensorProduct DirectSum

/-- `Φ` is an isomorphism of `Γ`-graded twisted bialgebras from `⨁ n, K n`, with the unit `one`,
the products `mul m n` and the coproducts `comul m n`, onto the twisted bialgebra `B` with the
comultiplication `Δ`: it preserves degrees and carries the unit, the products and the coproducts
to those of `B`.

See more: khovanov-qi-approach-categorification-some p.56
See more: khovanov-lauda-i p.4
Convention: the source bialgebra is given by the homogeneous components of its structure maps; its axioms follow from those of `B`. -/
structure IsTwistedBialgebraIso {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ]
    [AddCommMonoid Γ] (b : Γ →+ Γ →+ ℤ) {B : Type*} [Ring B] [Algebra R B]
    (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ] (Δ : B →ₗ[R] B ⊗[R] B) {K : Γ → Type*}
    [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)] (one : K 0)
    (mul : ∀ m n, K m →ₗ[R] K n →ₗ[R] K (m + n))
    (comul : ∀ m n, K (m + n) →ₗ[R] K m ⊗[R] K n) (Φ : (⨁ n, K n) ≃ₗ[R] B) : Prop where
  /-- The target is a twisted bialgebra. -/
  isTwistedBialgebra : IsTwistedBialgebra q b ℬ Δ
  /-- Degrees are preserved. -/
  map_mem : ∀ n x, Φ (DirectSum.lof R Γ K n x) ∈ ℬ n
  /-- The unit goes to the unit. -/
  map_one : Φ (DirectSum.lof R Γ K 0 one) = 1
  /-- Products go to products. -/
  map_mul : ∀ m n x y, Φ (DirectSum.lof R Γ K (m + n) (mul m n x y)) =
    Φ (DirectSum.lof R Γ K m x) * Φ (DirectSum.lof R Γ K n y)
  /-- The component in degrees `m` and `n` of the comultiplication goes to `comul m n`. -/
  map_comul : ∀ m n x,
    TensorProduct.map (DirectSum.component R Γ K m ∘ₗ Φ.symm.toLinearMap)
        (DirectSum.component R Γ K n ∘ₗ Φ.symm.toLinearMap)
        (Δ (Φ (DirectSum.lof R Γ K (m + n) x))) = comul m n x
