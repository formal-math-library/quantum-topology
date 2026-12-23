import Canon.Lemmas.AlgebraicGeometry.LatticeAlgebra
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing

/-!
# Positive divisors on a split torus

A split algebraic torus over `ℚ` with group of characters `Λ`, a free abelian group of finite
rank, is the spectrum of the group algebra `ℚ[Λ]`; its characters are the basis elements of
`ℚ[Λ]`, and for `Λ = ℤ ^ N` it is the product of `N` copies of the multiplicative group. A
rational function on the torus is positive when it is a quotient of two sums of characters, and
a divisor on the torus is positive when it is the divisor of a positive rational function.

## Main definitions

* `AlgebraicGeometry.SplitTorus.IsCharacterSum`: a regular function on the torus which is a sum
  of characters.
* `AlgebraicGeometry.SplitTorus.IsPositiveFunction`: a positive rational function on the torus.
* `AlgebraicGeometry.SplitTorus.IsPositiveDivisor`: a positive divisor on the torus.
-/

open CategoryTheory

namespace AlgebraicGeometry.SplitTorus

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The field of rational functions of the torus `Spec ℚ[Λ]` as an algebra over the ring `ℚ[Λ]`
of its regular functions. -/
noncomputable local instance :
    Algebra (AddMonoidAlgebra ℚ Λ) (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField :=
  instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))

/-- A regular function on the split torus with group of characters `Λ`, an element of the group
algebra `ℚ[Λ]`, is a **sum of characters** when it is a linear combination of characters whose
coefficients are positive integers: it is not zero and each of its coefficients is a natural
number. The character of `v ∈ Λ` is the basis element `single v 1`. -/
def IsCharacterSum (f : AddMonoidAlgebra ℚ Λ) : Prop :=
  f ≠ 0 ∧ ∀ v, ∃ n : ℕ, f.coeff v = n

/-- A rational function on the split torus with group of characters `Λ` is **positive** when it
is a quotient `f₁ / f₂` of two sums of characters. -/
def IsPositiveFunction (f : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField) : Prop :=
  ∃ f₁ f₂ : AddMonoidAlgebra ℚ Λ, IsCharacterSum Λ f₁ ∧ IsCharacterSum Λ f₂ ∧
    f = algebraMap (AddMonoidAlgebra ℚ Λ) _ f₁ / algebraMap (AddMonoidAlgebra ℚ Λ) _ f₂

/-- A **positive divisor** on a split algebraic torus `H` over `ℚ`. Here `Λ` is the group of
characters of `H`, a free abelian group of finite rank `N`, so that `H` is the spectrum of the
group algebra `ℚ[Λ]`, isomorphic to the product of `N` copies of the multiplicative group (and
equal to it for `Λ = ℤ ^ N`). A divisor on `H`, an algebraic cycle with integer coefficients
which vanishes away from the points of codimension one, is positive when it is the divisor of a
positive rational function `f` on `H`: its coefficient at every point `z` of codimension one is
the order of vanishing of `f` at `z`. A rational function is positive when it is a quotient
`f₁ / f₂` in which `f₁` and `f₂` are linear combinations of characters of `H` with positive
integer coefficients. A cycle with a non-zero coefficient at a point which is not of
codimension one is no divisor, and is not a positive divisor.

See more: fock-goncharov-moduli-local-systems p.15
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.15
See more: fock-goncharov-cluster-ensembles p.3
Convention: the torus is `Spec ℚ[Λ]` for its group of characters `Λ`; a divisor is an algebraic cycle with integer coefficients supported at points of codimension one, and the divisor of `f` has the coefficient `Scheme.ord f z` at such a point `z`. -/
def IsPositiveDivisor
    (D : AlgebraicCycle (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) ℤ) : Prop :=
  (∀ z, D z ≠ 0 → Order.coheight z = 1) ∧
    ∃ f, IsPositiveFunction Λ f ∧ ∀ z, Order.coheight z = 1 → D z = Scheme.ord f z

end AlgebraicGeometry.SplitTorus
