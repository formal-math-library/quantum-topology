import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Positive varieties and their semifields of positive rational functions

A positive variety is an irreducible scheme over the rational numbers with a positive atlas: a
family of birational isomorphisms from split algebraic tori, regular outside positive divisors
and related by positive rational maps. The rational functions on the variety which are positive
in the coordinates of a chart form its positive semifield.

## Main definitions

* `AlgebraicGeometry.PositiveVariety`: an irreducible scheme over `ℚ` with a positive atlas.
* `AlgebraicGeometry.PositiveVariety.positiveSemifield`: the set `ℚ₊(X)` of positive rational
  functions on a positive variety `X`.
-/

open CategoryTheory AddMonoidAlgebra

namespace AlgebraicGeometry

/-- The rational function on `X` given by a sum of characters of a torus and a chart `ψ`, a
birational isomorphism to the irreducible scheme `X` from the split torus `H` over `ℚ` with
group of characters `Λ`, the spectrum of `ℚ[Λ]`. An element `a` of `ℕ[Λ]` is a finite sum of
characters of `H` with natural numbers as coefficients, a regular function on `H`; its image
is the rational function `a ∘ ψ⁻¹` on `X`, the pullback of `a` by the inverse of the chart. It
is the value of `a` at the point of `H` with values in the field of rational functions of `X`
at which `ψ⁻¹` takes the generic point of `X`. -/
noncomputable def Scheme.PartialIso.characterSum {Λ : Type} [AddCommGroup Λ] {X : Scheme.{0}}
    [IrreducibleSpace X] (ψ : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).PartialIso X) :
    AddMonoidAlgebra ℕ Λ →+* X.functionField :=
  (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) (S := X.functionField)
    ψ.symm.toRationalMap.fromFunctionField).hom.comp (mapRingHom Λ (Nat.castRingHom ℚ))

/-- A **positive variety** over `ℚ`: an irreducible scheme `X` over `ℚ` with a positive atlas.
The atlas has a non-empty set of charts. The chart `α` is a birational isomorphism `ψ_α` to `X`
from a split algebraic torus `H_α` over `ℚ`: the spectrum of the group algebra `ℚ[Λ_α]` of a
free abelian group `Λ_α` of finite rank, whose elements are the characters of `H_α`. Two laws
hold.

* Each `ψ_α` is regular outside a positive divisor of `H_α`: it is defined at every point of
  `H_α` at which some non-empty sum of characters, with positive integers as coefficients, does
  not vanish.
* Each transition map `ψ_β⁻¹ ∘ ψ_α` from `H_α` to `H_β` is a positive rational map: every
  character of `H_β`, as a rational function on `X`, is in the chart `α` a quotient of two
  non-empty sums of characters of `H_α` with positive integers as coefficients.

See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.16
Convention: a birational isomorphism is Mathlib's `Scheme.PartialIso`, an isomorphism of dense open subschemes; a positive divisor is the zero locus of a quotient of sums of characters, so a chart regular outside one is a chart defined wherever some non-empty sum of characters is non-zero. -/
structure PositiveVariety where
  /-- The irreducible scheme `X`. -/
  scheme : Scheme.{0}
  [irreducibleSpace : IrreducibleSpace scheme]
  /-- The morphism to the spectrum of `ℚ` which makes `X` a scheme over `ℚ`. -/
  structureMap : scheme ⟶ Spec (CommRingCat.of ℚ)
  /-- The set of charts of the atlas. -/
  Chart : Type
  [nonempty : Nonempty Chart]
  /-- The group of characters `Λ_α` of the torus `H_α` of the chart `α`. -/
  Lattice : Chart → Type
  [addCommGroup : ∀ α, AddCommGroup (Lattice α)]
  [free : ∀ α, Module.Free ℤ (Lattice α)]
  [finite : ∀ α, Module.Finite ℤ (Lattice α)]
  /-- The chart `ψ_α`, a birational isomorphism from the torus `H_α` to `X`. -/
  chart : ∀ α, (Spec (CommRingCat.of (AddMonoidAlgebra ℚ (Lattice α)))).PartialIso scheme
  /-- The chart `ψ_α` is defined wherever some non-empty sum of characters of `H_α` does not
  vanish. -/
  exists_basicOpen_le_domain : ∀ α, ∃ g : AddMonoidAlgebra ℕ (Lattice α), g ≠ 0 ∧
    PrimeSpectrum.basicOpen (mapRingHom (Lattice α) (Nat.castRingHom ℚ) g) ≤
      (chart α).toRationalMap.domain
  /-- Every character of `H_β` is in the chart `α` a quotient of two non-empty sums of
  characters of `H_α`. -/
  exists_characterSum_mul_eq : ∀ α β (v : Lattice β), ∃ a b : AddMonoidAlgebra ℕ (Lattice α),
    a ≠ 0 ∧ b ≠ 0 ∧
      (chart β).characterSum (single v 1) * (chart α).characterSum b = (chart α).characterSum a

namespace PositiveVariety

variable (X : PositiveVariety)

/-- The scheme of a positive variety is irreducible. -/
instance instIrreducibleSpaceScheme : IrreducibleSpace X.scheme :=
  X.irreducibleSpace

/-- The atlas of a positive variety has a chart. -/
instance instNonemptyChart : Nonempty X.Chart :=
  X.nonempty

/-- The characters of the torus of a chart form an abelian group. -/
instance instAddCommGroupLattice (α : X.Chart) : AddCommGroup (X.Lattice α) :=
  X.addCommGroup α

/-- The group of characters of the torus of a chart is free. -/
instance instFreeLattice (α : X.Chart) : Module.Free ℤ (X.Lattice α) :=
  X.free α

/-- The group of characters of the torus of a chart is of finite rank. -/
instance instFiniteLattice (α : X.Chart) : Module.Finite ℤ (X.Lattice α) :=
  X.finite α

end PositiveVariety

/-- The **positive semifield** `ℚ₊(X)` of a positive variety `X`: the set of the rational
functions `f` on `X` whose pullback `f ∘ ψ_α` to the torus `H_α` of some chart `α` is a positive
rational function, a quotient of two non-empty sums of characters of `H_α` with positive
integers as coefficients. As the transition maps are positive, the chart does not matter: the
condition holds in one chart if and only if it holds in every chart. The set is closed under
the sum, the product and the quotient of rational functions, and it does not contain zero.

See more: fock-goncharov-moduli-local-systems p.19
See more: fock-goncharov-moduli-local-systems p.19
Convention: `f ∘ ψ_α` is the quotient of the sums of characters `a` and `b` exactly when `f` is the quotient of the rational functions `a ∘ ψ_α⁻¹` and `b ∘ ψ_α⁻¹` on `X`, the values of `characterSum`; the condition is stated in this form, as `f · (b ∘ ψ_α⁻¹) = a ∘ ψ_α⁻¹`. -/
def PositiveVariety.positiveSemifield (X : PositiveVariety) : Set X.scheme.functionField :=
  {f | ∃ (α : X.Chart) (a b : AddMonoidAlgebra ℕ (X.Lattice α)), a ≠ 0 ∧ b ≠ 0 ∧
    f * (X.chart α).characterSum b = (X.chart α).characterSum a}

end AlgebraicGeometry
