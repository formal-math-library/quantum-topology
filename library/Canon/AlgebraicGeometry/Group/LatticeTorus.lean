import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The torus of a lattice

A lattice `Λ` (a free abelian group of finite rank) has a split algebraic torus
`X_Λ = Hom(Λ, 𝔾ₘ)`: the group scheme over the integers whose points with values in a field `F`
are the group homomorphisms from `Λ` to the non-zero elements of `F`. It is the spectrum of the
group algebra `ℤ[Λ]`; the group law is dual to the Hopf algebra structure in which the elements
of `Λ` are group-like, and Mathlib's functor `AlgebraicGeometry.hopfSpec` turns this commutative
Hopf algebra into a group scheme. The torus of the lattice `ℤ` is the multiplicative group `𝔾ₘ`,
the spectrum of `ℤ[T, T⁻¹]`. A homomorphism of lattices gives a homomorphism of tori in the
opposite direction; an element `v` of `Λ` gives in this way a character of the torus, evaluation
at `v`, and a homomorphism `a : Λ → ℤ`, an element of the dual lattice, gives a cocharacter, a
homomorphism from the multiplicative group to the torus.

## Main definitions

* `AlgebraicGeometry.torusOfLattice`: the group scheme `X_Λ` over `Spec ℤ`.
* `AlgebraicGeometry.latticeTorusDatum.character`: the character `X_v : X_Λ → 𝔾ₘ` of `v ∈ Λ`.
* `AlgebraicGeometry.latticeTorusDatum.cocharacter`: the cocharacter `φ_a : 𝔾ₘ → X_Λ` of
  `a : Λ → ℤ`.
* `AlgebraicGeometry.latticeTorusDatum`: the triple of the torus `X_Λ`, its characters and its
  cocharacters.
* `AlgebraicGeometry.torusOfRank`: the split torus `𝔾ₘ × ⋯ × 𝔾ₘ` with `n` factors.
-/

open CategoryTheory Opposite

namespace AlgebraicGeometry

/-- The torus `X_Λ = Hom(Λ, 𝔾ₘ)` of a lattice `Λ`, as a group scheme over the integers: the group
object in schemes over `Spec ℤ` given by the spectrum of the group algebra `ℤ[Λ]`, with the group
law dual to the Hopf algebra structure of `ℤ[Λ]`, in which the comultiplication, the counit and
the antipode send the basis element of `v ∈ Λ` to its tensor square, to `1` and to the basis
element of `-v`. Its points with values in a commutative ring `T` are the ring homomorphisms
`ℤ[Λ] → T`, that is the group homomorphisms from `Λ` to the units of `T`, multiplied pointwise;
for a field `F` these are the homomorphisms from `Λ` to the non-zero elements of `F`. For
`Λ = ℤ` this is the multiplicative group `𝔾ₘ`, the spectrum of `ℤ[T, T⁻¹]`.

The source takes for `Λ` a free abelian group of finite rank; here `Λ` is any abelian group (for
a finite cyclic group of order `m` the construction gives the group scheme of `m`-th roots of
unity, which is no torus).

See more: fock-goncharov-cluster-ensembles p.5 -/
noncomputable def torusOfLattice (Λ : Type) [AddCommGroup Λ] :
    Grp (Over (Spec (CommRingCat.of ℤ))) :=
  (hopfSpec (CommRingCat.of ℤ)).obj (op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ Λ)))

namespace torusOfLattice

/-- The homomorphism of tori `X_{Λ₂} → X_{Λ₁}` given by a homomorphism of lattices
`f : Λ₁ → Λ₂`: the rule `Λ ↦ X_Λ` is a contravariant functor. It is dual to the homomorphism of
Hopf algebras `ℤ[Λ₁] → ℤ[Λ₂]` sending the basis element of `v` to the basis element of `f v`;
on points it is composition with `f`. -/
noncomputable def map {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] (f : Λ₁ →+ Λ₂) :
    torusOfLattice Λ₂ ⟶ torusOfLattice Λ₁ :=
  (hopfSpec (CommRingCat.of ℤ)).map
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℤ f)).op

end torusOfLattice

namespace latticeTorusDatum

variable {Λ : Type} [AddCommGroup Λ]

/-- The character `X_v` of the torus `X_Λ` given by an element `v` of the lattice `Λ`: the
homomorphism of group schemes from `X_Λ` to the multiplicative group, the torus of the lattice
`ℤ`, given by the homomorphism `n ↦ n • v` from `ℤ` to `Λ`. On points it is evaluation at `v`:
a point `x`, a homomorphism from `Λ` to the units, goes to the unit `x v`. -/
noncomputable def character (v : Λ) : torusOfLattice Λ ⟶ torusOfLattice ℤ :=
  torusOfLattice.map (zmultiplesHom Λ v)

/-- The cocharacter `φ_a` of the torus `X_Λ` given by an element `a` of the dual lattice
`Hom(Λ, ℤ)`: the homomorphism of group schemes from the multiplicative group, the torus of the
lattice `ℤ`, to `X_Λ` given by the homomorphism `a` from `Λ` to `ℤ`. On points it sends a unit
`f` to the homomorphism `v ↦ f ^ a v`. -/
noncomputable def cocharacter (a : Λ →+ ℤ) : torusOfLattice ℤ ⟶ torusOfLattice Λ :=
  torusOfLattice.map a

end latticeTorusDatum

/-- The torus of a lattice `Λ` with its characters and its cocharacters, as a triple. The first
component is the torus `X_Λ = Hom(Λ, 𝔾ₘ)`, the group scheme `AlgebraicGeometry.torusOfLattice Λ`
over the integers. The second sends an element `v` of `Λ` to the character `X_v`, a
homomorphism of group schemes from `X_Λ` to the multiplicative group, which on points is
evaluation at `v`. The third sends an element `a` of the dual lattice `Hom(Λ, ℤ)`, the group of
homomorphisms from `Λ` to `ℤ`, to the cocharacter `φ_a`, a homomorphism of group schemes from
the multiplicative group to `X_Λ`, which on points sends a unit `f` to the homomorphism
`v ↦ f ^ a v`.

The source takes for `Λ` a free abelian group of finite rank; here `Λ` is any abelian group.

See more: fock-goncharov-cluster-ensembles p.5
See more: fock-goncharov-cluster-ensembles p.6 -/
noncomputable def latticeTorusDatum (Λ : Type) [AddCommGroup Λ] :
    Σ X : Grp (Over (Spec (CommRingCat.of ℤ))),
      (Λ → (X ⟶ torusOfLattice ℤ)) × ((Λ →+ ℤ) → (torusOfLattice ℤ ⟶ X)) :=
  ⟨torusOfLattice Λ, latticeTorusDatum.character, latticeTorusDatum.cocharacter⟩

/-- The split algebraic torus of rank `n` over the integers, the product `𝔾ₘ × ⋯ × 𝔾ₘ` of `n`
copies of the multiplicative group: the torus `AlgebraicGeometry.torusOfLattice` of the lattice
`ℤ ^ n`, whose ring of functions is the ring of Laurent polynomials in `n` variables with integer
coefficients. Its points with values in a commutative ring are the `n`-tuples of units, multiplied
componentwise.

See more: fock-goncharov-cluster-ensembles p.3 -/
noncomputable def torusOfRank (n : ℕ) : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  torusOfLattice (Fin n →₀ ℤ)

end AlgebraicGeometry
