/-
Pivotal elements of a Hopf algebra, and the quantum trace and quantum dimension of its
representations.
-/
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.LinearAlgebra.Trace

/-!
# Pivotal elements, quantum trace and quantum dimension

Let `A` be a Hopf algebra over a commutative (semi)ring `R`, with antipode `S`.

* `Hopf.IsPivotalElem R g`: `g` is group-like and `S (S x) = g * x * g⁻¹` for all `x`,
  the inverse of a group-like element being its antipode.
* `Hopf.quantumTraceB ρ g f = Tr (ρ g ∘ f)` for a representation `ρ` of `A` on a finite free
  `R`-module `V` and an `R`-linear endomorphism `f` of `V`.
* `Hopf.quantumDim ρ g = Tr (ρ g)`, the quantum trace of the identity.
* `Hopf.quantumCharacter ρ g`, the linear functional `x ↦ Tr (ρ (g * x))` on `A`.
* `Hopf.IsSphericalElem R w`: a pivotal element whose quantum trace agrees with that of its
  inverse on every endomorphism of every representation (Barrett–Westbury).

A representation of `A` on `V` is an algebra homomorphism `ρ : A →ₐ[R] Module.End R V`; an
`A`-module structure on `V` compatible with that of `R` gives one, `Algebra.lsmul R R V`.
-/

open HopfAlgebra

namespace Hopf

section Pivotal

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A *pivotal element* of a Hopf algebra `A` over `R` with antipode `S`: an element `g` that is
group-like (`Δ g = g ⊗ g`, `ε g = 1`) and whose conjugation is the square of the antipode,
`S (S x) = g * x * g⁻¹` for every `x`. The inverse of a group-like element is its antipode, so
`g⁻¹` is written `S g`. For a ribbon Hopf algebra the balanced element `u v⁻¹` is of this kind;
for an involutory one, `1` is.

Convention: the inverse of a group-like element of a Hopf algebra is its antipode, so `g⁻¹` is written `S g`.

See more: dsps-dualizable-tensor-categories p.85 -/
structure IsPivotalElem (g : A) : Prop where
  /-- `g` is group-like. -/
  isGroupLikeElem : IsGroupLikeElem R g
  /-- The square of the antipode is conjugation by `g`. -/
  antipode_antipode : ∀ x : A, antipode R (antipode R x) = g * x * antipode R g

end Pivotal

section Trace

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V] [Module R V]

/-- The *quantum trace* of an `R`-linear endomorphism `f` of a finite free `R`-module `V` carrying
a representation `ρ` of `A`, taken at an element `g` of `A`: the trace of `ρ g ∘ f`. It is meant
for a pivotal element `g` of a Hopf algebra (for a ribbon Hopf algebra, the balanced element), and
then the functional `x ↦ quantumTraceB ρ g (ρ x)` on `A` is the quantum trace `x ↦ Tr_V (g x)` of the
sources.

Convention: the formula uses no law of `g`, so `g` is any element of an `R`-algebra `A` and `f` any `R`-linear endomorphism; the sources' trace is the value at the element `w` of a spherical Hopf algebra, more generally a group-like `g` whose conjugation is the square of the antipode, and an `A`-linear `f`.

See more: barrett-westbury-pl-invariants p.25 -/
noncomputable def quantumTraceB [Module.Free R V] [Module.Finite R V]
    (ρ : A →ₐ[R] Module.End R V) (g : A) (f : Module.End R V) : R :=
  LinearMap.trace R V (ρ g ∘ₗ f)

/-- The *quantum dimension* of a representation `ρ` of `A` on a finite free `R`-module, taken at
an element `g` of `A`: the quantum trace of the identity, that is, the trace of `ρ g`.

Convention: the formula uses no law of `g`, so `g` is any element of an `R`-algebra `A`; the quantum dimension of the sources is the value at a group-like `g` whose conjugation is the square of the antipode, which is `q^{2ρ}` in the quantum group of the cited page.

See more: sawin-roots-of-unity p.9 -/
noncomputable def quantumDim [Module.Free R V] [Module.Finite R V]
    (ρ : A →ₐ[R] Module.End R V) (g : A) : R :=
  quantumTraceB ρ g LinearMap.id

/-- The quantum trace in a representation, as a linear functional on the algebra: for a
representation `ρ` on a finite free `R`-module `V` of a Hopf algebra `A` with a pivotal element `g`
it is `x ↦ Tr_V (ρ (g * x))`, an ad-invariant functional; for a ribbon Hopf algebra `g` is the
balancing element `u v⁻¹`. Its value at `x` is `quantumTraceB ρ g (ρ x)`.

Convention: a generalisation: the formula uses no law of `g`, so it is defined for any element
`g` of any `R`-algebra, and at a group-like `g` of a Hopf algebra with `S²` conjugation by `g` it
is the source's quantum trace; the laws are asked where they are used, as for ad-invariance.

See more: habiro-le-unified-simple-lie p.18 -/
noncomputable def quantumCharacter [Module.Free R V] [Module.Finite R V]
    (ρ : A →ₐ[R] Module.End R V) (g : A) : A →ₗ[R] R :=
  LinearMap.trace R V ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.mul R A g

end Trace

section Spherical

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A *spherical element* of a Hopf algebra `A` over `R`: a pivotal element `w` such that, for
every representation `ρ` of `A` on a module `Rⁿ` and every endomorphism `θ` of `Rⁿ` commuting with
the action of `A`, the quantum traces of `θ` at `w` and at `w⁻¹ = S w` agree. The pair `(A, w)` is
then a spherical Hopf algebra.

Convention: the modules are the coordinate modules `Rⁿ`, to which every finite free `R`-module is isomorphic; over a field these are all the finite-dimensional modules.

See more: barrett-westbury-pl-invariants p.24 -/
structure IsSphericalElem (w : A) : Prop extends IsPivotalElem R w where
  /-- Left and right quantum traces agree on endomorphisms of representations. -/
  quantumTrace_eq : ∀ (n : ℕ) (ρ : A →ₐ[R] Module.End R (Fin n → R)) (θ : Module.End R (Fin n → R)),
    (∀ a : A, θ ∘ₗ ρ a = ρ a ∘ₗ θ) → quantumTraceB ρ w θ = quantumTraceB ρ (antipode R w) θ

end Spherical

end Hopf
