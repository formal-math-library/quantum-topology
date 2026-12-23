/-
The Alexander module of a group with a surjection onto a commutative group, and the multivariable
Alexander polynomials of a link in the 3-sphere.
-/
import Canon.Alexander.Module
import Canon.Knot.PeripheralPair

/-!
# Multivariable Alexander modules and polynomials

Let `G` be a group and `ψ : G → A` a surjective homomorphism onto a commutative group, written
additively.  The group `G` acts by conjugation on the abelianised kernel of `ψ`, and the kernel
acts trivially, so the abelianised kernel is a module over the group ring `ℤ[A]`: the Alexander
module of `(G, ψ)`.  For `A = ℤ` this is the module `Alexander.Module` in one variable.  For the
group `G` of a link with `n` numbered and directed components and the homomorphism to `ℤⁿ` that
counts the meridians of each component, `ℤ[A]` is the ring of Laurent polynomials in `n`
variables, the module is the form in which the first homology of the universal abelian covering
of the link complement is taken, and its orders are the multivariable Alexander polynomials of
the link.

## Main definitions

* `Alexander.MultiModule ψ hψ`: the Alexander module of `(G, ψ)`, a module over `ℤ[A]`.
* `Knot.Link.IsMultivariableAlexanderPolynomial L Δ`: the Laurent polynomial `Δ` in `n` variables
  is a multivariable Alexander polynomial of the link `L` with `n` components in the 3-sphere.
* `Knot.Link.IsSymmetrizedAlexanderPolynomial L Δ`: `Δ`, a Laurent polynomial in the square roots
  of the variables, is a multivariable Alexander polynomial of `L` normalised to be symmetric up
  to sign under the inversion of all variables.
-/

open scoped Manifold
open Metric

namespace Alexander

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

/-- The action of the commutative group `A` on the abelianised kernel of a surjection `ψ` of `G`
onto it: `ψ g` acts as conjugation by `g`. -/
noncomputable def multiDeckAction (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ) :
    Multiplicative A →* Module.End ℤ (Additive (Abelianization ψ.ker)) :=
  (QuotientGroup.lift ψ.ker (conjAb ψ.ker)
      fun _ hk => MonoidHom.mem_ker.mpr (conjAb_of_mem ψ.ker hk)).comp
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm.toMonoidHom

/-- The Alexander module of a group `G` with a surjective homomorphism `ψ` onto a commutative
group `A`: the abelianisation of the kernel of `ψ`, written additively, as a module over the group
ring `ℤ[A]`, an element `a` of `A` acting as conjugation by any `g` with `ψ g = a`, so that `a`
sends the class of `k` to that of `g * k * g⁻¹`.  For the fundamental group of a space, the first
homology, with integral coefficients, of the covering determined by the kernel of `ψ`, a module
over the group ring of the group `A` of deck transformations, is taken in this algebraic form; for
the abelianisation `ψ` the module is the commutator subgroup made abelian.  For `A = ℤ` it is
`Alexander.Module`. -/
noncomputable def MultiModule (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ) :
    ModuleCat (AddMonoidAlgebra ℤ A) :=
  letI : _root_.Module (AddMonoidAlgebra ℤ A) (Additive (Abelianization ψ.ker)) :=
    Module.compHom (Additive (Abelianization ψ.ker))
      (AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization ψ.ker))) A
        (multiDeckAction ψ hψ)).toRingHom
  ModuleCat.of (AddMonoidAlgebra ℤ A) (Additive (Abelianization ψ.ker))

end Alexander

namespace Knot

namespace Link

variable {n : ℕ}

/-- The Laurent polynomial `Δ` in the variables `t₁, …, tₙ` is a *multivariable Alexander
polynomial* of the link `L` in the 3-sphere, whose `n` components are numbered and directed by
the parametrization: the group `π` of `L` (the fundamental group of the complement, at some base
point) has a surjective homomorphism `ψ` onto `ℤⁿ` whose kernel is the commutator subgroup and
which sends every meridian of the `i`-th component to the `i`-th basis vector, and `Δ` is an order
of the Alexander module of `(π, ψ)` over `ℤ[ℤⁿ] = ℤ[t₁^{±1}, …, tₙ^{±1}]`, the monomial
`t₁^{s₁} ⋯ tₙ^{sₙ}` being the basis element `s` of `ℤ[ℤⁿ]`.  So `ψ` is the abelianisation of the
group of the link, the variable `tᵢ` belongs to the meridians of the `i`-th component, and `Δ` is
an order of the commutator subgroup of `π` made abelian, the form in which the first homology of
the universal abelian covering of the complement is taken.  No representative is singled out: the
polynomial is defined up to multiplication by a unit `± t₁^{s₁} ⋯ tₙ^{sₙ}`.  For `n = 1` these are
the Alexander polynomials of the knot.

See more: friedl-vidussi-survey-twisted-alexander p.6
See more: most-combinatorial-link-floer p.51
Convention: an order of the first homology of the universal abelian cover of the complement (the commutator subgroup of the link group made abelian), the complement standing for the exterior; `ψ g` sends the class of `k` to that of `g * k * g⁻¹`; meridians as in `Knot.Link.IsMeridian`, right-handed. -/
def IsMultivariableAlexanderPolynomial
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) : Prop :=
  ∃ (x : L.complement) (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ))
    (hψ : Function.Surjective ψ),
    ψ.ker = commutator (FundamentalGroup L.complement x) ∧
      (∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
        ψ g = Multiplicative.ofAdd (Pi.single i 1)) ∧
      Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (Alexander.MultiModule ψ hψ) Δ

/-- The element `Δ` of `ℤ[t₁^{±1/2}, …, tₙ^{±1/2}]` is a *symmetrised* multivariable Alexander
polynomial of the link `L` in the 3-sphere: it is the product of a multivariable Alexander
polynomial `Δ₀` of `L` with a monomial `t₁^{s₁} ⋯ tₙ^{sₙ}`, and it is symmetric up to sign under
the involution that sends every `tᵢ` to its inverse, that is,
`Δ(t₁⁻¹, …, tₙ⁻¹) = ± Δ(t₁, …, tₙ)`.  The ring `ℤ[t₁^{±1/2}, …, tₙ^{±1/2}]` is written inside the
ring of finite integral combinations of monomials `t^s` with rational exponents `s ∈ ℚⁿ`; the
symmetry makes the exponents that occur in `Δ` half-integral, so that `Δ` does lie in
`ℤ[t₁^{±1/2}, …, tₙ^{±1/2}]`.  A symmetrised polynomial that is not zero is determined by the link
up to sign.

See more: most-combinatorial-link-floer p.49
Convention: exponents are vectors of rational numbers, a monomial `t^s` being the basis element `s` of `AddMonoidAlgebra ℤ (Fin n → ℚ)`; the symmetry leaves only half-integral exponents; the polynomial is determined up to sign and no sign is chosen. -/
def IsSymmetrizedAlexanderPolynomial
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) : Prop :=
  ∃ (Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (s : Fin n → ℚ),
    L.IsMultivariableAlexanderPolynomial Δ₀ ∧
      Δ = AddMonoidAlgebra.single s (1 : ℤ) *
        AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀ ∧
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v) Δ = Δ ∨
        AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v) Δ = -Δ)

end Link

end Knot
