/-
The symmetrised multivariable Alexander polynomial of a link in the 3-sphere, written in the
square roots of the variables.
-/
import Canon.Alexander.Multivariable

/-!
# The symmetrised multivariable Alexander polynomial in the square roots of the variables

The symmetrised multivariable Alexander polynomial of a link with `n` components is a Laurent
polynomial in the square roots `sᵢ = tᵢ^{1/2}` of the variables `tᵢ` that belong to the meridians
of the components.  `Knot.Link.IsSymmetrizedAlexanderPolynomial` writes it with rational
exponents of the `tᵢ`.  Here it is written as a Laurent polynomial in `s₁, …, sₙ`, an element of
the group ring `ℤ[ℤⁿ]`: the monomial `s^u` is the monomial `t^{u/2}`.

## Main definition

* `Knot.Link.IsSymmetrizedAlexanderPolynomialInRoots L D`: the Laurent polynomial `D` in the
  square roots of the variables is a symmetrised multivariable Alexander polynomial of the
  link `L`.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- The Laurent polynomial `D` in `s₁, …, sₙ` is a *symmetrised multivariable Alexander
polynomial* of the link `L` in the 3-sphere, whose `n` components are numbered and directed by
the parametrization, written in the square roots `sᵢ = tᵢ^{1/2}` of the variables `tᵢ` of the
meridians of the components: the element `D(t₁^{1/2}, …, tₙ^{1/2})` of
`ℤ[t₁^{±1/2}, …, tₙ^{±1/2}]`, which is `D` with all exponents halved, is a symmetrised
multivariable Alexander polynomial of `L` in the sense of
`Knot.Link.IsSymmetrizedAlexanderPolynomial`.  So `D(s) = s^a Δ₀(s₁², …, sₙ²)` for a
multivariable Alexander polynomial `Δ₀` of `L`, an order of the Alexander module of `L` that is
defined up to a unit `± t₁^{k₁} ⋯ tₙ^{kₙ}`, and a vector `a` of integers, and the inversion of
all variables changes `D` by a sign at most: `D(s₁⁻¹, …, sₙ⁻¹) = ± D(s₁, …, sₙ)`.  A
polynomial `D ≠ 0` of this kind is determined by the link up to sign.

See more: most-combinatorial-link-floer p.49
Convention: `D` is written in the square roots `sᵢ = tᵢ^{1/2}`: its monomial `s^u`, `u ∈ ℤⁿ`, is the monomial `t^{u/2}`, so the group ring of `ℤⁿ` stands for the Laurent polynomials over `ℤ` in `t₁^{1/2}, …, tₙ^{1/2}`; the polynomial is determined up to sign and no sign is chosen. -/
def IsSymmetrizedAlexanderPolynomialInRoots
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) : Prop :=
  L.IsSymmetrizedAlexanderPolynomial
    (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D)

end Link

end Knot
