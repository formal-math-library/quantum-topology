/-
Alexander polynomials of links computed by free differential calculus.
-/
import Canon.Alexander.FoxCalculus
import Canon.Alexander.Multivariable
import Canon.RingTheory.MatrixElementaryIdeal

/-!
# The Alexander polynomial of a link from a presentation of its group

Let `L` be a link with `n` numbered, directed components in the 3-sphere, `G` its group and
`ψ : G → ℤⁿ` the abelianisation that counts meridians.  For a finite presentation of `G`, the
Alexander matrix is read in `ℤ[t₁^{±1}, …, tₙ^{±1}]` along `ψ`, and a greatest common divisor of
its first elementary ideal is an Alexander polynomial of the link.

## Main definition

* `Knot.Link.IsFoxAlexanderPolynomial L Δ`: `Δ` is such a greatest common divisor.

That it agrees with the orders of the Alexander module
(`Knot.Link.IsMultivariableAlexanderPolynomial`) for at least two components is proved in the
tests.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- The Laurent polynomial `Δ` in `t₁, …, tₙ` is an Alexander polynomial of the link `L` in the
sense of Fox: there are an abelianisation `ψ` of the group `G` of `L` onto `ℤⁿ` that sends every
meridian of the `i`-th component to the `i`-th basis vector and a finite presentation of `G`,
with relators `r`, such that `Δ` is a greatest common divisor of the first elementary ideal (for
`k` generators, the ideal of the minors of size `k - 1`) of the Alexander matrix of the
presentation, each entry being pushed to `ℤ[t₁^{±1}, …, tₙ^{±1}]` along `ψ`.  Greatest common
divisor means that every element of the ideal is a multiple of `Δ` and that every element with
this property divides `Δ`; so `Δ` is zero when the ideal is, as for the unlink of two
components.

See more: cimasoni-studying-multivariable-alexander p.7
Original citation: Crowell, Fox, Introduction to Knot Theory.
See more: Horvat–Gabrovšek, On the Alexander polynomial of links in lens spaces, arXiv:1606.03224, §3,
Definition 3.1
Convention: any finite presentation is allowed, of deficiency one or not; no representative up to units `± t₁^{s₁} ⋯ tₙ^{sₙ}` is chosen; the monomial with exponents `s` is the basis element `s` of `AddMonoidAlgebra ℤ (Fin n → ℤ)`; meridians are right-handed. -/
def IsFoxAlexanderPolynomial
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) : Prop :=
  ∃ (x : L.complement) (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ))
    (k m : ℕ) (r : Fin m → FreeGroup (Fin k))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x),
    Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup L.complement x) ∧
      (∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
        ψ g = Multiplicative.ofAdd (Pi.single i 1)) ∧
      ((Alexander.matrix r).map
          (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
            ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
              (Abelianization.lift (ψ.comp e.toMonoidHom))))).elementaryIdeal 1 ≤
          Ideal.span {Δ} ∧
      ∀ d : AddMonoidAlgebra ℤ (Fin n → ℤ),
        ((Alexander.matrix r).map
          (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
            ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
              (Abelianization.lift (ψ.comp e.toMonoidHom))))).elementaryIdeal 1 ≤
          Ideal.span {d} → d ∣ Δ

end Link

end Knot
