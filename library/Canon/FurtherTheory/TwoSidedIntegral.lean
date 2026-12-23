/-
Two-sided integrals in bialgebras.
-/
import Canon.Hopf.Integral

/-!
# Two-sided integrals

* `FurtherTheory.IsTwoSidedIntegral R Λ`: the element `Λ` of a bialgebra over `R` is a left and
  a right integral at once.
-/

namespace FurtherTheory

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- A *two-sided integral* in a bialgebra `A` over `R` with counit `ε`: an element `Λ` with both
`x * Λ = ε x • Λ` and `Λ * x = ε x • Λ` for every `x`, that is, a left integral that is also a
right integral. Chaidez, Cotler and Cui call such an element a cointegral. Zero is one; no value
of `ε Λ` is prescribed.

See more: ccc-4-manifold-invariants p.10 -/
def IsTwoSidedIntegral (Λ : A) : Prop :=
  Hopf.IsLeftIntegral R Λ ∧ Hopf.IsRightIntegral R Λ

end FurtherTheory
