/-
Statement: universal projectors are unique up to homotopy, without an axiom of idempotence.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector

/-!
# Uniqueness of universal projectors

The complexes are over Bar-Natan's category of crossingless `(n, n)`-tangles; their differentials
lower the degree, so Cooper and Krushkal's degree `k` is the degree `-k`.
-/

open CategoryTheory BarNatan

namespace FurtherTheorems.UniversalProjector

/-- **Homotopy uniqueness without the idempotence axiom.**  Let `C` and `D` be universal projectors
on `n` strands: complexes `C₀ → C₋₁ → C₋₂ → ⋯` of formal sums of shifted crossingless
`(n, n)`-tangles and cobordisms of degree `0`, with no negative shifts, whose term in degree `0` is
the unshifted identity tangle, which with whatever shift is a summand of no other term, and which
every turnback, stacked above or below, makes contractible.  Then `C` and `D` are homotopy
equivalent.  They are not assumed to be idempotent.

Catalogue: qt-thm-w-part-categorified-jones-wenzl-2
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.12
Convention: homological degrees are minus the source's; the identity diagram is excluded from the other terms with every shift, without which the claim, as we formalise it, fails in Lean; any commutative ring of coefficients. -/
theorem homotopyEquiv_of_isCategorifiedProjector {R : Type} [CommRing R] {n : ℕ}
    (C D : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ)
    (_hC : IsCategorifiedProjector (Or.inr rfl) C) (_hD : IsCategorifiedProjector (Or.inr rfl) D) :
    Nonempty (HomotopyEquiv C D) :=
  sorry

end FurtherTheorems.UniversalProjector
