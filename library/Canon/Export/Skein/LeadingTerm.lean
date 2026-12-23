/-
Crossing numbers with the edges of an ideal triangulation, and leading terms in the
Chekhov–Fock algebra.
-/
import Canon.Skein.ChekhovFock
import Canon.Surface.IdealTriangulation
import Mathlib.Data.Set.Card

/-!
# Leading terms in the Chekhov–Fock algebra

An element of the Chekhov–Fock algebra of a triangulation is a combination of monomials, whose
exponents are integer weights on the edges. Such weights come from curves, as their numbers of
crossings with the edges.

## Main definitions

* `Export.edgeCrossingNumbers Δ A`: the numbers of points in which the set `A` meets the edges;
* `Export.HasInvertibleLeadingTerm v side x a`: the element `x` has a leading term of exponent
  `a` with a unit coefficient.
-/

noncomputable section

open Set

namespace Export

/-- The **crossing numbers** of a set `A` of points of the surface, say the shadow of a tangle,
**with the edges** of the ideal triangulation `Δ`: the weight that gives to each edge the number
of points of `A` on it.

See more: standard textbooks
Convention: points are counted, so an edge that A meets in infinitely many points gets 0; this is outside the source's domain, where A crosses every edge finitely often. -/
def edgeCrossingNumbers {S : Type*} [TopologicalSpace S] {F E : Type*}
    (Δ : Surface.IdealTriangulation S F E) (A : Set S) : E → ℤ :=
  fun e => ((A ∩ Δ.edgeSet e).ncard : ℤ)

/-- The element `x` of the Chekhov–Fock algebra **has an invertible leading term of exponent**
`a`: it is a combination of Weyl-ordered monomials in which the coefficient of the monomial with
exponent `a` is a unit and every exponent that occurs is at most `a` at each edge. Thus all other
terms are strictly lower than the leading one.

See more: standard textbooks
Convention: exponents are compared edge by edge, so a lower exponent is at most a at every edge and different from it. -/
def HasInvertibleLeadingTerm {R : Type*} [CommRing R] {F E : Type*} [Fintype F] (v : Rˣ)
    (side : F → Fin 3 → E) (x : Skein.ChekhovFock R v side) (a : E → ℤ) : Prop :=
  ∃ r : (E → ℤ) →₀ R, x = r.sum (fun b z => z • Skein.ChekhovFock.monomial v side b) ∧
    IsUnit (r a) ∧ ∀ b, r b ≠ 0 → b ≤ a

end Export
