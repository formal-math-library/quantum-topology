import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.ExtendedAtlas
import Canon.FockGoncharov.PositiveSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The duality conjecture of Fock and Goncharov for `SL₂` and `PSL₂` on a surface

The statement of the conjecture that the canonical maps `I_A` and `I_X`, extended additively to
formal sums, identify the formal sums of the integral tropical points of each of the two moduli
spaces of an open surface, its laminations, with the good Laurent polynomials on the other one.
The surface is given by a finite connected trivalent ribbon graph with at least one edge.
-/

namespace FockGoncharov

/-- **The duality conjecture of Fock and Goncharov for `SL₂` and `PSL₂` on a surface.**  Let `Γ`
be a finite connected trivalent ribbon graph with at least one edge, which stands for an open
surface `S` of negative Euler characteristic that retracts onto it. Let `xAtlas Γ` and
`aAtlas Γ` be the positive atlases of the moduli space of framed `PSL₂`-local systems and of the
moduli space of twisted decorated `SL₂`-local systems on `S`, one chart for each trivalent
ribbon graph. On the second space the images of these charts under the action
`decorationInvolution Γ` of the involutions also count as charts: these make the atlas
`extendedAAtlas Γ`. The integral tropical points of the two spaces are the integral `X`-laminations
and the integral `A`-laminations with integer coordinates; call them the `X`-points and the
`A`-points. Then:

* the additive extension of `I_A` to the free commutative monoid on the `A`-points is a
  bijection onto the semiring of good positive Laurent polynomials on the `X`-space, and the
  additive extension of `I_X` to the free commutative monoid on the `X`-points is a bijection
  onto the semiring of good positive Laurent polynomials on the `A`-space;
* the linear extensions of `I_A` and `I_X` to the free abelian groups on the points are
  bijections onto the rings of good Laurent polynomials on the `X`-space and on the `A`-space;
* `I_A` is a bijection from the `A`-points onto the extremal elements of the `X`-space, and
  `I_X` is a bijection from the `X`-points onto the extremal elements of the `A`-space;
* hence every good Laurent polynomial on either space is, in exactly one way, a combination
  with integer coefficients of the canonical functions of the points of the other space, and
  when the polynomial is positive all the coefficients are non-negative;
* the canonical functions are minimal: the difference of the canonical functions of two
  different points of the same space is not a positive good Laurent polynomial.

Catalogue: qt-thm-fock-goncharov-duality-conjecture-2
Convention: a surface is given by a trivalent ribbon graph onto which it retracts; the last two clauses are the minimality conjectured in the source just before Conjecture 12.2, which follows from the first two; multiplicativity on unions of non-isotopic curves is part of canonicalA and canonicalX.
First proved or stated (we believe): Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory (stated); Mandel, Qin (2023), Bracelets bases are theta bases (proved). -/
theorem duality_conjecture {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (Γ : TrivalentRibbonGraph E) (hΓ : Γ.IsConnected) :
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalA Γ)) Set.univ (goodPositive (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalX Γ)) Set.univ
      (goodPositive (extendedAAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalA Γ)) Set.univ (goodLaurent (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalX Γ)) Set.univ
      (goodLaurent (extendedAAtlas Γ)) ∧
    Set.BijOn (canonicalA Γ) Set.univ (extremal (xAtlas Γ)) ∧
    Set.BijOn (canonicalX Γ) Set.univ (extremal (extendedAAtlas Γ)) ∧
    (∀ f ∈ goodLaurent (xAtlas Γ),
      ∃! c : ATropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalA Γ) c = f) ∧
    (∀ f ∈ goodLaurent (extendedAAtlas Γ),
      ∃! c : XTropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalX Γ) c = f) ∧
    (∀ c : ATropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalA Γ) c ∈ goodPositive (xAtlas Γ) → ∀ l, 0 ≤ c l) ∧
    (∀ c : XTropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalX Γ) c ∈ goodPositive (extendedAAtlas Γ) →
        ∀ l, 0 ≤ c l) ∧
    (∀ l l' : ATropicalPoint Γ, l ≠ l' →
      canonicalA Γ l - canonicalA Γ l' ∉ goodPositive (xAtlas Γ)) ∧
    ∀ l l' : XTropicalPoint Γ, l ≠ l' →
      canonicalX Γ l - canonicalX Γ l' ∉ goodPositive (extendedAAtlas Γ) :=
  sorry

end FockGoncharov
