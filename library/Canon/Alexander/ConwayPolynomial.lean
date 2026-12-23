import Canon.Lemmas.Burau.ConwayExistsUnique

/-!
# The Conway polynomial of a closed braid

Conway's polynomial `C` is the invariant of oriented links with values in `ℤ[z]` that is `1` on
the unknot and satisfies the skein relation `C(L₊) - C(L₋) = z C(L₀)`, where the three links
differ at one crossing, which is positive in `L₊`, negative in `L₋` and smoothed in `L₀`.

Here a link is the closure of a braid.  An invariant of the links with at least one component is
then a function on the braids with at least one strand that is constant on the classes of Markov
equivalence; the unknot is the closure of the braid on one strand; and the links of a skein
triple are the closures of `α σᵢ γ`, `α σᵢ⁻¹ γ` and `α γ`.  The empty link, the closure of the
braid on no strand, occurs in neither property: a link of a skein triple has a crossing.  The
two properties give it no value, and the Conway polynomial is not defined on it.

## Main definitions

* `Burau.conwayPolynomial β`: the Conway polynomial of the closure of the braid `β` on at least
  one strand.

That exactly one function on braids has these properties is the theorem
`Braid.existsUnique_conwaySkein`, on which the definition rests.  The relation with the
Alexander polynomial, `Δ(x) = C(x^{1/2} - x^{-1/2})` for knots, is
`Burau.aeval_conwayPolynomial_of_even`.

The Conway polynomial of an oriented link diagram, computed by a state sum, is
`LinkPoly.conway`; the tests of this file compare the two on the trefoil and on the
figure-eight knot.
-/

namespace Burau

/-- The Conway polynomial `C(z)` of the closure of a braid `β` on `m ≥ 1` strands, a polynomial
with integer coefficients whose variable `X` stands for `z`.  It is the value at `β` of the
function `F` on the braids with at least one strand that is an invariant of links with Conway's
two properties: `F` takes the same value on Markov equivalent braids; `F` is `1` on the braid
on one strand, which closes to the unknot; and `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)` for all
braids `α`, `γ` on `n` strands and every generator `σᵢ`, the closures of these three braids
being a skein triple.  There is exactly one such function (`Braid.existsUnique_conwaySkein`).

See more: cdm-vassiliev-book p.45
Convention: an oriented link is the closure of a braid, Markov equivalent braids being those with the same closure, and a generator closes to a positive crossing; the link has at least one component, so the braid has at least one strand: the two properties give the empty link no value. -/
noncomputable def conwayPolynomial {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) : Polynomial ℤ :=
  Exists.choose
    (Braid.existsUnique_conwaySkein :
      ∃! F : (n : ℕ) → [NeZero n] → Braid.BraidGroup n → Polynomial ℤ,
        (∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
            Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ) ∧ F 1 1 = 1 ∧
          ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
            F n (α * Braid.BraidGroup.σ i * γ) - F n (α * (Braid.BraidGroup.σ i)⁻¹ * γ) =
              Polynomial.X * F n (α * γ)) m β

end Burau
