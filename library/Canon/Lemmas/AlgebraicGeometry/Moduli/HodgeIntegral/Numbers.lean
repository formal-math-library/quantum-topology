/-
The numbers given by the recursions of Witten, Kontsevich and Mumford.
-/
import Mathlib.Data.Multiset.Antidiagonal
import Mathlib.Data.Multiset.Lattice
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.NumberTheory.Bernoulli

/-!
# The recursions for Hodge integrals

The integrals over `M̄_{g,n}` of monomials in the cotangent classes `ψ_i` are determined by the
Virasoro constraints of Witten and Kontsevich, and those with Chern characters of the Hodge bundle
by Mumford's Grothendieck–Riemann–Roch formula, which trades the last character for `κ`, `ψ` and
boundary terms.  Here are the numbers that these two recursions compute.

## Main definitions

* `GromovWitten.psiNumber`: the number for `⟨τ_{d_1} ⋯ τ_{d_n}⟩_g`.
* `GromovWitten.hodgeCharNumber`: the same with Chern characters of odd degree of `𝔼` inserted.
-/

noncomputable section

open Finset

namespace GromovWitten

/-- The weight `(2k + 2j - 1)!! / (2j - 1)!!` of the first term of the recursion. -/
def shiftWeight (k j : ℕ) : ℚ :=
  (Nat.doubleFactorial (2 * k + 2 * j - 1) : ℚ) / Nat.doubleFactorial (2 * j - 1)

/-- The recursion for `⟨τ_S⟩_g`, carried out at a largest exponent to a given depth. -/
def psiNumberAux : ℕ → ℕ → Multiset ℕ → ℚ
  | 0, _, _ => 0
  | N + 1, g, d =>
    if 2 < 2 * g + d.card ∧ d.sum + 3 = 3 * g + d.card then
      if g = 0 ∧ d.card = 3 then 1
      else if g = 1 ∧ d.card = 1 then 1 / 24
      else
        ((((d.erase d.sup).map fun j =>
            if d.sup + j = 0 then 0
            else shiftWeight d.sup j *
              psiNumberAux N g ((d.sup + j - 1) ::ₘ (d.erase d.sup).erase j)).sum) +
          (1 / 2) * ∑ a ∈ range (d.sup - 1),
            ((Nat.doubleFactorial (2 * a + 1) : ℚ) *
              Nat.doubleFactorial (2 * (d.sup - 2 - a) + 1)) *
            ((if 0 < g then psiNumberAux N (g - 1) (a ::ₘ (d.sup - 2 - a) ::ₘ d.erase d.sup)
              else 0) +
            ∑ g' ∈ range (g + 1), ((d.erase d.sup).antidiagonal.map fun p =>
              psiNumberAux N g' (a ::ₘ p.1) *
                psiNumberAux N (g - g') ((d.sup - 2 - a) ::ₘ p.2)).sum)) /
          Nat.doubleFactorial (2 * d.sup + 1)
    else 0

/-- **The numbers of Witten and Kontsevich.**  The number is zero unless `2g - 2 + n > 0` and
`∑ d_i = 3g - 3 + n`; it is `1` for `⟨τ_0^3⟩_0` and `1/24` for `⟨τ_1⟩_1`; otherwise the Virasoro
constraint at a largest exponent `k` gives `(2k+1)!! ⟨τ_k τ_S⟩_g` as
`∑_j (2k+2d_j-1)!!/(2d_j-1)!! ⟨τ_{k+d_j-1} τ_{S-j}⟩_g` plus half the sum over `a + b = k - 2` of
`(2a+1)!! (2b+1)!!` times `⟨τ_a τ_b τ_S⟩_{g-1}` and all products `⟨τ_a τ_I⟩_{g'} ⟨τ_b τ_J⟩_{g-g'}`.
-/
def psiNumber (g : ℕ) (d : Multiset ℕ) : ℚ :=
  psiNumberAux (3 * g + d.card) g d

/-- The recursion for insertions of `ch_{2j+1}`, removing a largest one first, to a given depth. -/
def hodgeCharNumberAux : ℕ → ℕ → Multiset ℕ → Multiset ℕ → ℚ
  | 0, g, _, d => psiNumber g d
  | N + 1, g, c, d =>
    if c.card = 0 then psiNumber g d
    else if 2 < 2 * g + d.card then
      bernoulli (2 * c.sup + 2) / (Nat.factorial (2 * c.sup + 2)) *
        (hodgeCharNumberAux N g (c.erase c.sup) ((2 * c.sup + 2) ::ₘ d) -
          (d.map fun k =>
            hodgeCharNumberAux N g (c.erase c.sup) ((k + (2 * c.sup + 1)) ::ₘ d.erase k)).sum +
          (1 / 2) * ∑ a ∈ range (2 * c.sup + 1), (-1) ^ a *
            ((if 0 < g then
              hodgeCharNumberAux N (g - 1) (c.erase c.sup) (a ::ₘ (2 * c.sup - a) ::ₘ d) else 0) +
            ∑ g' ∈ range (g + 1), ((c.erase c.sup).antidiagonal.map fun u =>
              (d.antidiagonal.map fun p =>
                hodgeCharNumberAux N g' u.1 (a ::ₘ p.1) *
                  hodgeCharNumberAux N (g - g') u.2 ((2 * c.sup - a) ::ₘ p.2)).sum).sum))
    else 0

/-- **The numbers of Mumford's formula**
`ch_{2l-1}(𝔼) = B_{2l}/(2l)! (κ_{2l-1} - ∑ ψ_i^{2l-1} + ½ ι_* ∑ (-1)^a ψ^a ψ'^{2l-2-a})` for
`∏_{j ∈ c} ch_{2j+1}(𝔼) ∏_i ψ_i^{d_i}`: `κ` is pushed forward from one further point and a boundary
term splits the remaining insertions between the two sides in all ways. -/
def hodgeCharNumber (g : ℕ) (c d : Multiset ℕ) : ℚ :=
  hodgeCharNumberAux c.card g c d

end GromovWitten

end
