import Canon.ColoredJones.Braid

/-!
# The state sum of a braid word with its first strand cut open

For a braid word `w` on `m` strands and the colour `N`, the broken quantum trace is the sum of
the diagonal entries of the operator of the word over the labellings of the strands whose first
label is `0`, with the entry of `K⁻¹` on the closed strands `1, …, m - 1`, times the power of
`T` that removes the framing.  For `N ≥ 1` and `m ≥ 1` it is the normalised coloured Jones
polynomial `ColoredJones.normalized N m w` (`ColoredJones.normalized_eq_brokenTrace`, in
`Canon.Lemmas.ColoredJones.Invariance`); this file gives the sum a name, under which the state
sum lemmas are stated.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The broken quantum trace of a braid word `w` on `m` strands for the colour `N`: the first
strand is cut open and carries the basis vector `e₀` at both ends, the other strands are closed
up, so that one sums the diagonal entries `τ(w)^a_a` over the labellings `a` with `a₀ = 0`, each
with the entry `v^{-((N - 1)(m - 1) - 2 (a₁ + ⋯ + a_{m-1}))}` of `K⁻¹` on the closed strands,
and multiplies by `v^{(N² - 1) e / 2}`, where `e` is the exponent sum of `w`. -/
noncomputable def brokenTrace (N m : ℕ) (w : List (Fin (m - 1) × Bool)) : LaurentPolynomial ℤ :=
  T (((N : ℤ) ^ 2 - 1) * wordExponent w) *
    ∑ a : Fin m → Fin N,
      if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
        braidMatrix N m w a a *
          T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
      else 0

end ColoredJones
