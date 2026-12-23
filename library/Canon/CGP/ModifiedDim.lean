/-
The modified dimension of the typical modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.CGP.Scalars
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The modified dimension `d(α)`

For an integer `r ≥ 2` and `q = e^{iπ/r}` the simple projective module `V_α` of the unrolled
quantum group of `sl(2)`, `α ∈ (ℂ ∖ ℤ) ∪ r ℤ`, has quantum dimension zero. The renormalised link
and 3-manifold invariants replace it by the modified dimension

`d(α) = (-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j} = (-1) ^ (r - 1) r {α} / {r α}`.

## Main definitions

* `CGP.modifiedDim r α`: the number `d(α)`, by the product formula.
-/

namespace CGP

/-- The modified dimension `d(α) = (-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` of the
module `V_α` of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, where
`{x} = q ^ x - q ^ (-x)`. It is the inverse of the symbol `[α + r - 1; α]` times the sign
`(-1) ^ (r - 1)`, and for `α` not an integer it equals
`(-1) ^ (r - 1) r {α} / {r α} = (-1) ^ (r - 1) r sin (π α / r) / sin (π α)`.

The sources take `r ≥ 2` and `α` in `(ℂ ∖ ℤ) ∪ r ℤ`. For `r ≤ 1` the product is empty and the
value is `1`. For `r ≥ 2` and an integer `α` that is not a multiple of `r` one of the
denominators `{α + r - j}` vanishes and, division by zero being zero, the value is `0`.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.7
Convention: total function; outside the sources' domain (r ≥ 2, α not an integer or a multiple of r) the value is 1 for r ≤ 1 (empty product) and, for r ≥ 2, it is 0 for an integer α that is not a multiple of r (a denominator vanishes, division by zero being zero). -/
noncomputable def modifiedDim (r : ℕ) (α : ℂ) : ℂ :=
  (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r - j)

end CGP
