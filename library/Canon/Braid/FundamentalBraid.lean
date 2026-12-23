import Canon.Braid.Basic

/-!
# The fundamental braid

The fundamental braid `Δ_n` of the braid group on `n` strands, also called the Garside element
or the half twist, written as the positive word of ascending blocks
`(σ_1 σ_2 ⋯ σ_{n-1}) (σ_1 σ_2 ⋯ σ_{n-2}) ⋯ (σ_1 σ_2) (σ_1)`.

## Main definitions

* `Braid.fundamentalBraid n`: the fundamental braid `Δ_n`, by its word of ascending blocks.

The same element is defined by its word of descending blocks as `Braid.garside n` in
`Canon.Braid.Positive`; the two are compared, and the properties of `Δ_n` are tested for this
word, in `Canon.Braid.FundamentalBraid.Sanity`.
-/

namespace Braid

/-- The fundamental braid `Δ_n` (Garside element, half twist) of the braid group on `n` strands,
as the product of `n - 1` blocks of Artin generators: for `k = 0, 1, …, n - 2`, in this order
from left to right, the block number `k` is the product `σ 0 * σ 1 * ⋯ * σ (n - 2 - k)` of the
first `n - 1 - k` generators, with increasing indices. The blocks get shorter by one generator
at a time, from the block of all `n - 1` generators down to the single generator `σ 0`.

See more: birman-brendle-braids-survey p.68
See more: birman-brendle-braids-survey p.67
Convention: the generators are numbered from 0, so that `σ i` is the generator σ_{i+1} of the page and the blocks are (σ_1 ⋯ σ_{n−1}), (σ_1 ⋯ σ_{n−2}), …, (σ_1); for `n = 1`, and for `n = 0`, which the page leaves out, there is no block and the value is `1`. -/
def fundamentalBraid (n : ℕ) : BraidGroup n :=
  ((List.range (n - 1)).map fun k =>
    (((List.finRange (n - 1)).take (n - 1 - k)).map BraidGroup.σ).prod).prod

end Braid
