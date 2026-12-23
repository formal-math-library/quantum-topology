import Canon.Braid.Basic

/-!
# Torus braids

The torus braid on `m` strands with `n` twists is the `n`-th power of the product of all Artin
generators in increasing order, for any integer `n`. Its closure is the torus link of type
`(m, n)`.

## Main definitions

* `Braid.torusBraid m n`: the torus braid `(σ 0 * σ 1 * ⋯ * σ (m - 2)) ^ n` on `m` strands.

The first lemmas are in `Canon.Lemmas.Braid.Torus`.
-/

namespace Braid

/-- The torus braid on `m` strands with `n` twists: the `n`-th power of the product
`σ 0 * σ 1 * ⋯ * σ (m - 2)` of all Artin generators of the braid group on `m` strands, taken
in increasing order of their indices. The number `n` of twists is any integer: for negative
`n` the braid is the inverse of the one with `-n` twists.

See more: hogancamp-mellit-torus-link-homology p.5
Convention: the generators are numbered from 0, so that the product is σ_1 ⋯ σ_{m−1} of the source; for `m ≤ 1` there is no generator and the braid is trivial. -/
def torusBraid (m : ℕ) (n : ℤ) : BraidGroup m :=
  ((List.finRange (m - 1)).map BraidGroup.σ).prod ^ n

end Braid
