import Canon.Braid.Basic

/-!
# The crossing of two cables

A braid on `m + n` strands in which a cable of `m` parallel strands crosses a cable of `n`
parallel strands: every strand of one cable crosses every strand of the other cable exactly
once, always in the positive sense. Hogancamp and Mellit write it `X_{m,n}`; its closure is the
torus link of type `(m, n)`.

## Main definitions

* `Braid.blockCrossing m n`: the braid `X_{m,n}` on `m + n` strands.

Its permutation, its exponent sum and its Markov equivalence with the torus braid on `m` strands
are in `Canon.Lemmas.Braid.BlockCrossing`.
-/

namespace Braid

/-- The braid `X_{m,n}` on `m + n` strands in which a cable of `m` parallel strands crosses a
cable of `n` parallel strands, each strand of one cable crossing each strand of the other once
and positively. It is the product, for `j = 0, …, m - 1` in this order, of the descending
products `σ (j + n - 1) * ⋯ * σ (j + 1) * σ j` of `n` consecutive Artin generators: the factor
with index `j` carries the strand number `j` of the cable of `m` strands across the cable of `n`
strands, from the right of it to the left of it.

See more: hogancamp-mellit-torus-link-homology p.3; hogancamp-mellit-torus-link-homology p.11
Convention: the first letter of a word is at the top of the picture, as in the products of the source, and strands are numbered from 0 on the left, so the cable of m strands is on the left at the bottom; σ i is the sources' σ_{i+1}; for m = 0 or n = 0 it is the trivial braid. -/
def blockCrossing (m n : ℕ) : BraidGroup (m + n) :=
  ((List.finRange m).map fun j : Fin m =>
    ((List.finRange n).reverse.map fun i : Fin n =>
      BraidGroup.σ (n := m + n) ⟨j.val + i.val, by omega⟩).prod).prod

end Braid
