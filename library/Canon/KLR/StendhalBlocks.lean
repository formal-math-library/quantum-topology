/-
The black blocks of a Stendhal triple, after Webster, Knot invariants and higher representation
theory, §4.
-/
import Canon.KLR.TensorProductAlgebra
import Mathlib.Data.List.OfFn

/-!
# The black blocks of a Stendhal triple

A Stendhal triple `(i, λ, κ)` records the order in which the black and the red strands of a
Stendhal diagram meet a horizontal line. The red strands cut the sequence `i` of the labels of
the black strands into consecutive pieces, the black blocks: the labels on the left of the
first red strand, those between two consecutive red strands, and those on the right of the
last red strand.

## Main definitions

* `KLR.StendhalTriple.blockStart s m`: the number of black strands on the left of the `m`-th
  black block.
* `KLR.StendhalTriple.blackBlock s m`: the `m`-th black block of the triple `s`.
-/

universe u

namespace KLR

namespace StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The number of black strands on the left of the `m`-th black block of the triple `s`: none
for the block `0`; for `1 ≤ m ≤ l`, the number `κ (m - 1)` of black strands on the left of the
red strand that precedes the block; and all the black strands for `m > l`, so that
`blockStart s (l + 1)` is where the last block ends. -/
def blockStart (s : StendhalTriple lam ν) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if h : m < l then (s.kappa ⟨m, h⟩ : ℕ) else Multiset.card ν

/-- The `m`-th **black block** of the Stendhal triple `s = (i, λ, κ)`, for `m = 0, …, l`: the
consecutive piece of the sequence `i` of the labels of the black strands cut out by the red
strands. The block `0` lists the labels of the black strands on the left of the first red
strand, the block `m` with `0 < m < l` those between the red strands `m - 1` and `m`, and the
block `l` those on the right of the last red strand. In the numbering of the source, where
strands are counted from `1`, these are `i_0 = (i_1, …, i_{κ(1)})`,
`i_m = (i_{κ(m)+1}, …, i_{κ(m+1)})` and `i_l = (i_{κ(l)+1}, …, i_n)`.

See more: webster-knot-invariants-higher-rep p.29
Convention: strands, red strands and blocks are counted from 0, as in `KLR.StendhalTriple`, so the block m for 0 < m < l lies between the red strands m - 1 and m; a block is the list of its labels from the left; without red strands the only block is the whole sequence. -/
def blackBlock (s : StendhalTriple lam ν) (m : Fin (l + 1)) : List I :=
  ((List.ofFn s.seq).take (s.blockStart (m + 1))).drop (s.blockStart m)

end StendhalTriple

end KLR
