/-
The Jones polynomial of the closures of chains of blocks.
-/
import Canon.Lemmas.Braid.TrivialJonesChain
import Canon.Lemmas.ColoredJones.BlockSum
import Canon.Lemmas.ColoredJones.TrivialJonesBase
import Canon.Lemmas.ColoredJones.TrivialJonesSkein

/-!
# The Jones polynomial of the closures of chains of blocks

The coloured Jones polynomial is multiplicative on block sums
(`ColoredJones.normalized_blockSum`), hence on the chains `Braid.TrivialJones.chainWord`, and for
the colour `2` every block `Braid.TrivialJones.blockWord n` has the value `T² + T⁻²` of the
trivial link with two components: the two skein recurrences reduce this to four base values,
which the kernel computes.  So the closure of the chain of `j + 1` blocks has the Jones
polynomial of the trivial link with `j + 2` components.

* `Braid.TrivialJones.normalized_chainWord`: the coloured Jones polynomial of a chain.
* `Braid.TrivialJones.normalized_two_blockWord_eq`: the coloured Jones polynomial of a block for
  the colour `2` is `T² + T⁻²`.
* `Braid.TrivialJones.jones_closureDiagram_chainWord_blockWord`: the Jones polynomial of the
  closure of a chain of blocks is `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (j + 1)`.
-/

open LaurentPolynomial

namespace Braid.TrivialJones

open ColoredJones

/-- **The coloured Jones polynomial of a chain.**  The normalised coloured Jones polynomial of
the chain with first block `w` and `j` further blocks `blockWord 0` is the product of the
polynomials of the blocks. -/
theorem normalized_chainWord (N : ℕ) (w : List (Fin (8 - 1) × Bool)) (j : ℕ) :
    normalized N (7 * j + 7 + 1) (chainWord w j) =
      normalized N 8 w * normalized N 8 (blockWord 0) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    rfl
  | succ j ih =>
    rw [chainWord_succ, pow_succ, ← mul_assoc, ← ih]
    exact normalized_blockSum N (m := 7 * j + 7) (n := 7) (chainWord w j) (blockWord 0)

/-- **The coloured Jones polynomial of a block for the colour `2`** is `T² + T⁻²`, the value of
the trivial link with two components. -/
theorem normalized_two_blockWord_eq (n : ℕ) : normalized 2 8 (blockWord n) = T 2 + T (-2) :=
  normalized_two_blockWord normalized_two_coreWord_zero_zero normalized_two_coreWord_one_zero
    normalized_two_coreWord_zero_one normalized_two_coreWord_one_one n

/-- **The Jones polynomial of the closure of a chain of blocks.**  The closure diagram of the
chain of `j + 1` blocks with first block `blockWord n` has the Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (j + 1)` of the trivial link with `j + 2` components. -/
theorem jones_closureDiagram_chainWord_blockWord (n j : ℕ) :
    LinkPoly.jones (closureDiagram (chainWord (blockWord n) j))
        (closureOrientation (chainWord (blockWord n) j)) = (-T 1 - T (-1)) ^ (j + 1) := by
  refine jones_closureDiagram_eq_pow (n := 7 * j + 7) ?_
  rw [normalized_chainWord, normalized_two_blockWord_eq, normalized_two_blockWord_eq, ← pow_succ']

end Braid.TrivialJones
