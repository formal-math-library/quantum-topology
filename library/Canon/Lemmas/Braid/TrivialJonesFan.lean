/-
Braid words whose closures are prime links with the Jones polynomial of an unlink.
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.TrivialJonesWords

/-!
# Braid words with the Jones polynomial of an unlink and linked components

The words `Braid.TrivialJones.blockWord n` on eight strands close to links of two components with
the Jones polynomial of the unlink.  This file adds further components to them.

The word `Braid.TrivialJones.ringWord` on seven strands has a trefoil component through its
strands `4` and `5`.  If the strands `2, …, 6` are closed up, what is left is a pair of strands,
`0` and `1`, with this trefoil around them: it has linking number `-2` with the first strand and
`2` with the second one, and its Kauffman bracket is a multiple of that of two straight strands.
So the word can be put on any two neighbouring strands of a braid, at the cost of five new strands:
the closure gets one more component, and its Jones polynomial is multiplied by
`-t ^ (1 / 2) - t ^ (-1 / 2)`.

The words `Braid.TrivialJones.fanWord n j` are made from `blockWord n` in this way, by putting
`ringWord` on the last two strands `j` times.

## Main definitions

* `Braid.TrivialJones.pairSum w₁ w₂`: two words placed side by side with two strands in common.
* `Braid.TrivialJones.ringWord`: the word of a trefoil around two strands.
* `Braid.TrivialJones.fanWord n j`: the word `blockWord n` with `j` trefoils around two strands.
-/

namespace Braid.TrivialJones

/-- The word on `m + n + 2` strands made of the letters of a word `w₁` on `m + 2` strands, on the
strands `0, …, m + 1`, followed by the letters of a word `w₂` on `n + 2` strands moved `m` places to
the right, on the strands `m, …, m + n + 1`.  The two words have the strands `m` and `m + 1` in
common. -/
def pairSum {m n : ℕ} (w₁ : List (Fin (m + 2 - 1) × Bool)) (w₂ : List (Fin (n + 2 - 1) × Bool)) :
    List (Fin (m + n + 2 - 1) × Bool) :=
  w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter m (by omega))

/-- A word on seven strands, twenty-eight letters.  Its closure has three components: the strand
`0`, the strands `1`, `2`, `3` and `6`, and a trefoil through the strands `4` and `5`, which has
linking numbers `-2` and `2` with the other two. -/
def ringWord : List (Fin (5 + 2 - 1) × Bool) :=
  [(5, false), (0, true), (4, false), (3, true), (5, false), (2, true), (3, false), (1, false),
    (4, true), (0, true), (5, true), (2, false), (2, false), (3, true), (4, true), (2, false),
    (3, false), (5, false), (4, false), (2, false), (3, true), (4, false), (2, true), (3, false),
    (2, true), (4, false), (1, true), (0, true)]

/-- The word `blockWord n` on eight strands, to which the word `ringWord` is added `j` times, each
time on the last two strands and five new ones. -/
def fanWord (n : ℕ) : (j : ℕ) → List (Fin (6 + 5 * j + 2 - 1) × Bool)
  | 0 => blockWord n
  | j + 1 => pairSum (m := 6 + 5 * j) (n := 5) (fanWord n j) ringWord

end Braid.TrivialJones
