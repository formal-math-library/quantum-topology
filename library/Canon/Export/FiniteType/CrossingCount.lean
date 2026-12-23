/-
The signed number of crossings between two colours of strands of a braid.
-/
import Canon.Lemmas.Braid.LabelledExponent
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Crossing counts of coloured braids

When the strands of a braid carry colours, the crossings at which two given colours meet can be
counted with their signs.

## Main definitions

* `Export.crossingCount β f z`: the count for the braid `β`, the colouring `f` of the positions
  where the strands start and the unordered pair `z` of colours.
-/

noncomputable section

namespace Export

open Braid

variable {n : ℕ} {κ : Type*}

open scoped Classical in
/-- The crossing count of the braid `β` for the colouring `f` of the starting positions and the
unordered pair `z = {x, y}` of colours. A word for `β` is read from its first letter, each strand
keeps the colour `f p` of the position `p` in which it starts, and a letter `σ i` counts `1` and
a letter `(σ i)⁻¹` counts `-1` when the two strands that it crosses have exactly the colours `x`
and `y`, the other letters counting `0`. The sum does not depend on the word
(`Braid.weightedExponent_congr`), so any word may be chosen.

See more: standard textbooks
Convention: the word is read from the left, which is the top of the braid, so colours sit at the top ends; a crossing counts once with its sign, so two colours have twice their linking number; for `z = {x, x}` each crossing of two strands of colour `x` counts once. -/
def crossingCount (β : BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) : ℤ :=
  weightedExponent (fun x y => if s(x, y) = z then 1 else 0)
    (FreeGroup.toWord (BraidGroup.mk_surjective n β).choose) f

end Export
