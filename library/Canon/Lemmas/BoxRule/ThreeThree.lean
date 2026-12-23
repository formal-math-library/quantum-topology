/-
The relations of the one-box rule on the seven Young diagrams with at most three boxes in the
first two columns and in the first two rows are contradictory for a ring in which the seven
elements are different.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The one-box rule on seven diagrams

* `TubaWenzl.eq_of_boxRule_three_three`: in a ring with elements `x`, `b2`, `b11`, `b3`, `b21`,
  `b111` for the diagrams `[1]`, `[2]`, `[1, 1]`, `[3]`, `[2, 1]`, `[1, 1, 1]`, the relations
  of the one-box rule among these diagrams and the empty one imply `b3 = b111`.
-/

namespace TubaWenzl

/-- In any ring, the relations of the one-box rule on the seven Young diagrams with at most
three boxes in the first two columns and in the first two rows force the elements of the row
and of the column of three boxes to coincide. -/
theorem eq_of_boxRule_three_three {A : Type*} [Ring A] (x b2 b11 b3 b21 b111 : A)
    (h1 : x * x = 1 + b2 + b11) (h2 : b2 * x = x + b3 + b21)
    (h3 : b11 * x = x + b21 + b111) (h4 : b3 * x = b2) (h5 : b111 * x = b11)
    (h6 : b21 * x = b2 + b11) : b3 = b111 := by
  have hs : (b3 + b111) * x = x * x - 1 := by
    linear_combination (norm := noncomm_ring) h4 + h5 - h1
  have hx3 : x * x * x = 3 • x + (b3 + b111) + 2 • b21 := by
    linear_combination (norm := noncomm_ring) h1 * x + h2 + h3
  have h21 : b21 * x = x * x - 1 := by
    linear_combination (norm := noncomm_ring) h6 - h1
  have hx4 : x * x * x * x = 6 • (x * x) - 3 • (1 : A) := by
    linear_combination (norm := noncomm_ring) hx3 * x + hs + 2 • h21
  have h : 3 • b21 = x * x * x - 3 • x := by
    linear_combination (norm := noncomm_ring)
      b21 * hx4 - h21 * (x * x * x - 6 • x) - x * hx4
  have hb21 : b21 = b3 + b111 := by
    linear_combination (norm := noncomm_ring) h + hx3
  have hY : b3 * x * x = x + b3 + b21 := by
    linear_combination (norm := noncomm_ring) h4 * x + h2
  have E : b3 * (x * x - 1) = x + b21 := by
    linear_combination (norm := noncomm_ring) hY
  linear_combination (norm := noncomm_ring)
    E * (x * x - 1) - b3 * hx4 - 4 • hY + h21 * x + 2 • hx3 - hb21

end TubaWenzl
