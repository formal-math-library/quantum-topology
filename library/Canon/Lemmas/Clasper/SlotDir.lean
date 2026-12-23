/-
The directions of the three slots of a node form a cyclic group.
-/
import Canon.Lemmas.Clasper.StdTube

/-!
# The directions of the slots

The directions of the three slots are the cube roots of unity, so the direction of a sum of slots
is the product of their directions.

## Main results

* `Clasper.slotDir_add`: the directions of the slots multiply as the slots add.
-/

noncomputable section

namespace Clasper

/-- The directions of the slots multiply as the slots add. -/
theorem slotDir_add (a b : Fin 3) : slotDir (a + b) = slotDir a * slotDir b := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [slotDir_eq_cases a, slotDir_eq_cases b, slotDir_eq_cases (a + b)]
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp <;> nlinarith

end Clasper
