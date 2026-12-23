import Canon.Diagram.RecordCode
import Canon.Lemmas.Complexity.NatListCode
import Mathlib.Tactic

/-!
# Bounds on the record word of an oriented diagram

The record word `Diagram.PD.recordCode` of an oriented diagram with `n` crossings writes `n`, then
five numerals for every crossing, then one `0` for every component without crossings.  This file
holds the first facts on its size, which the tests of the problems whose inputs are such words
use: the numerals of a record are at most `2 n`, and the word is neither empty nor the numeral `1`
alone.

## Main results

* `Diagram.PD.edgeLabel_le_two_mul`, `Diagram.PD.le_two_mul_of_mem_recordList`: the labels of the
  edges, and with them all five numerals of a record, are at most `2 n`;
* `Diagram.PD.recordCode_ne_empty`, `Diagram.PD.recordCode_ne_natListCode_one`: no oriented
  diagram has the empty word, or the word of the list `[1]`.
-/

namespace Diagram

namespace PD

open Computability Complexity

variable (D : PD) (o : D.Orientation)

/-- The label of an edge of a diagram with `n` crossings is at most `2 n`. -/
theorem edgeLabel_le_two_mul (d : D.Dart) : D.edgeLabel o d ≤ 2 * D.numCrossings := by
  have h := (D.leavingEnd o d).1.isLt
  simp only [edgeLabel]
  split_ifs <;> omega

/-- Every numeral in the record of a crossing of a diagram with `n` crossings is at most
`2 n`. -/
theorem le_two_mul_of_mem_recordList (c : D.Crossing) {x : ℕ} (hx : x ∈ D.recordList o c) :
    x ≤ 2 * D.numCrossings := by
  have hc : 0 < D.numCrossings := c.pos
  simp only [recordList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact edgeLabel_le_two_mul D o _
  · exact edgeLabel_le_two_mul D o _
  · exact edgeLabel_le_two_mul D o _
  · exact edgeLabel_le_two_mul D o _
  · split_ifs <;> omega

/-- The word of an oriented diagram is not empty: it begins with the number of crossings. -/
theorem recordCode_ne_empty : D.recordCode o ≠ [] := fun h => by
  have h1 : D.recordCode o = natListCode [] := h
  exact List.cons_ne_nil _ _ (natListCode_inj.1 h1)

/-- The numeral `1` alone is the word of no oriented diagram: one crossing brings five more
numerals. -/
theorem recordCode_ne_natListCode_one : D.recordCode o ≠ natListCode [1] := fun h => by
  obtain ⟨hn, h2⟩ := List.cons.inj (natListCode_inj.1 h)
  have h3 := congrArg List.length h2
  simp [List.length_flatMap, recordList] at h3
  omega

end PD

end Diagram
