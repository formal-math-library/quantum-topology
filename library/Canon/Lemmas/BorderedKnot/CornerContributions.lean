/-
The local contributions of a crossing, by the directions of its ends.
-/
import Canon.BorderedKnot.Crossing

/-!
# The local Alexander and Maslov contributions

A corner of a crossing lies between two neighbouring ends of its strands.  Its contributions to the
Alexander and the Maslov function of a Kauffman state depend on the sign of the crossing and on
whether these two ends point away from the crossing or towards it.

## Main definition

* `BorderedKnot.Corner.pointAway`: whether the two ends beside a corner point away.

## Main result

* `BorderedKnot.Corner.alexander_maslov_eq`: the table of the contributions.
-/

namespace BorderedKnot.Corner

/-- Whether the two ends of strands beside a corner point away from the crossing. An end below the
crossing does so if it is not upward; an end above it continues the one below on the other side. -/
def pointAway (S : Finset ℕ) (i : ℕ) : Corner → Prop × Prop
  | north => (i + 1 ∈ S, i ∈ S)
  | south => (i ∉ S, i + 1 ∉ S)
  | west => (i + 1 ∈ S, i ∉ S)
  | east => (i ∈ S, i + 1 ∉ S)

/-- **The local contributions of a crossing.**  Let `ε` be the sign of the crossing.  The Alexander
and the Maslov contribution are `-ε / 2` and `-ε` between two ends that point away from it, `ε / 2`
and `0` between two ends that point towards it, and both are `0` at the other two corners. -/
theorem alexander_maslov_eq (S : Finset ℕ) (i : ℕ) (q : Corner) :
    ((q.pointAway S i).1 ∧ (q.pointAway S i).2 →
      q.alexander S i = -positiveSign S i / 2 ∧ q.maslov S i = -positiveSign S i) ∧
    (¬(q.pointAway S i).1 ∧ ¬(q.pointAway S i).2 →
      q.alexander S i = positiveSign S i / 2 ∧ q.maslov S i = 0) ∧
    (((q.pointAway S i).1 ↔ ¬(q.pointAway S i).2) →
      q.alexander S i = 0 ∧ q.maslov S i = 0) := by
  by_cases h : i ∈ S <;> by_cases h' : i + 1 ∈ S <;> cases q <;>
    norm_num [h, h', pointAway, alexander, maslov, betweenOutgoing, positiveSign, grading] <;> nofun

end BorderedKnot.Corner
