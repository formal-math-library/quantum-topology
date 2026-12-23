/-
The six loops of genus two in their cyclic order.
-/
import Canon.DAHA.GenusTwo.Operators
import Canon.Lemmas.GenusTwoDAHA.Hexagon

/-!
# The cyclic order of the six loops

In the cyclic order `B₁₃, A₁, B₁₂, A₂, B₂₃, A₃` each loop crosses exactly its two neighbours.
-/

noncomputable section

namespace GenusTwoDAHA

/-- The six loops in the cyclic order in which neighbours cross. -/
def hexLoop : ZMod 6 → Loop :=
  ![.B 1, .A 0, .B 2, .A 1, .B 0, .A 2]

/-- The place of a loop in the cyclic order. -/
def hexIndex : Loop → ZMod 6
  | .A k => ![1, 3, 5] k
  | .B k => ![4, 0, 2] k

/-- The loop at the place of a loop is that loop. -/
@[simp] theorem hexLoop_hexIndex (l : Loop) : hexLoop (hexIndex l) = l := by
  cases l with
  | A k => revert k; decide
  | B k => revert k; decide

/-- Neighbours in the cyclic order are the loops that cross. -/
theorem hexAdjacent_hexIndex (i k : Fin 3) :
    ¬ HexAdjacent (hexIndex (.A i)) (hexIndex (.A k)) ∧
      ¬ HexAdjacent (hexIndex (.B i)) (hexIndex (.B k)) ∧
      (HexAdjacent (hexIndex (.A i)) (hexIndex (.B k)) ↔ k ≠ i) ∧
      (HexAdjacent (hexIndex (.B i)) (hexIndex (.A k)) ↔ k ≠ i) :=
  (by decide : ∀ i k : Fin 3, ¬ HexAdjacent (hexIndex (.A i)) (hexIndex (.A k)) ∧
    ¬ HexAdjacent (hexIndex (.B i)) (hexIndex (.B k)) ∧
    (HexAdjacent (hexIndex (.A i)) (hexIndex (.B k)) ↔ k ≠ i) ∧
    (HexAdjacent (hexIndex (.B i)) (hexIndex (.A k)) ↔ k ≠ i)) i k

end GenusTwoDAHA
