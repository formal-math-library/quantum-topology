/-
A unit turn of the columns of any pictured grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.GridFlip
import Canon.Diagram.MoveBound.Proofs.TurnTwo

/-!
# Unit turns

The sweep covers grid numbers from three on, and a detour through three covers two.

* `LowDimensionalTopology.transfers_unitTurn`: a unit turn costs at most `8 n ^ 2` steps.
-/

open Grid Grid.Diagram

namespace LowDimensionalTopology

open GridPicture

variable {n B C : ℕ}

/-- A turn from grid number three on, by the sweep. -/
theorem transfers_unitTurn_of_three_le (hn : 3 ≤ n) (hB : pictureBound n ≤ B)
    {c : Fin n} {G G' : Grid.Diagram n} (hc : (c : ℕ) = 1) (hO : G'.O = G.O * finCycle c)
    (hX : G'.X = G.X * finCycle c) : Transfers ((n - 1) * (n + 3)) B G G' :=
  transfers_columnTurn hc hO hX (by omega) hB fun _ hi hper => flipsWithin hper hi hn hB

/-- **A unit turn of the columns** costs at most `8 n ^ 2` steps. -/
theorem transfers_unitTurn (hB : pictureBound n ≤ B) (hB₃ : n = 2 → pictureBound 3 ≤ B)
    (hC : C ≤ 10)
    (hsplit : n = 2 → ∀ {G : Grid.Diagram 2} {j x : Fin 2} {rO rX q : Fin 3}
      {H : Grid.Diagram 3}, ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) →
      G.X x = j → (q = x.castSucc ∨ q = x.succ) → G.IsSplitAt j rO rX q H →
      Transfers C B G H ∧ Transfers C B H G)
    {c : Fin n} {G G' : Grid.Diagram n} (hc : (c : ℕ) = 1) (hO : G'.O = G.O * finCycle c)
    (hX : G'.X = G.X * finCycle c) : Transfers (8 * n ^ 2) B G G' := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · obtain rfl : n = 2 := by have := c.isLt; omega
    refine (transfers_columnTurn_two (U := (3 - 1) * (3 + 3)) (hsplit rfl) (fun hc' hO' hX' => ?_)
      hc hO hX).mono (by omega)
    exact transfers_unitTurn_of_three_le le_rfl (hB₃ rfl) hc' hO' hX'
  · refine (transfers_unitTurn_of_three_le hn hB hc hO hX).mono ?_
    have : (n - 1) * (n + 3) ≤ n * (4 * n) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

end LowDimensionalTopology
