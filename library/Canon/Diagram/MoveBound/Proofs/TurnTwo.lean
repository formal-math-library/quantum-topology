/-
A column turn at grid number two, by way of grid number three.
-/
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.Grid.StabilizationSlide

/-!
# Column turns at grid number two

At grid number two a turn of the columns reverses the square, which the sweep does not cover.  A
stabilisation next to an `X`, a turn at grid number three and a destabilisation give the same.

* `LowDimensionalTopology.transfers_columnTurn_two`: the cost of such a turn.
-/

open Grid Grid.Diagram

namespace LowDimensionalTopology

variable {U C B : ℕ}

/-- `H` splits a row of `G` next to its `X`, as a decidable proposition. -/
private def SplitsNextTo (G : Grid.Diagram 2) (H : Grid.Diagram 3) : Prop :=
  ∃ (j x : Fin 2) (rO rX q : Fin 3),
    ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧ G.X x = j ∧
      (q = x.castSucc ∨ q = x.succ) ∧ (∀ i, H.O (q.succAbove i) = splitRow j rO (G.O i)) ∧
      (∀ i, H.X (q.succAbove i) = splitRow j rX (G.X i)) ∧ H.O q = rX ∧ H.X q = rO

private instance (G : Grid.Diagram 2) (H : Grid.Diagram 3) : Decidable (SplitsNextTo G H) := by
  unfold SplitsNextTo; infer_instance

/-- Turned diagrams of grid number two split into turned diagrams of grid number three. -/
private theorem exists_splitsNextTo_turn :
    ∀ G G' : Grid.Diagram 2, G'.O = G.O * finCycle (1 : Fin 2) →
      G'.X = G.X * finCycle (1 : Fin 2) →
      ∃ H H' : Grid.Diagram 3, H'.O = H.O * finCycle (1 : Fin 3) ∧
        H'.X = H.X * finCycle (1 : Fin 3) ∧ SplitsNextTo G H ∧ SplitsNextTo G' H' := by
  decide +kernel

/-- **A turn at grid number two** costs two splits next to an `X` and a turn at grid number
three. -/
theorem transfers_columnTurn_two
    (hsplit : ∀ {G : Grid.Diagram 2} {j x : Fin 2} {rO rX q : Fin 3} {H : Grid.Diagram 3},
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) → G.X x = j →
      (q = x.castSucc ∨ q = x.succ) → G.IsSplitAt j rO rX q H →
      Transfers C B G H ∧ Transfers C B H G)
    (hturn : ∀ {c : Fin 3} {H H' : Grid.Diagram 3}, (c : ℕ) = 1 → H'.O = H.O * finCycle c →
      H'.X = H.X * finCycle c → Transfers U B H H')
    {c : Fin 2} {G G' : Grid.Diagram 2} (hc : (c : ℕ) = 1) (hO : G'.O = G.O * finCycle c)
    (hX : G'.X = G.X * finCycle c) : Transfers (C + U + C) B G G' := by
  obtain rfl : c = 1 := Fin.ext hc
  obtain ⟨H, H', hO', hX', ⟨j, x, rO, rX, q, hr, hx, hq, hs⟩,
    j', x', rO', rX', q', hr', hx', hq', hs'⟩ := exists_splitsNextTo_turn G G' hO hX
  exact ((hsplit hr hx hq hs).1.trans (hturn (c := 1) rfl hO' hX')).trans (hsplit hr' hx' hq' hs').2

end LowDimensionalTopology
