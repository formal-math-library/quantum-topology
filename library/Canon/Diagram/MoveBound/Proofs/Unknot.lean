/-
Proof of the polynomial bound on Reidemeister moves for the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.Batch
import Canon.Diagram.MoveBound.Proofs.Drawing.Drawing
import Canon.Diagram.MoveBound.Proofs.EndGame
import Canon.Diagram.MoveBound.Proofs.FirstSheet
import Canon.Diagram.MoveBound.Proofs.GridMoveCosts
import Canon.Diagram.MoveBound.Proofs.NoWindow
import Canon.Diagram.MoveBound.Proofs.Pieces

/-!
# A polynomial bound on Reidemeister moves for the unknot

The proof of Lackenby's theorem from its parts: a drawing on a grid of size linear in the number of
crossings, a first spanning disc of weight exponential in the square of that size, rounds that
lower the weight by a fixed polynomial proportion, and an end game linear in the weight left.
-/

namespace Diagram

open LowDimensionalTopology

/-- Proof of Lackenby's polynomial bound on Reidemeister moves for the unknot.

Route: Lackenby combines Dynnikov's moves on arc presentations with normal surfaces: a spanning disc
of exponential binding weight in admissible form, generalised exchange moves at parallel vertices of
low valence, which lower the weight by a polynomial proportion, and branched surfaces and normal
sums to show that such vertices abound. The plan is followed on combinatorial models. The diagram is
drawn on a grid of number at most `4c` (`LowDimensionalTopology.exists_pictured_of_diagram`), and an extremal
normal pattern on the exterior of the grid gives a spanning disc, read as matchings in the pages, of
weight at most `2 ^ (600 N²)`, where `N` is its grid number after the stabilisations named below
(`LowDimensionalTopology.exists_first_sheet`). A tight disc has no window of radius `20000 N²`
(`LowDimensionalTopology.Matching.Sheet.IsTight.not_isWindow_windowRadius`), so it has a
long run of twins of low valence, and one batch of exchanges there lowers the weight by a fixed
proportion (`LowDimensionalTopology.exists_round`). Below a polynomial threshold the disc is simplified point
by point down to grid number two (`LowDimensionalTopology.exists_isTrivial_of_endThreshold`). On rounded
pictures of the grids each move is a polynomial number of Reidemeister moves
(`LowDimensionalTopology.transfers_unitTurn_le`, `LowDimensionalTopology.transfers_cyclicPermutation_le`,
`LowDimensionalTopology.transfers_stabilization_le`), and the grid number bounds the crossings, as Dynnikov
notes (`LowDimensionalTopology.crossingNumber_le_pictureBound`). Departures: stabilisations first make the
twist of the rim zero, so there is no winding vertex; windows are refuted by a cochain along ladders
of parallel tiles rather than by branched surfaces; a lightest matching surface replaces
re-normalisation after each round, and batches of twin moves stand for generalised exchange moves.
The statement is unchanged. -/
theorem reidemeisterMoves_unknot_le_proved (c : ℕ) (D : PlaneDiagram 1)
    (hD : D.IsDiagramOf Knot.unknot) (hc : D.crossingNumber = c) :
    ∃ n ≤ (236 * c) ^ 11, ∃ E : Fin (n + 1) → PlaneDiagram 1, E 0 = D ∧
      (∀ i : Fin n, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧ (E (Fin.last n)).IsTrivial ∧
      ∀ i, (E i).crossingNumber ≤ (7 * c) ^ 2 := by
  refine exists_steps_isTrivial_of_grid hc (exists_pictured_of_diagram hc)
    (fun {m H H'} hm _ h => ?_)
    (fun hN _ hR htw hpic hs => exists_first_sheet hD hN hR htw hpic hs)
    (fun _ hs x => hs.not_isWindow_windowRadius x)
    (fun {n} _ s hn hs m a hm ha hr => ?_) (fun {n} s hn hT => ?_)
  · refine (transfers_stabilization_le (n := m + 1) (pictureBound_mono (by omega))
      (pictureBound_mono hm) le_rfl h).1.mono ?_
    calc 21 * (m + 1) ^ 2 ≤ 21 * (8 * c) ^ 2 := mul_sq_le_mul_sq hm
      _ ≤ 10 ^ 12 * c ^ 4 := by
        rw [mul_pow]
        have : c ^ 2 ≤ c ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
  · have hB₃ : pictureBound 3 ≤ pictureBound (8 * c) := pictureBound_mono (by
      have := NeZero.pos n; omega)
    exact exists_batch hn s hs
      (fun hk h => transfers_cyclicPermutation_le hB₃ (pictureBound_mono hn) hk h)
      (fun hk h => transfers_stabilization_le hB₃ (pictureBound_mono hn) hk h) m a hm ha hr
  · obtain ⟨i, -, -⟩ := id s.pictured
    have hB₃ : pictureBound 3 ≤ pictureBound (8 * c) := pictureBound_mono (by
      have := i.pos; omega)
    exact exists_isTrivial_of_endThreshold hn s
      (fun hk hi hO hX => (transfers_unitTurn_le hB₃ (pictureBound_mono (hk.trans hn)) hi hO
        hX).mono (mul_sq_le_mul_sq hk))
      (fun hk h => transfers_stabilization_le hB₃ (pictureBound_mono hn) hk h) hT

end Diagram
