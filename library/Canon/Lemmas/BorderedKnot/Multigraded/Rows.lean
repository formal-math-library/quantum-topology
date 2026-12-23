/-
The directions below a row, and the bimodule of a minimum below a type D structure.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Closing

/-!
# Rows of a diagram

The directions on the line below a row are those that its piece gives.  Below a type D structure
whose pairing does not join the two ends of a minimum, the bimodule of the minimum has a tensor
product, and this keeps the outer intervals free.

## Main results

* `ComparisonTheorems.Strands.nextLine_of_orientedRow`: the directions below a row.
* `ComparisonTheorems.Strands.box_minimumArcs`: the tensor product with a minimum.
* `ComparisonTheorems.Strands.minimumOver_avoids`: its states have no outer interval.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot BorderedKnot.StateSum Diagram Sliced DAOperations

/-- The vertical strands on the left of a row join two lines that start in the same way. -/
theorem exists_append_of_orientedRow {s : List Elementary} : ∀ {p : ℕ} {t b : List Bool},
    orientedRow (List.replicate p Elementary.id ++ s) t b = true →
      ∃ l t' b', l.length = p ∧ t = l ++ t' ∧ b = l ++ b' ∧ orientedRow s t' b' = true
  | 0, t, b, h => ⟨[], t, b, rfl, rfl, rfl, h⟩
  | p + 1, x :: t, y :: b, h => by
    rw [List.replicate_succ, List.cons_append, orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨l, t', b', rfl, rfl, rfl, h'⟩ := exists_append_of_orientedRow h.2
    exact ⟨x :: l, t', b', rfl, rfl, by rw [h.1]; rfl, h'⟩
  | p + 1, [], b, h => by simp [List.replicate_succ, orientedRow] at h
  | p + 1, _ :: _, [], h => by simp [List.replicate_succ, orientedRow] at h

/-- **The directions below a row are those of the line below its piece.** -/
theorem nextLine_of_orientedRow {s : List Elementary} {t b : List Bool}
    (hs : s.countP (· ≠ .id) = 1) (h : orientedRow s t b = true) :
    (pieceOfRow s b).nextLine t = some b := by
  obtain ⟨q, hne, heq⟩ := exists_eq_replicate hs
  rw [heq] at h
  obtain ⟨l, t', b', hl, rfl, rfl, h'⟩ := exists_append_of_orientedRow h
  rw [pieceOfRow, pieceKind_eq_turnPiece, pieceIndex_eq_turnAt]
  clear h heq
  generalize turnPiece s = e at h' hne ⊢
  cases e
  · exact absurd rfl hne
  all_goals
    rcases t' with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b' with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
      simp [orientedRow] at h'
    all_goals
      obtain ⟨rfl, -⟩ := eq_of_orientedRow_replicate h'.2
      first
        | simp [Piece.nextLine, hl, h']; done
        | (obtain rfl := Bool.eq_not.2 (Ne.symm h'.1); simp [Piece.nextLine, ← hl])

/-- Below states without outer intervals, those of the bimodule of a minimum are without them. -/
theorem minimumOver_avoids {m k : ℕ} {S₂ : Finset ℕ} : ∀ (c : ℕ) (S : Finset ℕ)
    (g : (minimumOver m k S₂ c S).Gen),
    (0 ∉ ((minimumOver m k S₂ c S).right g).1 ∧ m ∉ ((minimumOver m k S₂ c S).right g).1) →
      0 ∉ ((minimumOver m k S₂ c S).left g).1 ∧ m - 2 ∉ ((minimumOver m k S₂ c S).left g).1
  | 0, _, g, h => avoidsOuter_belowMinimum g.2 h
  | 1, _, g, h => avoidsOuter_belowMinimum g.2 h
  | i + 2, S, g, h => by
    obtain ⟨⟨⟨⟨g, A⟩, hA⟩, B⟩, hB⟩ := g
    have hB' : (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2)).right A =
        (positiveCrossing m k S (i + 1)).left B := hB
    have h1 := avoidsOuter_lowerState B.2.1.1 B.2.1.2 h B.corner
    have h2 := avoidsOuter_lowerState A.2.1.1 A.2.1.2
      ((congrArg (fun s : IdemState m k => 0 ∉ s.1 ∧ m ∉ s.1) hB').mpr h1) A.corner
    exact minimumOver_avoids (i + 1) _ g
      ((congrArg (fun s : IdemState m k => 0 ∉ s.1 ∧ m ∉ s.1) hA).mpr h2)

/-- A bimodule with the arcs of a minimum below a type D structure whose pairing does not join its
ends. -/
theorem box_minimumArcs {m k c : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    {X : DAOperations m k S 0 0 ∅} (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    {T : DAOperations (m - 2) (k - 1) (minimumPoints c S) m k S}
    (hT : T.IsDABimodule) (hTA : T.IsGradedBy (minimumArcs c))
    (hX : X.IsDABimodule) (hXA : X.IsGradedBy (Sum.map f id)) (hf : f c ≠ c + 1) :
    T.IsBoxDefined X ∧ (T.box X).IsDABimodule ∧
      (T.box X).IsGradedBy (Sum.map (minimumPairing c f) id) :=
  have hs := settled_minimum hc hcm hTA hXA hf hX
  have hB := hs.isDABimodule_box hT hX
  ⟨hs.isBoxDefined, hB, isGradedBy_box_minimum hc hcm hTA hXA hf hB⟩

end ComparisonTheorems.Strands
