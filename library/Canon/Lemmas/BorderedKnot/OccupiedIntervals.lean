/-
The numbers of occupied intervals on the two sides of a row.
-/
import Canon.BorderedKnot.Minimum

/-!
# Occupied intervals on the two sides of a row

The one-manifold of a row allows few numbers of occupied intervals on its two lines.  A crossing
has the same number on both, a maximum has one more below it and a minimum one more above it.  Pairs
of points on one line, with nothing on the other, allow half as many occupied intervals as there are
points.

## Main results

* `BorderedKnot.DAOperations.allowsOccupied_pairs`,
  `BorderedKnot.DAOperations.allowsOccupied_across`,
  `BorderedKnot.DAOperations.allowsOccupied_crossingArcs`,
  `BorderedKnot.DAOperations.allowsOccupied_maximumArcs`,
  `BorderedKnot.DAOperations.allowsOccupied_minimumArcs`: the numbers.
* `BorderedKnot.DAOperations.IsGradedBy.isAdapted_pairs`: for operations without incoming strands.
* `BorderedKnot.one_le_of_minimumOver`: a minimum has an occupied interval above it.
-/

namespace BorderedKnot

variable {m k k₂ c : ℕ}

/-- A line with `m` points has `m + 1` intervals. -/
theorem IdemState.le_add_one (x : IdemState m k) : k ≤ m + 1 := by
  simpa [x.card] using Finset.card_le_card (Finset.mem_powersetCard.1 x.2).1

/-- There are two points at a turn. -/
theorem card_filter_turn (hc : 1 ≤ c) (hcm : c + 1 ≤ m) :
    ((Finset.Icc 1 m).filter fun t => t = c ∨ t = c + 1).card = 2 := by
  rw [show ((Finset.Icc 1 m).filter fun t => t = c ∨ t = c + 1) = {c, c + 1} by
    ext t; simp; omega, Finset.card_pair (by omega)]

namespace DAOperations

/-- Pairs of the points of one line allow half as many occupied intervals as there are points. -/
theorem allowsOccupied_pairs {f g : ℕ → ℕ} : AllowsOccupied m k 0 0 (Sum.map f g) ↔ 2 * k = m := by
  simp [AllowsOccupied]

/-- Arcs that all run from line to line allow equally many occupied intervals on both lines. -/
theorem allowsOccupied_across {f g : ℕ → ℕ} :
    AllowsOccupied m k₂ m k (Sum.elim (fun t => .inr (f t)) fun t => .inl (g t)) ↔
      k₂ = k ∧ k ≤ m + 1 := by
  simp [AllowsOccupied, and_comm]

/-- A crossing has the same number of occupied intervals on both sides. -/
theorem allowsOccupied_crossingArcs :
    AllowsOccupied m k₂ m k (crossingArcs c) ↔ k₂ = k ∧ k ≤ m + 1 :=
  allowsOccupied_across

/-- A maximum has one more occupied interval below it. -/
theorem allowsOccupied_maximumArcs (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    AllowsOccupied (m + 2) k₂ m k (maximumArcs c) ↔ k₂ = k + 1 ∧ k ≤ m + 1 := by
  have h (t : ℕ) : ((maximumArcs c (.inl t)).isLeft ↔ t = c ∨ t = c + 1) ∧
      ((maximumArcs c (.inl t)).isRight ↔ ¬ (t = c ∨ t = c + 1)) := by
    simp only [maximumArcs, Sum.elim_inl]
    split_ifs <;> simp [*]
  have h2 := card_filter_turn hc (show c + 1 ≤ m + 2 by omega)
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (m + 2))
    fun t => t = c ∨ t = c + 1
  rw [h2, Nat.card_Icc] at h3
  simp only [AllowsOccupied, h, h2,
    show ∀ t, (maximumArcs c (.inr t)).isRight = false from fun _ => rfl]
  constructor
  · rintro ⟨s, hs, e, e'⟩
    simp at e'
    omega
  · rintro ⟨rfl, hk⟩
    exact ⟨k, by omega, by omega, by simp⟩

/-- A minimum has one more occupied interval above it. -/
theorem allowsOccupied_minimumArcs (hc : 1 ≤ c) (hcm : c + 1 ≤ m) :
    AllowsOccupied (m - 2) k₂ m k (minimumArcs c) ↔ k = k₂ + 1 ∧ k ≤ m := by
  have h (t : ℕ) : (minimumArcs c (.inr t)).isRight ↔ t = c ∨ t = c + 1 := by
    simp only [minimumArcs, Sum.elim_inr]
    split_ifs <;> simp [*]
  have h' (t : ℕ) : (minimumArcs c (.inl t)).isRight = true ∧
    (minimumArcs c (.inl t)).isLeft = false := ⟨rfl, rfl⟩
  simp only [AllowsOccupied, h, h', card_filter_turn hc hcm]
  constructor
  · rintro ⟨s, hs, e, e'⟩
    simp at hs e
    omega
  · rintro ⟨rfl, hk⟩
    exact ⟨k₂, by simp; omega, by simp, by omega⟩

/-- Operations without incoming strands that are graded by pairs of the points are adapted to these
pairs if half as many intervals are occupied as there are points. -/
theorem IsGradedBy.isAdapted_pairs {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {f : ℕ → ℕ}
    (h : X.IsGradedBy (Sum.map f id)) (hk : X.Gen → 2 * k = m) : X.IsAdapted (Sum.map f id) :=
  ⟨h, fun ⟨g⟩ => allowsOccupied_pairs.2 (hk g)⟩

/-- Operations without outgoing strands that are graded by a one-manifold are adapted to it if half
as many intervals are occupied as there are points. -/
theorem IsGradedBy.isAdapted_of_no_outgoing {S : Finset ℕ} {X : DAOperations 0 0 ∅ m k S}
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : X.IsGradedBy W) (hk : 2 * k = m) : X.IsAdapted W := by
  refine ⟨h, fun _ => ⟨0, by simp, by simp, ?_⟩⟩
  rw [Finset.filter_true_of_mem fun t ht => ?_, hk, Nat.card_Icc]
  · omega
  · obtain ⟨hm, -⟩ := h.1 (Sum.inr t) (Finset.inr_mem_disjSum.2 ht)
    revert hm
    cases W (Sum.inr t) <;> simp [boundaryPoints]

end DAOperations

/-- The iterated product that gives a minimum has generators only if an interval above it is
occupied. -/
theorem one_le_of_minimumOver {S₂ : Finset ℕ} :
    ∀ (c : ℕ) (S : Finset ℕ), (minimumOver m k S₂ c S).Gen → 1 ≤ k
  | 0, _, g => absurd (show IsPreferred m 0 _ from g.2).1.1 (by decide)
  | 1, _, g => by
    obtain ⟨z, -, -, h⟩ := (g : {z : IdemState m k // IsPreferred m 1 z.1})
    exact z.card ▸ Finset.card_pos.2 (h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩)
  | c + 2, _, g => one_le_of_minimumOver (c + 1) _ g.1.1.1.1

end BorderedKnot
