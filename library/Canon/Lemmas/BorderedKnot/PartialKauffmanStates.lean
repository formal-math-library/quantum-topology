/-
The generators of a crossing are its partial Kauffman states.
-/
import Canon.BorderedKnot.Crossing

/-!
# The partial Kauffman states of a crossing

A partial Kauffman state of a piece of a knot diagram chooses one corner at every crossing, a set of
intervals on the line above and a set of intervals on the line below, so that every region contains
exactly one of these: a chosen corner, an interval above that is not in the first set, an interval
below that is in the second set.  For a piece with one crossing these are the generators of its
bimodule.

## Main results

* `BorderedKnot.exists_crossingState_iff`: the generators of a crossing are its partial Kauffman
  states.
* `BorderedKnot.existsUnique_corner_iff`: the pairs of idempotents that are generators.
-/

namespace BorderedKnot

/-- A corner and a state above that fit are a generator, and the state below is determined. -/
private theorem exists_iff_fits {m k i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (q : Corner)
    (x y : IdemState m k) :
    (∃ X : CrossingState m k i, X.corner = q ∧ X.upper = x ∧ X.lower = y) ↔
      q.Fits i x.1 ∧ q.lowerState i x.1 = y.1 := by
  constructor
  · rintro ⟨X, rfl, rfl, rfl⟩
    exact ⟨X.2.2, rfl⟩
  · exact fun h => ⟨⟨(q, x), ⟨hi, him⟩, h.1⟩, rfl, rfl, Subtype.ext h.2⟩

/-- **The generators of a crossing are its partial Kauffman states.**  The crossing of the strands
`i` and `i + 1` cuts a slice with `m` strands into regions.  The region north of it contains the
interval `i` of the line above, the region south of it the interval `i` of the line below, and every
other region contains one interval `j` of the line above and the interval `j` of the line below; it
lies west of the crossing for `j = i - 1` and east of it for `j = i + 1`.  A corner `q` and sets `x`
and `y` of intervals of the two lines come from a generator exactly when every region contains
exactly one of the following: the corner `q`, an interval above that is not in `x`, an interval
below that is in `y`. -/
theorem exists_crossingState_iff {m k i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (q : Corner)
    (x y : IdemState m k) :
    (∃ X : CrossingState m k i, X.corner = q ∧ X.upper = x ∧ X.lower = y) ↔
      (if q = .north then 1 else 0) + (if i ∉ x.1 then 1 else 0) = 1 ∧
      (if q = .south then 1 else 0) + (if i ∈ y.1 then 1 else 0) = 1 ∧
      ∀ j ≤ m, j ≠ i → (if q = .west ∧ j = i - 1 ∨ q = .east ∧ j = i + 1 then 1 else 0) +
        (if j ∉ x.1 then 1 else 0) + (if j ∈ y.1 then 1 else 0) = 1 := by
  have hx : ∀ j ∈ x.1, j ≤ m := fun j hj =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Finset.mem_powersetCard.1 x.2).1 hj))
  have hy : ∀ j ∈ y.1, j ≤ m := fun j hj =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Finset.mem_powersetCard.1 y.2).1 hj))
  rw [exists_iff_fits hi him, Finset.ext_iff]
  cases q <;> simp only [Corner.Fits, Corner.lowerState] <;> grind

/-- **The generators of a crossing are pairs of idempotents.**  At the crossing of the strands `i`
and `i + 1`, exactly one corner belongs to the states `x` above and `y` below if and only if they
are equal or arise from a set `w` of intervals without `i`: the state `y` by adding `i`, the state
`x` by adding `i - 1` or `i + 1`. -/
theorem existsUnique_corner_iff {m k i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (x y : IdemState m k) :
    (∃! q, ∃ X : CrossingState m k i, X.corner = q ∧ X.upper = x ∧ X.lower = y) ↔
      x = y ∨ ∃ w, i ∉ w ∧ y.1 = insert i w ∧
        (x.1 = insert (i - 1) w ∨ x.1 = insert (i + 1) w) := by
  simp only [exists_iff_fits hi him]
  constructor
  · rintro ⟨q, ⟨h, h'⟩, -⟩
    cases q with
    | north => exact .inl (Subtype.ext h')
    | south => exact .inl (Subtype.ext h')
    | west => exact .inr ⟨x.1.erase (i - 1), fun hw => h.1 (Finset.mem_of_mem_erase hw), h'.symm,
        .inl (Finset.insert_erase h.2).symm⟩
    | east => exact .inr ⟨x.1.erase (i + 1), fun hw => h.1 (Finset.mem_of_mem_erase hw), h'.symm,
        .inr (Finset.insert_erase h.2).symm⟩
  · intro h
    have hc : y.1.card = x.1.card := y.card.trans x.card.symm
    refine existsUnique_of_exists_of_unique ?_ ?_
    · rcases h with rfl | ⟨w, hw, hy, hx | hx⟩
      · by_cases h : i ∈ x.1
        exacts [⟨.north, h, rfl⟩, ⟨.south, h, rfl⟩]
      · have : i - 1 ∉ w := fun h => by
          rw [hy, hx, Finset.insert_eq_self.2 h, Finset.card_insert_of_notMem hw] at hc
          omega
        refine ⟨.west, ⟨?_, hx ▸ Finset.mem_insert_self _ _⟩, ?_⟩
        · exact hx ▸ fun h => (Finset.mem_insert.1 h).elim (by omega) hw
        · simp [Corner.lowerState, hx, hy, Finset.erase_insert this]
      · have : i + 1 ∉ w := fun h => by
          rw [hy, hx, Finset.insert_eq_self.2 h, Finset.card_insert_of_notMem hw] at hc
          omega
        refine ⟨.east, ⟨?_, hx ▸ Finset.mem_insert_self _ _⟩, ?_⟩
        · exact hx ▸ fun h => (Finset.mem_insert.1 h).elim (by omega) hw
        · simp [Corner.lowerState, hx, hy, Finset.erase_insert this]
    · intro q r ⟨hq, hq'⟩ ⟨hr, hr'⟩
      rw [← hr', Finset.ext_iff] at hq'
      have h₀ := hq' i
      have h₁ := hq' (i - 1)
      cases q <;> cases r <;> simp only [Corner.Fits, Corner.lowerState] at * <;> grind

end BorderedKnot
