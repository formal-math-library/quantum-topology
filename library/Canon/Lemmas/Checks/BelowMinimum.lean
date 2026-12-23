/-
The states below a minimum.
-/
import Canon.BorderedKnot.Minimum

/-!
# The states below a minimum

A preferred state above a minimum determines one below it.  Away from the cup the occupied
intervals are moved, and the interval below the cup is occupied exactly when both neighbours of
the cup were.  For a leftmost minimum the intervals `0`, `1` and `2` give way to one interval,
occupied when two of them were, and all others move two places to the left.

## Main results

* `Checks.BelowMinimum.mem_iff`: the occupied intervals below a minimum at any place.
* `Checks.BelowMinimum.first_eq`: the state below a leftmost minimum.
-/

namespace Checks.BelowMinimum

open BorderedKnot

variable {m k : ℕ}

/-- Below a minimum at `c` the interval `c - 1` is occupied when both neighbours of the cup are,
the intervals to its left when they are above, those to its right when the ones two places further
are. -/
theorem mem_iff {c : ℕ} {z : IdemState m k} (h : IsPreferred m c z.1) (t : ℕ) :
    t ∈ (belowMinimum z h).1 ↔
      if t < c - 1 then t ∈ z.1 else if t = c - 1 then c - 1 ∈ z.1 ∧ c + 1 ∈ z.1
        else t + 2 ∈ z.1 := by
  obtain ⟨⟨hc, -⟩, h1, h2⟩ := h
  simp only [belowMinimum, Finset.mem_image, Finset.mem_erase, mergeInterval]
  constructor
  · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
    grind
  · intro ht
    split_ifs at ht with e1 e2
    · exact ⟨t, ⟨by grind, ht⟩, by grind⟩
    · exact ⟨c - 1, ⟨by grind, ht.1⟩, by grind⟩
    · exact ⟨t + 2, ⟨by grind, ht⟩, by grind⟩

/-- The state below a leftmost minimum: when two of the intervals `0`, `1` and `2` are occupied,
the interval `0` below is, when only one is, it is free; all others move two places to the left. -/
theorem first_eq {z : IdemState m k} (h : IsPreferred m 1 z.1) :
    (belowMinimum z h).1 =
      if (z.1 ∩ {0, 1, 2}).card = 2 then insert 0 ((z.1.filter (2 < ·)).image (· - 2))
      else (z.1.filter (2 < ·)).image (· - 2) := by
  have hcard : (z.1 ∩ {0, 1, 2}).card = 2 ↔ 0 ∈ z.1 ∧ 2 ∈ z.1 := by
    obtain ⟨-, h1, h2⟩ := h
    have e : z.1 ∩ {0, 1, 2} = ({0, 2} : Finset ℕ).filter (· ∈ z.1) := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      grind
    rw [e, Finset.filter_insert, Finset.filter_singleton]
    by_cases h0 : 0 ∈ z.1 <;> by_cases h2 : 2 ∈ z.1 <;> simp [h0, h2]
  ext t
  rw [mem_iff h]
  simp only [hcard]
  split_ifs with h1 h2 h3 h3 <;>
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] <;> grind

end Checks.BelowMinimum
