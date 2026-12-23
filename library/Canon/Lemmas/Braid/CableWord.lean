import Mathlib.Data.List.Range
import Mathlib.Data.List.Flatten

/-!
# The word of a crossing of two cables

Two adjacent cables of `m` strands each cross by `m²` crossings of single strands. With the
strands numbered from `0` and the cables from `0`, cable `k` consists of the strands
`m k, …, m k + m - 1`. When cable `k` crosses cable `k + 1`, its last strand crosses the `m`
strands of the other cable first, then its last but one strand, and so on down to its first
strand; a strand that starts at the position `j` crosses by the crossings at the positions
`j, j + 1, …, j + m - 1`, in this order.

* `Braid.cableWord m k`: the list of the positions of these `m²` crossings, in the order in
  which they are made.
-/

namespace Braid

/-- The positions of the `m²` crossings by which cable `k` crosses cable `k + 1`, for cables
of `m` strands, in the order in which the crossings are made: for `s = m - 1, …, 0` the
positions `m k + s, m k + s + 1, …, m k + s + m - 1`. -/
def cableWord (m k : ℕ) : List ℕ :=
  (List.range m).reverse.flatMap fun s => (List.range m).map fun t => m * k + s + t

/-- The number of crossings is `m²`. -/
theorem length_cableWord (m k : ℕ) : (cableWord m k).length = m * m := by
  simp [cableWord, List.length_flatMap]

/-- Every crossing of the word lies between the first strand of cable `k` and the last strand
of cable `k + 1`. -/
theorem le_of_mem_cableWord {m k i : ℕ} (h : i ∈ cableWord m k) :
    m * k ≤ i ∧ i + 2 ≤ m * (k + 2) := by
  simp only [cableWord, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨s, hs, t, ht, rfl⟩ := h
  refine ⟨by omega, ?_⟩
  rw [Nat.mul_add]
  omega

end Braid
