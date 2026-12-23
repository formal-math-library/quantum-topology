/-
The directions of the strands in a disc of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Disc

/-!
# Directed discs

An orientation of a knot diagram gives a direction to the strands of each of its discs.  It tells
which crossings of the disc are negative.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.IsDirected`: a direction of the strands of a disc.
* `RefinedNotions.JonesUnknot.Disc.negative`: the number of negative crossings of a disc.

## Main results

* `RefinedNotions.JonesUnknot.Disc.IsDirected.rim_attach`: the directions at the places where a new
  crossing is added.
-/

namespace RefinedNotions.JonesUnknot.Disc

/-- `u` gives a direction to the strands of a disc: it tells whether the strand leaves its crossing
at a dart. -/
structure IsDirected (A : Disc) (u : ℕ → Bool) : Prop where
  /-- A strand leaves a crossing opposite to where it arrives. -/
  opp : ∀ c < A.size, ∀ i < 2, u (4 * c + i + 2) = !u (4 * c + i)
  /-- An arc leaves one of its ends and arrives at the other one. -/
  edge : ∀ e ∈ A.edges, u e.2 = !u e.1

/-- The number of negative crossings of a disc, where `u` tells whether the strand leaves its
crossing at a dart. -/
def negative (A : Disc) (u : ℕ → Bool) : ℕ :=
  A.over.zipIdx.countP fun c => (u (4 * c.2) == u (4 * c.2 + 1)) == c.1

variable {A : Disc} {u : ℕ → Bool} {r : ℕ} {b : Bool}

theorem negative_single (b : Bool) (u : ℕ → Bool) :
    (single b).negative u = if (u 0 == u 1) == b then 1 else 0 := by
  simp [negative, single, List.countP_cons]

/-- A direction of the strands does not depend on the first place of the rim. -/
theorem isDirected_rotate_iff {p : ℕ} : (A.rotate p).IsDirected u ↔ A.IsDirected u :=
  ⟨fun h => ⟨h.opp, h.edge⟩, fun h => ⟨h.opp, h.edge⟩⟩

/-- A new crossing is negative or not. -/
theorem negative_attach (hA : A.IsWellFormed) : (A.attach r b).negative u = A.negative u +
    if (u (4 * A.size) == u (4 * A.size + 1)) == b then 1 else 0 := by
  simp [negative, Disc.attach, List.zipIdx_append, hA.length_over, List.countP_cons]

/-- A direction of a disc with one more crossing is one of the disc. -/
theorem IsDirected.of_attach (h : (A.attach r b).IsDirected u) : A.IsDirected u where
  opp c hc := h.opp c (Nat.lt_succ_of_lt hc)
  edge e he := h.edge e (List.mem_append_left _ he)

/-- The directions at the places where a new crossing is added. -/
theorem IsDirected.rim_attach (h : (A.attach r b).IsDirected u) (hr : r ≤ A.rim.length) :
    (A.rim.take r).map u = (List.range' (4 * A.size) r).reverse.map fun d => !u d := by
  refine List.ext_getElem (by simpa using hr) fun i h1 h2 => ?_
  have h3 : i < ((A.rim.take r).zip (List.range' (4 * A.size) r).reverse).length := by
    simpa using h1
  have h4 := h.edge _ (List.mem_append_right _ (List.getElem_mem h3))
  rw [List.getElem_zip] at h4
  rw [List.getElem_map, List.getElem_map, h4, Bool.not_not]

end RefinedNotions.JonesUnknot.Disc
