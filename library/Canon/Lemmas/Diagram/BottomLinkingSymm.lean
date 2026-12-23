/-
The linking matrix read off a sliced word is symmetric.
-/
import Canon.Diagram.BottomTangle
import Canon.Lemmas.Diagram.SlicedLookup

/-!
# Symmetry of the linking matrix of a sliced word

The linking matrix `Diagram.Sliced.bottomLinkingMatrix` counts, for two components, the pairs of
beads that are the two legs of one crossing, with the sign of the crossing.  The sign is computed
from the first bead of the pair; both legs of a crossing record the same kind of crossing, read
off the piece at the place of the crossing, so the count does not depend on the order of the two
components.

## Main results

* `Diagram.Sliced.beadAt_inv`: the kind of crossing recorded by a bead is that of the piece at
  its place.
* `Diagram.Sliced.bottomLinkingMatrix_symm`: the linking matrix of every word is symmetric.
-/

namespace Diagram

namespace Sliced

/-- The piece found at an end of a row is the piece standing at the returned place of the row. -/
theorem simplePiece_getElem? {s : List Elementary} {x : Bool × ℕ} {p : ℕ} {e : Elementary} {l : ℕ}
    (h : simplePiece s x = some (p, e, l)) : s[p]? = some e := by
  induction s generalizing x p with
  | nil => simp [simplePiece] at h
  | cons a s ih =>
    unfold simplePiece at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      simp
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨p', e', l'⟩, hq, hq'⟩ := h
      simp only [Prod.mk.injEq] at hq'
      obtain ⟨rfl, rfl, rfl⟩ := hq'
      simpa using ih hq

/-- A bead at a crossing records the kind of the piece standing at its place: the flag `inv` tells
whether that piece is a `crossNeg`. -/
theorem beadAt_inv {w : List (List Elementary)} {g : ℕ × Bool × ℕ} {c : ℕ × ℕ} {s inv a : Bool}
    (h : (Sum.inl (c, s, inv, a) : Bead) ∈ beadAt w g) :
    inv = decide ((layer w c.1)[c.2]? = some Elementary.crossNeg) := by
  unfold beadAt at h
  split at h
  · rename_i p l hp
    simp only [List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl, -⟩ := h
    have := simplePiece_getElem? hp
    simp [this]
  · rename_i p l hp
    simp only [List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl, -⟩ := h
    have := simplePiece_getElem? hp
    simp [this]
  · simp at h
  · simp at h
  · simp at h

/-- Two beads that record the kind of crossing of the piece at their place contribute the same
sign in either order. -/
theorem beadPairSign_comm (f : ℕ × ℕ → Bool) {b b' : Bead}
    (hb : ∀ c s inv a, b = Sum.inl (c, s, inv, a) → inv = f c)
    (hb' : ∀ c s inv a, b' = Sum.inl (c, s, inv, a) → inv = f c) :
    beadPairSign b b' = beadPairSign b' b := by
  rcases b with ⟨c, s, inv, a⟩ | m <;> rcases b' with ⟨c', s', inv', a'⟩ | m' <;>
    simp only [beadPairSign]
  have h1 := hb c s inv a rfl
  have h2 := hb' c' s' inv' a' rfl
  subst h1 h2
  by_cases hc : c = c'
  · subst hc
    by_cases hs : s = s'
    · simp [hs]
    · have hs' : ¬ s' = s := fun h => hs h.symm
      by_cases ha : a = a'
      · simp [hs, hs', ha]
      · have ha' : ¬ a' = a := fun h => ha h.symm
        simp [hs, hs', ha, ha']
  · have hc' : ¬ c' = c := fun h => hc h.symm
    simp [hc, hc']

/-- A double sum over two lists may be taken in either order. -/
theorem sum_map_sum_map_comm {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℤ) :
    (l.map fun a => (l'.map fun b => f a b).sum).sum =
      (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]

/-- Every bead of a component of a word is met at some end of the word. -/
theorem exists_mem_beadAt_of_mem_bottomBeads {w : List (List Elementary)} {n i : ℕ} {b : Bead}
    (h : b ∈ (bottomBeads w n).getD i []) : ∃ g, b ∈ beadAt w g := by
  rw [List.getD_eq_getElem?_getD] at h
  rcases hi : (bottomBeads w n)[i]? with _ | l
  · simp [hi] at h
  · rw [hi] at h
    have hl : l ∈ bottomBeads w n := List.mem_of_getElem? hi
    unfold bottomBeads at hl
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g, -, hg⟩ := List.mem_flatMap.1 h
    exact ⟨g, hg⟩

/-- The linking matrix read off a sliced word is symmetric, for every word and every number of
components. -/
theorem bottomLinkingMatrix_symm (w : List (List Elementary)) (n : ℕ) (i j : Fin n) :
    bottomLinkingMatrix w n i j = bottomLinkingMatrix w n j i := by
  unfold bottomLinkingMatrix
  congr 1
  rw [sum_map_sum_map_comm ((bottomBeads w n).getD j []) ((bottomBeads w n).getD i [])]
  refine congrArg List.sum (List.map_congr_left fun b hb => congrArg List.sum
    (List.map_congr_left fun b' hb' => ?_))
  obtain ⟨g, hg⟩ := exists_mem_beadAt_of_mem_bottomBeads hb
  obtain ⟨g', hg'⟩ := exists_mem_beadAt_of_mem_bottomBeads hb'
  refine beadPairSign_comm
    (fun c => decide ((layer w c.1)[c.2]? = some Elementary.crossNeg)) ?_ ?_
  · rintro c s inv a rfl
    exact beadAt_inv hg
  · rintro c s inv a rfl
    exact beadAt_inv hg'

end Sliced

end Diagram
