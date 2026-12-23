/-
Walks of sliced link diagrams given by lists.
-/
import Canon.Lemmas.Diagram.SlicedCycle

/-!
# Walks given by lists

In a sliced link diagram a list of ends without repetition, in which every end is followed by the
end that the strand enters next, the last one by the first, is the walk from its first end.

* `Diagram.Sliced.orbit_eq_of_isClosedChain`.
-/

namespace Diagram.Sliced

/-- A chain for a function runs through the iterates of its first member. -/
theorem eq_iterate_of_isChain {α : Type*} {f : α → α} (x : α) (l : List α) (y : α)
    (h : List.IsChain (fun a b => f a = b) (x :: l ++ [y])) :
    x :: l = List.iterate f x (l.length + 1) ∧ f^[l.length + 1] x = y := by
  induction l generalizing x with
  | nil =>
    rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
    exact ⟨rfl, h.1⟩
  | cons z l ih =>
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := ih _ h
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [h1]
      rfl
    · rw [List.length_cons, Function.iterate_succ_apply]
      exact h2

/-- **A closed chain of ends is the walk from its first end.** -/
theorem orbit_eq_of_isClosedChain {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) {l : List (ℕ × Bool × ℕ)}
    (hchain : List.IsChain (fun a b => next w a = b) (g :: l ++ [g])) (hnd : (g :: l).Nodup) :
    orbit w g = g :: l := by
  obtain ⟨hl, hclose⟩ := eq_iterate_of_isChain g l g hchain
  rw [hl] at hnd ⊢
  obtain ⟨L, hL, hmemL⟩ := exists_list_isEnd w
  have hsub : List.iterate (next w) g (l.length + 1) ⊆ L := fun z hz => by
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hz
    exact hmemL _ (hg.iterate_next hw i)
  have hle : l.length + 1 ≤ numEnds w := by
    have := (hnd.subperm hsub).length_le
    rwa [List.length_iterate, hL] at this
  have hne : ∀ i, 0 < i → i < l.length + 1 → (next w)^[i] g ≠ g := by
    intro i hi hil heq
    rw [← List.range_map_iterate] at hnd
    have := List.inj_on_of_nodup_map hnd (List.mem_range.2 hil)
      (List.mem_range.2 (Nat.succ_pos l.length)) heq
    omega
  obtain ⟨m, hm, hpos, heq, hmid, hlast⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have hm0 := hpos (by omega)
  have hm' : m = l.length + 1 := by
    rcases Nat.lt_trichotomy m (l.length + 1) with h | h | h
    · rcases hlast (by omega) with h' | h'
      · rw [(hg.iterate_next hw (m - 1)).exit.isOuter hw] at h'
        exact absurd h' Bool.false_ne_true
      · exact absurd h' (hne m hm0 h)
    · exact h
    · exact absurd hclose (hmid l.length h).2
  rw [show orbit w g = _ from heq, hm']

end Diagram.Sliced
