/-
The walks of one sliced link diagram above another.
-/
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Diagram.SlicedStack

/-!
# The walks of one sliced link diagram above another

In the word of one sliced link diagram followed by that of another, every strand is followed as
in its own word, those of the second one so many rows lower.

* `Diagram.Sliced.orbit_append_left`, `Diagram.Sliced.orbit_append_right`: its walks.
-/

namespace Diagram

namespace Sliced

/-- An end moved down by `n` rows. -/
def shiftEnd (n : ℕ) (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := (g.1 + n, g.2)

/-- The walk from an end is the list of the iterates up to the first return. -/
theorem exists_period {w : List (List Elementary)} (hw : IsSliced w 0 0) {g : ℕ × Bool × ℕ}
    (hg : IsEnd w g) :
    ∃ m, orbit w g = List.iterate (next w) g m ∧ (next w)^[m] g = g ∧ 0 < m ∧
      ∀ i, 0 < i → i < m → (next w)^[i] g ≠ g := by
  obtain ⟨L, hL, hmemL⟩ := exists_list_isEnd w
  have hN : 0 < numEnds w := hL ▸ List.length_pos_of_mem (hmemL g hg)
  obtain ⟨m, -, hpos, heq, hmid, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have hclose := (hg.orbit_closed hw).2.2.2.1
  change orbit w g = _ at heq
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hpos hN; omega⟩
  simp only [heq, List.getLast?_eq_getElem?, List.length_iterate, Nat.add_sub_cancel,
    List.getElem?_eq_getElem, Nat.lt_succ_self, List.getElem_iterate, Option.map_some,
    Option.some.injEq] at hclose
  refine ⟨m + 1, heq, by rwa [Function.iterate_succ_apply'], m.succ_pos, fun i h0 hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  exact (hmid i hi).2

/-- A map of ends that commutes with following strands carries walks to walks. -/
theorem orbit_map {w W : List (List Elementary)} (hw : IsSliced w 0 0) (hW : IsSliced W 0 0)
    {f : ℕ × Bool × ℕ → ℕ × Bool × ℕ} (hf : Function.Injective f)
    (hend : ∀ g, IsEnd w g → IsEnd W (f g) ∧ next W (f g) = f (next w g))
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) : orbit W (f g) = (orbit w g).map f := by
  have hit : ∀ i, (next W)^[i] (f g) = f ((next w)^[i] g) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (hend _ (hg.iterate_next hw i)).2
  obtain ⟨m, hm, hc, h0, hmin⟩ := exists_period hw hg
  obtain ⟨M, hM, hC, H0, hMin⟩ := exists_period hW (hend g hg).1
  obtain rfl : M = m := by
    rcases Nat.lt_trichotomy M m with h | h | h
    · exact absurd (hf (by rw [← hit, hC])) (hmin M H0 h)
    · exact h
    · exact absurd (by rw [hit, hc]) (hMin m h0 h)
  rw [hM, hm, ← List.range_map_iterate, ← List.range_map_iterate, List.map_map]
  exact List.map_congr_left fun i _ => hit i

variable {w w' : List (List Elementary)}

/-- The upper rows of a juxtaposed word. -/
theorem layer_append_left {j : ℕ} (hj : j < w.length) : layer (w ++ w') j = layer w j := by
  simp [layer, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- The lower rows of a juxtaposed word. -/
theorem layer_append_right (j : ℕ) : layer (w ++ w') (j + w.length) = layer w' j := by
  simp [layer, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The walks in the upper word. -/
theorem orbit_append_left (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0) {g : ℕ × Bool × ℕ}
    (hg : IsEnd w g) : orbit (w ++ w') g = orbit w g := by
  refine (orbit_map (f := id) hw (isSliced_stack hw hw') Function.injective_id (fun z hz =>
      ?_) hg).trans
    (List.map_id _)
  have hl := layer_append_left (w' := w') (lt_length_of_lt_simpleEnds hz)
  refine ⟨by unfold IsEnd at hz ⊢; rw [id, hl]; exact hz, ?_⟩
  simp [next, exit, hl]

/-- The walks in the lower word. -/
theorem orbit_append_right (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0) {g : ℕ × Bool × ℕ}
    (hg : IsEnd w' g) :
    orbit (w ++ w') (shiftEnd w.length g) = (orbit w' g).map (shiftEnd w.length) := by
  refine orbit_map hw' (isSliced_stack hw hw') (fun a b h => ?_) (fun z hz => ?_) hg
  · obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    simpa [shiftEnd] using h
  have hl := layer_append_right (w := w) (w' := w') z.1
  refine ⟨by unfold IsEnd at hz ⊢; simp only [shiftEnd]; rw [hl]; exact hz, ?_⟩
  have ho := hz.exit.isOuter hw'
  rcases e : simpleThrough (layer w' z.1) z.2 with ⟨_ | _, q⟩ <;>
    simp only [exit, isOuter, e, Bool.false_eq_true, if_true, if_false, decide_eq_false_iff_not]
      at ho <;>
    simp only [next, exit, cross, shiftEnd, hl, e, Bool.false_eq_true, if_true, if_false] <;>
    refine Prod.ext ?_ rfl <;> simp only <;> omega

end Sliced

end Diagram
