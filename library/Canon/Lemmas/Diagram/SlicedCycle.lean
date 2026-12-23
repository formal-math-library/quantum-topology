/-
The walk around a component of a sliced link diagram closes up.
-/
import Canon.Diagram.Sliced
import Canon.Lemmas.Diagram.SlicedLookup

/-!
# The walk around a component of a sliced link diagram

In a sliced link diagram, a word `w` with `Diagram.IsSliced w 0 0`, every end of a piece is an
end of a piece of the neighbouring row, and the strand through a piece joins two of its ends.
Following a strand is therefore a bijection of the finite set of the ends of the pieces, and
the walk `Diagram.Sliced.orbit w g` from an end `g` of a piece comes back to `g` without having
entered a piece twice at the same end.

## Main definitions and results

* `Diagram.simpleThrough_simpleThrough_of_lt`: the strand through an end of a row, followed
  back from its other end, returns.
* `Diagram.Sliced.IsEnd w z`: the triple `z` is an end of a piece of `w`.
* `Diagram.Sliced.IsEnd.next_inj`: following a strand is injective on the ends of the pieces of
  a sliced link diagram.
* `Diagram.Sliced.exists_orbitAux_eq_iterate`: the recursion that computes an orbit lists the
  first entrances along the strand.
* `Diagram.Sliced.IsEnd.orbit_closed`: the walk around a component closes up.
-/

namespace Diagram

/-- The strand through an end of a row of pieces arrives at an end of the row. -/
theorem simpleThrough_snd_lt {s : List Elementary} {x : Bool × ℕ} (hx : x.2 < simpleEnds s x.1) :
    (simpleThrough s x).2 < simpleEnds s (simpleThrough s x).1 := by
  induction s generalizing x with
  | nil => simp [simpleEnds] at hx
  | cons e s ih =>
    rw [simpleEnds_cons] at hx
    by_cases h : x.2 < e.ends x.1
    · have h2 : (e.through x).2 < e.ends (e.through x).1 := by
        obtain ⟨b, a⟩ := x
        cases e <;> cases b <;> simp [Elementary.through, Elementary.ends] at h ⊢
      simp only [simpleThrough, h, if_true, simpleEnds_cons]
      omega
    · have h' := ih (x := (x.1, x.2 - e.ends x.1)) (by simp only; omega)
      simp only [simpleThrough, h, if_false, simpleEnds_cons]
      omega

/-- The strand through an end of a row of pieces, followed back from its other end, returns to
the end it started from. -/
theorem simpleThrough_simpleThrough_of_lt {s : List Elementary} {x : Bool × ℕ}
    (hx : x.2 < simpleEnds s x.1) : simpleThrough s (simpleThrough s x) = x := by
  induction s generalizing x with
  | nil => simp [simpleEnds] at hx
  | cons e s ih =>
    rw [simpleEnds_cons] at hx
    by_cases h : x.2 < e.ends x.1
    · have h2 : (e.through x).2 < e.ends (e.through x).1 ∧ e.through (e.through x) = x := by
        obtain ⟨b, a⟩ := x
        cases e <;> cases b <;> simp [Elementary.through, Elementary.ends] at h ⊢ <;> omega
      have h3 : simpleThrough (e :: s) x = e.through x := by simp [simpleThrough, h]
      rw [h3, simpleThrough, if_pos h2.1, h2.2]
    · have h4 := ih (x := (x.1, x.2 - e.ends x.1)) (by simp only; omega)
      have h3 : simpleThrough (e :: s) x =
          ((simpleThrough s (x.1, x.2 - e.ends x.1)).1,
            (simpleThrough s (x.1, x.2 - e.ends x.1)).2 +
              e.ends (simpleThrough s (x.1, x.2 - e.ends x.1)).1) := by
        simp [simpleThrough, h]
      rw [h3, simpleThrough, if_neg (by simp)]
      simp only [Nat.add_sub_cancel, Prod.mk.eta, h4]
      ext
      · rfl
      · simp only
        omega

namespace Sliced

/-! ### Rows of a sliced diagram -/

/-- In a sliced diagram the bottom of a row has as many ends as the top of the row below it. -/
theorem simpleEnds_layer_succ {w : List (List Elementary)} {b t : ℕ} (hw : IsSliced w b t) {j : ℕ}
    (hj : j + 1 < w.length) :
    simpleEnds (layer w j) false = simpleEnds (layer w (j + 1)) true := by
  induction w generalizing t j with
  | nil => simp at hj
  | cons s w ih =>
    obtain ⟨-, hw'⟩ := hw
    cases j with
    | zero =>
      cases w with
      | nil => simp at hj
      | cons s' w' => exact hw'.1.symm
    | succ j => exact ih hw' (by simpa using hj)

/-- In a sliced diagram without end points at the top, the first row has no upper ends. -/
theorem simpleEnds_layer_zero {w : List (List Elementary)} {b : ℕ} (hw : IsSliced w b 0) :
    simpleEnds (layer w 0) true = 0 := by
  cases w with
  | nil => rfl
  | cons s w => exact hw.1

/-- In a sliced diagram without end points at the bottom, the last row has no lower ends. -/
theorem simpleEnds_layer_last {w : List (List Elementary)} {t : ℕ} (hw : IsSliced w 0 t) {j : ℕ}
    (hj : j + 1 = w.length) : simpleEnds (layer w j) false = 0 := by
  induction w generalizing t j with
  | nil => simp at hj
  | cons s w ih =>
    obtain ⟨-, hw'⟩ := hw
    cases j with
    | zero =>
      cases w with
      | nil => exact hw'.symm
      | cons s' w' => simp at hj
    | succ j => exact ih hw' (by simpa using hj)

/-- A row beyond the end of the word has no ends. -/
theorem lt_length_of_lt_simpleEnds {w : List (List Elementary)} {z : ℕ × Bool × ℕ}
    (hz : z.2.2 < simpleEnds (layer w z.1) z.2.1) : z.1 < w.length := by
  by_contra h
  have : layer w z.1 = [] := by
    unfold layer
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  rw [this] at hz
  simp [simpleEnds] at hz

/-! ### Ends of pieces -/

/-- The triple `z` is an end of a piece of the word: its number is smaller than the number of
ends on its side of its row. -/
def IsEnd (w : List (List Elementary)) (z : ℕ × Bool × ℕ) : Prop :=
  z.2.2 < simpleEnds (layer w z.1) z.2.1

/-- The other end of the piece strand that starts at an end is an end. -/
theorem IsEnd.exit {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    IsEnd w (Sliced.exit w z) :=
  simpleThrough_snd_lt (s := layer w z.1) hz

/-- The other end of a piece strand leads back to the end it started from. -/
theorem IsEnd.exit_exit {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    Sliced.exit w (Sliced.exit w z) = z := by
  show (z.1, simpleThrough (layer w z.1) (simpleThrough (layer w z.1) z.2)) = z
  rw [simpleThrough_simpleThrough_of_lt hz]

/-- A sliced link diagram has no ends of pieces on its boundary. -/
theorem IsEnd.isOuter {w : List (List Elementary)} (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ}
    (hz : IsEnd w z) : Sliced.isOuter w z = false := by
  obtain ⟨j, b, a⟩ := z
  unfold IsEnd at hz
  cases b
  · simp only [Sliced.isOuter, Bool.false_eq_true, if_false, decide_eq_false_iff_not]
    intro h
    rw [simpleEnds_layer_last hw h] at hz
    omega
  · simp only [Sliced.isOuter, if_true, decide_eq_false_iff_not]
    rintro rfl
    rw [simpleEnds_layer_zero hw] at hz
    omega

/-- In a sliced link diagram every end of a piece is an end of a piece of the neighbouring
row. -/
theorem IsEnd.cross {w : List (List Elementary)} (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ}
    (hz : IsEnd w z) : IsEnd w (Sliced.cross z) := by
  have ho := hz.isOuter hw
  have hlen := lt_length_of_lt_simpleEnds hz
  obtain ⟨j, b, a⟩ := z
  unfold IsEnd at hz ⊢
  cases b
  · simp only [Sliced.isOuter, Bool.false_eq_true, if_false, decide_eq_false_iff_not] at ho
    simp only [Sliced.cross, Bool.false_eq_true, if_false]
    rw [← simpleEnds_layer_succ hw (by omega : j + 1 < w.length)]
    exact hz
  · simp only [Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
    simp only [Sliced.cross, if_true]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, simpleEnds_layer_succ hw hlen]
    exact hz

/-- In a sliced link diagram, seeing an end of a piece from the neighbouring row twice gives it
back. -/
theorem IsEnd.cross_cross {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {z : ℕ × Bool × ℕ} (hz : IsEnd w z) : Sliced.cross (Sliced.cross z) = z := by
  have ho := hz.isOuter hw
  obtain ⟨j, b, a⟩ := z
  cases b
  · simp [Sliced.cross]
  · simp only [Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
    simp only [Sliced.cross, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true]
    omega

/-- In a sliced link diagram a strand that enters a piece at an end enters the next piece at an
end. -/
theorem IsEnd.next {w : List (List Elementary)} (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ}
    (hz : IsEnd w z) : IsEnd w (Sliced.next w z) :=
  hz.exit.cross hw

/-- In a sliced link diagram two strands that enter the same piece at the same end came from
the same end. -/
theorem IsEnd.next_inj {w : List (List Elementary)} (hw : IsSliced w 0 0) {z z' : ℕ × Bool × ℕ}
    (hz : IsEnd w z) (hz' : IsEnd w z') (h : Sliced.next w z = Sliced.next w z') : z = z' := by
  have h1 : Sliced.exit w z = Sliced.exit w z' := by
    rw [← hz.exit.cross_cross hw, ← hz'.exit.cross_cross hw]
    exact congrArg Sliced.cross h
  rw [← hz.exit_exit, ← hz'.exit_exit, h1]

/-- In a sliced link diagram a strand followed from an end of a piece enters every piece at an
end. -/
theorem IsEnd.iterate_next {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {z : ℕ × Bool × ℕ} (hz : IsEnd w z) (i : ℕ) : IsEnd w ((Sliced.next w)^[i] z) := by
  induction i with
  | zero => exact hz
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next hw

/-- In a sliced link diagram a strand that comes back to an end after `j` pieces, having
passed it after `i` pieces, comes back to its first end after `j - i` pieces. -/
theorem IsEnd.eq_iterate_next_sub {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {z : ℕ × Bool × ℕ} (hz : IsEnd w z) {i j : ℕ} (hij : i ≤ j)
    (h : (Sliced.next w)^[i] z = (Sliced.next w)^[j] z) : (Sliced.next w)^[j - i] z = z := by
  induction i generalizing j with
  | zero => exact h.symm
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    rw [Nat.add_sub_add_right]
    exact ih (by omega) ((hz.iterate_next hw i).next_inj hw (hz.iterate_next hw j) h)

/-! ### The walk around a component -/

/-- One step of the recursion that computes an orbit. -/
theorem orbitAux_succ (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ) (n : ℕ)
    (g : ℕ × Bool × ℕ) :
    orbitAux w g₀ (n + 1) g = g :: (if isOuter w (exit w g) || decide (next w g = g₀) then []
      else orbitAux w g₀ n (next w g)) := rfl

/-- The recursion that computes an orbit returns the first `m` entrances along the strand, for
some `m` at most the fuel: it goes on as long as the strand does not leave the picture and is
not about to enter at `g₀`, and if it stops before the fuel is used up, one of the two has
happened. -/
theorem exists_orbitAux_eq_iterate (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ) (n : ℕ)
    (x : ℕ × Bool × ℕ) :
    ∃ m, m ≤ n ∧ (0 < n → 0 < m) ∧ orbitAux w g₀ n x = List.iterate (next w) x m ∧
      (∀ i, i + 1 < m →
        isOuter w (exit w ((next w)^[i] x)) = false ∧ (next w)^[i + 1] x ≠ g₀) ∧
      (m < n → isOuter w (exit w ((next w)^[m - 1] x)) = true ∨ (next w)^[m] x = g₀) := by
  induction n generalizing x with
  | zero =>
    exact ⟨0, le_rfl, fun h => absurd h (by omega), rfl, fun i hi => absurd hi (by omega),
      fun h => absurd h (by omega)⟩
  | succ n ih =>
    by_cases hc : isOuter w (exit w x) = true ∨ next w x = g₀
    · refine ⟨1, by omega, fun _ => Nat.one_pos, ?_, fun i hi => absurd hi (by omega),
        fun _ => ?_⟩
      · rw [orbitAux_succ, if_pos (by simpa using hc)]
        rfl
      · simpa using hc
    · obtain ⟨m, hm, hpos, heq, hmid, hlast⟩ := ih (next w x)
      refine ⟨m + 1, by omega, fun _ => Nat.succ_pos m, ?_, ?_, ?_⟩
      · rw [orbitAux_succ, if_neg (by simpa using hc), heq]
        rfl
      · intro i hi
        cases i with
        | zero =>
          simp only [not_or, Bool.not_eq_true] at hc
          simpa using hc
        | succ i =>
          have := hmid i (by omega)
          rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at this
      · intro h
        have h0 : 0 < m := hpos (by omega)
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have := hlast (by omega)
        rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
          at this
        rw [Nat.add_sub_cancel]
        exact this

/-- The ends of the pieces of a word can be listed without repetition in a list of length
`numEnds w`. -/
theorem exists_list_isEnd (w : List (List Elementary)) :
    ∃ L : List (ℕ × Bool × ℕ), L.length = numEnds w ∧ ∀ z, IsEnd w z → z ∈ L := by
  refine ⟨(List.range w.length).flatMap fun j =>
      ((List.range (simpleEnds (layer w j) true)).map fun a => (j, true, a)) ++
        ((List.range (simpleEnds (layer w j) false)).map fun a => (j, false, a)), ?_, ?_⟩
  · rw [length_flatMap_range w [] (fun s => simpleEnds s true + simpleEnds s false) _ w.length
      le_rfl (fun k _ => by simp [layer]), List.take_length]
    rfl
  · intro z hz
    have hlen := lt_length_of_lt_simpleEnds hz
    obtain ⟨j, b, a⟩ := z
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_range.2 hlen, ?_⟩
    unfold IsEnd at hz
    cases b
    · exact List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_range.2 hz, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_range.2 hz, rfl⟩)

/-- **The walk around a component closes up.**  In a sliced link diagram the strand followed
from an end of a piece enters every piece at an end, never leaves the picture, does not enter a
piece twice at the same end, and comes back to the end it started from. -/
theorem IsEnd.orbit_closed {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    (orbit w g).Nodup ∧ (∀ z ∈ orbit w g, IsEnd w z) ∧
      (∀ z ∈ orbit w g, Sliced.isOuter w (Sliced.exit w z) = false) ∧
      (orbit w g).getLast?.map (Sliced.next w) = some g ∧ g ∈ orbit w g := by
  obtain ⟨L, hL, hmemL⟩ := exists_list_isEnd w
  have hN : 0 < numEnds w := by
    rw [← hL]
    exact List.length_pos_of_mem (hmemL g hg)
  obtain ⟨m, hm, hpos, heq, hmid, hlast⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have hm0 := hpos hN
  have horb : orbit w g = List.iterate (Sliced.next w) g m := heq
  have hne : ∀ j, 0 < j → j < m → (Sliced.next w)^[j] g ≠ g := fun j h0 hj => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (hmid i hj).2
  have hnd : (List.iterate (Sliced.next w) g m).Nodup := by
    rw [← List.range_map_iterate]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    by_contra hij
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hne (j - i) (by omega) (by omega) (hg.eq_iterate_next_sub hw hlt.le h)
    · exact hne (i - j) (by omega) (by omega) (hg.eq_iterate_next_sub hw hlt.le h.symm)
  have hclose : (Sliced.next w)^[m] g = g := by
    by_cases hlt : m < numEnds w
    · rcases hlast hlt with h | h
      · rw [(hg.iterate_next hw (m - 1)).exit.isOuter hw] at h
        exact absurd h (by simp)
      · exact h
    · have hmN : m = numEnds w := by omega
      have hsub : List.iterate (Sliced.next w) g m ⊆ L := fun z hz => by
        obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hz
        exact hmemL _ (hg.iterate_next hw i)
      have hperm : (List.iterate (Sliced.next w) g m).Perm L :=
        (hnd.subperm hsub).perm_of_length_le (by rw [List.length_iterate, hL, hmN])
      have hin : (Sliced.next w)^[m] g ∈ List.iterate (Sliced.next w) g m :=
        hperm.mem_iff.2 (hmemL _ (hg.iterate_next hw m))
      obtain ⟨i, hi, hiter⟩ := List.mem_iterate.1 hin
      have h1 := hg.eq_iterate_next_sub hw hi.le hiter.symm
      by_cases hi0 : i = 0
      · subst hi0
        simpa using h1
      · exact absurd h1 (hne (m - i) (by omega) (by omega))
  refine ⟨horb ▸ hnd, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [horb] at hz
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hz
    exact hg.iterate_next hw i
  · intro z hz
    rw [horb] at hz
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hz
    exact (hg.iterate_next hw i).exit.isOuter hw
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [horb, List.iterate_add, List.getLast?_append]
    simp only [List.iterate, List.getLast?_singleton, Option.some_or, Option.map_some,
      Option.some.injEq]
    rw [Function.iterate_succ_apply'] at hclose
    exact hclose
  · rw [horb]
    exact List.mem_iterate.2 ⟨0, hm0, rfl⟩

end Sliced

end Diagram
