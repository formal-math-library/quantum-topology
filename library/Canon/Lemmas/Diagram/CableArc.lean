/-
The arcs described for the blackboard cable of a combinatorial link diagram pair its darts.
-/
import Canon.Diagram.CableArc
import Canon.Lemmas.Diagram.Component
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Blackboard cables: the arcs described pair the darts

The crossings of the cable of a diagram `D` with `m i` copies of the component `i` are numbered
through the triples `(c, a, b)` of `Diagram.PD.cableTriple`, and its arcs are described first on
these triples (`Diagram.PD.cableEdge`) and then on the numbered crossings
(`Diagram.PD.cableArc`).  This file proves that the arcs so described exchange the two ends of
every arc and never join a dart to itself: the two laws of the arcs of the cable
`Diagram.PD.cable`, which is defined over this file.

* `Diagram.PD.nextInCable_nextInCable`, `Diagram.PD.nextInCable_ne`: following a strand to the
  next crossing kept in the cable and back.
* `Diagram.PD.cableEdge_valid`, `Diagram.PD.cableEdge_cableEdge`, `Diagram.PD.cableEdge_ne`: the
  arcs described on the triples lead to triples that name crossings, and pair their darts.
* `Diagram.PD.cableArc_cableArc`, `Diagram.PD.cableArc_ne`: the arcs described on the numbered
  crossings pair the darts.
* `Diagram.PD.cableTriple_injective`: a crossing of the cable is determined by its triple.
-/

namespace Diagram

namespace PD

/-! ### The arcs described pair the darts -/

/-- The two ends of an arc lie on the same strand, so they have the same number of copies. -/
theorem strandMult_edge (D : PD) (m : D.Component → ℕ) (d : D.Dart) :
    D.strandMult m (D.edge d) = D.strandMult m d := by
  rw [strandMult, componentOf_edge, strandMult]

/-- Opposite darts of a crossing lie on the same strand, so they have the same number of copies. -/
theorem strandMult_opp (D : PD) (m : D.Component → ℕ) (d : D.Dart) :
    D.strandMult m (D.opp d) = D.strandMult m d := by
  rw [strandMult, componentOf_opp, strandMult]

/-- One step along a strand: along the arc and across the crossing at its other end. -/
def strandStep (D : PD) (d : D.Dart) : D.Dart := D.opp (D.edge d)

/-- The other end of the arc at a dart is opposite to the dart reached by one step along the strand.
-/
theorem edge_eq_opp_strandStep (D : PD) (d : D.Dart) : D.edge d = D.opp (D.strandStep d) := by
  rw [strandStep, opp_opp]

/-- From the dart opposite to the one reached by a step along the strand, the arc leads back to the
dart at which the step began. -/
theorem edge_opp_strandStep (D : PD) (d : D.Dart) : D.edge (D.opp (D.strandStep d)) = d := by
  rw [strandStep, opp_opp, D.edge_edge]

/-- Steps along a strand keep the direction. -/
theorem out_iterate_strandStep {D : PD} (o : D.Orientation) (d : D.Dart) (n : ℕ) :
    o.out (D.strandStep^[n] d) = o.out d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', strandStep, o.out_opp, o.out_edge, Bool.not_not, ih]

/-- Steps along a strand stay on the component. -/
theorem componentOf_iterate_strandStep (D : PD) (d : D.Dart) (n : ℕ) :
    D.componentOf (D.strandStep^[n] d) = D.componentOf d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', strandStep, componentOf_opp, componentOf_edge, ih]

/-- Different darts are carried to different darts by a step along their strands. -/
theorem strandStep_injective (D : PD) : Function.Injective D.strandStep := by
  intro d d' h
  have := congrArg (fun x => D.edge (D.opp x)) h
  simpa [edge_opp_strandStep] using this

/-- Opposite darts lie at the same crossing. -/
theorem opp_fst (D : PD) (d : D.Dart) : (D.opp d).1 = d.1 := rfl

/-- If the strand that leaves at a dart meets a crossing kept in the cable for the first time after
passing `t` crossings, and the bound of the search is at least `t`, then the search ends at the dart
at which the strand arrives there. -/
theorem nextInCableAux_eq (D : PD) (m : D.Component → ℕ) (t : ℕ) :
    ∀ (f : ℕ) (d : D.Dart), t ≤ f →
      (∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] d)).1) →
      D.InCable m (D.edge (D.strandStep^[t] d)).1 →
      D.nextInCableAux m f d = D.edge (D.strandStep^[t] d) := by
  induction t with
  | zero =>
    intro f d _ _ h
    rcases f with _ | f
    · rfl
    · have h' : D.InCable m (D.edge d).1 := h
      rw [nextInCableAux, if_pos h']
      rfl
  | succ t ih =>
    intro f d hf hs h
    rcases f with _ | f
    · omega
    · have h0 : ¬ D.InCable m (D.edge d).1 := hs 0 (Nat.succ_pos t)
      rw [nextInCableAux, if_neg h0]
      rw [ih f (D.opp (D.edge d)) (by omega)]
      · rfl
      · intro s hst
        exact hs (s + 1) (by omega)
      · exact h

/-- The search for the next crossing kept in the cable stays on the strand: the dart that it gives
has the same number of copies. -/
theorem strandMult_nextInCableAux (D : PD) (m : D.Component → ℕ) (f : ℕ) :
    ∀ d : D.Dart, D.strandMult m (D.nextInCableAux m f d) = D.strandMult m d := by
  induction f with
  | zero => intro d; exact D.strandMult_edge m d
  | succ f ih =>
    intro d
    rw [nextInCableAux]
    split_ifs
    · exact D.strandMult_edge m d
    · rw [ih, strandMult_opp, strandMult_edge]

/-- The dart at which a strand first arrives at a crossing kept in the cable has the same number of
copies as the dart at which the strand left. -/
theorem strandMult_nextInCable (D : PD) (m : D.Component → ℕ) (d : D.Dart) :
    D.strandMult m (D.nextInCable m d) = D.strandMult m d :=
  D.strandMult_nextInCableAux m _ d

/-- Following a strand from a dart one comes back to this dart after at most as many steps as there
are darts. -/
theorem exists_iterate_strandStep_eq (D : PD) (d : D.Dart) :
    ∃ N, 0 < N ∧ N ≤ 4 * D.numCrossings ∧ D.strandStep^[N] d = d := by
  have hcard : Fintype.card D.Dart = 4 * D.numCrossings := by
    simp [Dart, Crossing, ZMod.card, mul_comm]
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (4 * D.numCrossings + 1) => D.strandStep^[(i : ℕ)] d) (by simp [hcard])
  have key : ∀ a b : ℕ, a < b → b ≤ 4 * D.numCrossings →
      D.strandStep^[a] d = D.strandStep^[b] d →
      ∃ N, 0 < N ∧ N ≤ 4 * D.numCrossings ∧ D.strandStep^[N] d = d := by
    intro a b hab hb hh
    refine ⟨b - a, by omega, by omega, ?_⟩
    have hb' : b = a + (b - a) := by omega
    rw [hb', Function.iterate_add_apply] at hh
    exact (D.strandStep_injective.iterate a hh).symm
  rcases lt_or_gt_of_ne (fun hh => hij (Fin.ext hh) : (i : ℕ) ≠ j) with hlt | hgt
  · exact key i j hlt (by omega) h
  · exact key j i hgt (by omega) h.symm

/-- A strand that leaves a crossing kept in the cable arrives at a crossing kept in the cable after
passing fewer crossings than there are darts: at the latest when it comes back. -/
theorem exists_inCable_edge_iterate (D : PD) (m : D.Component → ℕ) (d : D.Dart)
    (hd : D.InCable m d.1) :
    ∃ t, t < 4 * D.numCrossings ∧ D.InCable m (D.edge (D.strandStep^[t] d)).1 := by
  obtain ⟨N, hN, hN', h⟩ := D.exists_iterate_strandStep_eq d
  refine ⟨N - 1, by omega, ?_⟩
  have : D.edge (D.strandStep^[N - 1] d) = D.opp d := by
    rw [edge_eq_opp_strandStep, ← Function.iterate_succ_apply' D.strandStep (N - 1) d,
      show (N - 1).succ = N by omega, h]
  rw [this]
  exact hd

/-- The dart given by `Diagram.PD.nextInCable` at a crossing kept in the cable: the strand passes
`t` crossings that are not kept, fewer than the bound of the search, and the dart is the one at
which it then arrives at a crossing that is kept. -/
theorem nextInCable_spec (D : PD) (m : D.Component → ℕ) (d : D.Dart) (hd : D.InCable m d.1) :
    ∃ t, t < 4 * D.numCrossings ∧
      (∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] d)).1) ∧
      D.InCable m (D.edge (D.strandStep^[t] d)).1 ∧
      D.nextInCable m d = D.edge (D.strandStep^[t] d) := by
  classical
  have hex : ∃ t, D.InCable m (D.edge (D.strandStep^[t] d)).1 := by
    obtain ⟨t, _, ht⟩ := D.exists_inCable_edge_iterate m d hd
    exact ⟨t, ht⟩
  obtain ⟨t0, ht0, ht0'⟩ := D.exists_inCable_edge_iterate m d hd
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex ht0'
  refine ⟨Nat.find hex, by omega, fun s hs => Nat.find_min hex hs, Nat.find_spec hex, ?_⟩
  exact D.nextInCableAux_eq m (Nat.find hex) _ d (by omega) (fun s hs => Nat.find_min hex hs)
    (Nat.find_spec hex)

/-- From a crossing kept in the cable, `Diagram.PD.nextInCable` leads to a crossing kept in the
cable. -/
theorem inCable_nextInCable (D : PD) (m : D.Component → ℕ) (d : D.Dart)
    (hd : D.InCable m d.1) : D.InCable m (D.nextInCable m d).1 := by
  obtain ⟨t, _, _, h, e⟩ := D.nextInCable_spec m d hd
  rw [e]
  exact h

/-- Following a strand backwards: from the dart at which the strand from `d` arrives after passing
`t` crossings, `s ≤ t` steps and one more arc lead to the dart reached from `d` in `t - s` steps. -/
theorem edge_iterate_strandStep_edge (D : PD) (d : D.Dart) (t : ℕ) :
    ∀ s, s ≤ t →
      D.edge (D.strandStep^[s] (D.edge (D.strandStep^[t] d))) = D.strandStep^[t - s] d := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [D.edge_edge]
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', strandStep, ih (by omega)]
    have h : t - s = (t - (s + 1)).succ := by omega
    rw [h, Function.iterate_succ_apply', edge_opp_strandStep]

/-- Following a strand from a crossing kept in the cable to the next such crossing and back gives
the dart at which one started. -/
theorem nextInCable_nextInCable (D : PD) (m : D.Component → ℕ) (d : D.Dart)
    (hd : D.InCable m d.1) : D.nextInCable m (D.nextInCable m d) = d := by
  obtain ⟨t, ht, hmin, hsurv, e⟩ := D.nextInCable_spec m d hd
  rw [e, nextInCable, D.nextInCableAux_eq m t _ _ (by omega)]
  · rw [D.edge_iterate_strandStep_edge d t t le_rfl, Nat.sub_self]
    rfl
  · intro s hs
    rw [D.edge_iterate_strandStep_edge d t s (by omega)]
    have h : t - s = (t - s - 1).succ := by omega
    rw [h, Function.iterate_succ_apply', strandStep, opp_fst]
    exact hmin _ (by omega)
  · rw [D.edge_iterate_strandStep_edge d t t le_rfl, Nat.sub_self]
    exact hd

/-- A strand that leaves a crossing kept in the cable at a dart does not arrive at this same dart.
-/
theorem nextInCable_ne (D : PD) (m : D.Component → ℕ) (d : D.Dart)
    (hd : D.InCable m d.1) : D.nextInCable m d ≠ d := by
  obtain ⟨t, _, _, _, e⟩ := D.nextInCable_spec m d hd
  rw [e]
  intro h
  have key : ∀ s, s ≤ t → D.edge (D.strandStep^[s] d) = D.strandStep^[t - s] d := by
    intro s hs
    have := D.edge_iterate_strandStep_edge d t s hs
    rwa [h] at this
  rcases Nat.even_or_odd' t with ⟨u, hu | hu⟩
  · have h1 := key u (by omega)
    rw [show t - u = u by omega] at h1
    exact D.edge_ne _ h1
  · have h1 := key u (by omega)
    rw [show t - u = u.succ by omega, Function.iterate_succ_apply', strandStep] at h1
    exact D.opp_ne _ h1.symm

/-- The darts `2` and `0` of a crossing lie on the same strand and have the same number of copies.
-/
theorem strandMult_two (D : PD) (m : D.Component → ℕ) (c : D.Crossing) :
    D.strandMult m (c, 2) = D.strandMult m (c, 0) := D.strandMult_opp m (c, 0)

/-- The darts `3` and `1` of a crossing lie on the same strand and have the same number of copies.
-/
theorem strandMult_three (D : PD) (m : D.Component → ℕ) (c : D.Crossing) :
    D.strandMult m (c, 3) = D.strandMult m (c, 1) := D.strandMult_opp m (c, 1)

/-- A triple that names a crossing of the cable lies over a crossing of the diagram that is kept in
the cable. -/
theorem CableValid.inCable {D : PD} {m : D.Component → ℕ} {t : D.Crossing × ℕ × ℕ}
    (h : D.CableValid m t) : D.InCable m t.1 :=
  ⟨by have := h.2; omega, by have := h.1; omega⟩

/-- The dart at a position smaller than the number of copies, on a side of the grid of a crossing
kept in the cable, lies at a triple that names a crossing of the cable. -/
theorem cableEntry_valid (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ)
    (hd : D.InCable m d.1) (hp : p < D.strandMult m d) :
    D.CableValid m (D.cableEntry m d p).1 := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · simp only [cableEntry, if_true, CableValid]
    exact ⟨h1, hp⟩
  · simp only [cableEntry, h10, if_false, if_true, CableValid]
    exact ⟨hp, by omega⟩
  · simp only [cableEntry, h20, h21, if_false, if_true, CableValid]
    exact ⟨by omega, by omega⟩
  · simp only [cableEntry, h30, h31, h32, if_false, CableValid]
    exact ⟨by omega, h0⟩

/-- The dart at any position of the side `d.2` of the grid of `d.1` lies at a crossing of this grid.
-/
theorem cableEntry_fst (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ) :
    (D.cableEntry m d p).1.1 = d.1 := by
  unfold cableEntry
  split_ifs <;> rfl

/-- The dart at any position of the side `d.2` of a grid is a dart `d.2` of its crossing. -/
theorem cableEntry_snd (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ) :
    (D.cableEntry m d p).2 = d.2 := by
  obtain ⟨c, i⟩ := d
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;> rfl

/-- From the dart at the position `p` of a side of a grid, the arc described on triples is the one
that leaves the grid at this position. -/
theorem cableEdge_cableEntry (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ)
    (hd : D.InCable m d.1) (hp : p < D.strandMult m d) :
    D.cableEdge m (D.cableEntry m d p) = D.cableExit m d p := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · simp [cableEdge, cableEntry]
  · simp only [cableEdge, cableEntry, h10, if_false, if_true]
    rw [if_neg (by omega)]
  · simp only [cableEdge, cableEntry, h20, h21, if_false, if_true]
    rw [if_neg (by omega)]
    congr 1
    omega
  · simp only [cableEdge, cableEntry, h30, h31, h32, if_false]
    rw [if_neg (by omega)]
    congr 1
    omega

/-- An arc that leaves the grid of a crossing kept in the cable, at a position smaller than the
number of copies, ends at a triple that names a crossing of the cable. -/
theorem cableExit_valid (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ)
    (hd : D.InCable m d.1) (hp : p < D.strandMult m d) :
    D.CableValid m (D.cableExit m d p).1 :=
  D.cableEntry_valid m _ _ (D.inCable_nextInCable m d hd)
    (by rw [D.strandMult_nextInCable]; omega)

/-- The arc described on triples leads back from the end of the arc that leaves a grid at the
position `p` of a side to the dart at this position. -/
theorem cableEdge_cableExit (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ)
    (hd : D.InCable m d.1) (hp : p < D.strandMult m d) :
    D.cableEdge m (D.cableExit m d p) = D.cableEntry m d p := by
  rw [cableExit, D.cableEdge_cableEntry m _ _ (D.inCable_nextInCable m d hd)
    (by rw [D.strandMult_nextInCable]; omega), cableExit,
    D.nextInCable_nextInCable m d hd, D.strandMult_nextInCable]
  congr 1
  omega

/-- An arc that leaves a grid on the side of the dart `d` does not end at a dart `d.2` of a crossing
of this grid. -/
theorem cableExit_ne (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ)
    (hd : D.InCable m d.1) (y : ℕ × ℕ) : D.cableExit m d p ≠ ((d.1, y), d.2) := by
  intro h
  have h1 := congrArg (fun z => z.1.1) h
  have h2 := congrArg (fun z => z.2) h
  simp only [cableExit, cableEntry_fst, cableEntry_snd] at h1 h2
  exact D.nextInCable_ne m d hd (Prod.ext h1 h2)

/-- The arcs described on triples lead from triples that name crossings of the cable to such
triples. -/
theorem cableEdge_valid (D : PD) (m : D.Component → ℕ) (x : (D.Crossing × ℕ × ℕ) × ZMod 4)
    (hx : D.CableValid m x.1) : D.CableValid m (D.cableEdge m x).1 := by
  obtain ⟨⟨c, a, b⟩, i⟩ := x
  have hs : D.InCable m c := hx.inCable
  obtain ⟨ha, hb⟩ := hx
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · by_cases h : 0 < a
    · simp only [cableEdge, if_true, if_pos h]
      exact ⟨by dsimp only; omega, hb⟩
    · simp only [cableEdge, if_true, if_neg h]
      exact D.cableExit_valid m (c, 0) b hs hb
  · by_cases h : b + 1 < D.strandMult m (c, 0)
    · simp only [cableEdge, h10, if_false, if_true, if_pos h]
      exact ⟨ha, h⟩
    · simp only [cableEdge, h10, if_false, if_true, if_neg h]
      exact D.cableExit_valid m (c, 1) a hs ha
  · by_cases h : a + 1 < D.strandMult m (c, 1)
    · simp only [cableEdge, h20, h21, if_false, if_true, if_pos h]
      exact ⟨h, hb⟩
    · simp only [cableEdge, h20, h21, if_false, if_true, if_neg h]
      exact D.cableExit_valid m (c, 2) _ hs (by omega)
  · by_cases h : 0 < b
    · simp only [cableEdge, h30, h31, h32, if_false, if_pos h]
      exact ⟨ha, by dsimp only; omega⟩
    · simp only [cableEdge, h30, h31, h32, if_false, if_neg h]
      exact D.cableExit_valid m (c, 3) _ hs (by omega)

/-- On the triples that name crossings of the cable the arcs described exchange the two ends of
every arc. -/
theorem cableEdge_cableEdge (D : PD) (m : D.Component → ℕ)
    (x : (D.Crossing × ℕ × ℕ) × ZMod 4) (hx : D.CableValid m x.1) :
    D.cableEdge m (D.cableEdge m x) = x := by
  obtain ⟨⟨c, a, b⟩, i⟩ := x
  have hs : D.InCable m c := hx.inCable
  obtain ⟨ha, hb⟩ := hx
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · by_cases h : 0 < a
    · have e : D.cableEdge m ((c, a, b), 0) = ((c, a - 1, b), 2) := by
        simp only [cableEdge, if_true, if_pos h]
      rw [e]
      simp only [cableEdge, h20, h21, if_false, if_true]
      rw [if_pos (by omega)]
      have : a - 1 + 1 = a := by omega
      rw [this]
    · have e : D.cableEdge m ((c, a, b), 0) = D.cableExit m (c, 0) b := by
        simp only [cableEdge, if_true, if_neg h]
      rw [e, D.cableEdge_cableExit m (c, 0) b hs hb]
      have : a = 0 := by omega
      simp [cableEntry, this]
  · by_cases h : b + 1 < D.strandMult m (c, 0)
    · have e : D.cableEdge m ((c, a, b), 1) = ((c, a, b + 1), 3) := by
        simp only [cableEdge, h10, if_false, if_true, if_pos h]
      rw [e]
      simp only [cableEdge, h30, h31, h32, if_false]
      rw [if_pos (by omega)]
      rfl
    · have e : D.cableEdge m ((c, a, b), 1) = D.cableExit m (c, 1) a := by
        simp only [cableEdge, h10, if_false, if_true, if_neg h]
      rw [e, D.cableEdge_cableExit m (c, 1) a hs ha]
      have : D.strandMult m (c, 0) - 1 = b := by omega
      simp only [cableEntry, h10, if_false, if_true, this]
  · by_cases h : a + 1 < D.strandMult m (c, 1)
    · have e : D.cableEdge m ((c, a, b), 2) = ((c, a + 1, b), 0) := by
        simp only [cableEdge, h20, h21, if_false, if_true, if_pos h]
      rw [e]
      simp only [cableEdge, if_true]
      rw [if_pos (by omega)]
      rfl
    · have e : D.cableEdge m ((c, a, b), 2) =
          D.cableExit m (c, 2) (D.strandMult m (c, 0) - 1 - b) := by
        simp only [cableEdge, h20, h21, if_false, if_true, if_neg h]
      rw [e, D.cableEdge_cableExit m (c, 2) _ hs (by omega)]
      have h1 : D.strandMult m (c, 1) - 1 = a := by omega
      have h2 : D.strandMult m (c, 0) - 1 - (D.strandMult m (c, 0) - 1 - b) = b := by omega
      simp only [cableEntry, h20, h21, if_false, if_true, h1, h2]
  · by_cases h : 0 < b
    · have e : D.cableEdge m ((c, a, b), 3) = ((c, a, b - 1), 1) := by
        simp only [cableEdge, h30, h31, h32, if_false, if_pos h]
      rw [e]
      simp only [cableEdge, h10, if_false, if_true]
      rw [if_pos (by omega)]
      have : b - 1 + 1 = b := by omega
      rw [this]
    · have e : D.cableEdge m ((c, a, b), 3) =
          D.cableExit m (c, 3) (D.strandMult m (c, 1) - 1 - a) := by
        simp only [cableEdge, h30, h31, h32, if_false, if_neg h]
      rw [e, D.cableEdge_cableExit m (c, 3) _ hs (by omega)]
      have h1 : b = 0 := by omega
      have h2 : D.strandMult m (c, 1) - 1 - (D.strandMult m (c, 1) - 1 - a) = a := by omega
      simp only [cableEntry, h30, h31, h32, if_false, h1, h2]

/-- On the triples that name crossings of the cable the two ends of an arc are different darts. -/
theorem cableEdge_ne (D : PD) (m : D.Component → ℕ) (x : (D.Crossing × ℕ × ℕ) × ZMod 4)
    (hx : D.CableValid m x.1) : D.cableEdge m x ≠ x := by
  obtain ⟨⟨c, a, b⟩, i⟩ := x
  have hs : D.InCable m c := hx.inCable
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · by_cases h : 0 < a
    · simp only [cableEdge, if_true, if_pos h]
      exact fun hh => h20 (congrArg Prod.snd hh)
    · simp only [cableEdge, if_true, if_neg h]
      exact D.cableExit_ne m (c, 0) b hs (a, b)
  · by_cases h : b + 1 < D.strandMult m (c, 0)
    · simp only [cableEdge, h10, if_false, if_true, if_pos h]
      exact fun hh => h31 (congrArg Prod.snd hh)
    · simp only [cableEdge, h10, if_false, if_true, if_neg h]
      exact D.cableExit_ne m (c, 1) a hs (a, b)
  · by_cases h : a + 1 < D.strandMult m (c, 1)
    · simp only [cableEdge, h20, h21, if_false, if_true, if_pos h]
      exact fun hh => h20 (congrArg Prod.snd hh).symm
    · simp only [cableEdge, h20, h21, if_false, if_true, if_neg h]
      exact D.cableExit_ne m (c, 2) _ hs (a, b)
  · by_cases h : 0 < b
    · simp only [cableEdge, h30, h31, h32, if_false, if_pos h]
      exact fun hh => h31 (congrArg Prod.snd hh).symm
    · simp only [cableEdge, h30, h31, h32, if_false, if_neg h]
      exact D.cableExit_ne m (c, 3) _ hs (a, b)

/-- The triple of a crossing of the cable names a crossing of the cable. -/
theorem cableTriple_valid (D : PD) (m : D.Component → ℕ)
    (x : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0))) :
    D.CableValid m (D.cableTriple m x) :=
  ⟨(D.cableCode m x).2.1.isLt, (D.cableCode m x).2.2.isLt⟩

/-- A triple that names a crossing of the cable is the triple of the crossing with its number. -/
theorem cableTriple_cableLabel (D : PD) (m : D.Component → ℕ)
    (x₀ : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)))
    (t : D.Crossing × ℕ × ℕ) (h : D.CableValid m t) :
    D.cableTriple m (D.cableLabel m x₀ t) = t := by
  rw [cableLabel, dif_pos h, cableTriple, Equiv.apply_symm_apply]

/-- A crossing of the cable has the number of its triple. -/
theorem cableLabel_cableTriple (D : PD) (m : D.Component → ℕ)
    (x₀ x : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0))) :
    D.cableLabel m x₀ (D.cableTriple m x) = x := by
  rw [cableLabel, dif_pos (D.cableTriple_valid m x)]
  simp [cableTriple]

/-- The arcs described on the numbered crossings exchange the two ends of every arc. -/
theorem cableArc_cableArc (D : PD) (m : D.Component → ℕ)
    (d : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4) :
    D.cableArc m (D.cableArc m d) = d := by
  have hv := D.cableEdge_valid m (D.cableTriple m d.1, d.2) (D.cableTriple_valid m d.1)
  have he := D.cableEdge_cableEdge m (D.cableTriple m d.1, d.2) (D.cableTriple_valid m d.1)
  simp only [cableArc, D.cableTriple_cableLabel m _ _ hv, Prod.mk.eta, he,
    D.cableLabel_cableTriple]

/-- The two ends of an arc described on the numbered crossings are different darts. -/
theorem cableArc_ne (D : PD) (m : D.Component → ℕ)
    (d : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4) :
    D.cableArc m d ≠ d := by
  intro h
  have hv := D.cableEdge_valid m (D.cableTriple m d.1, d.2) (D.cableTriple_valid m d.1)
  apply D.cableEdge_ne m (D.cableTriple m d.1, d.2) (D.cableTriple_valid m d.1)
  have h1 := congrArg (fun z => D.cableTriple m z.1) h
  have h2 := congrArg (fun z => z.2) h
  simp only [cableArc, D.cableTriple_cableLabel m _ _ hv] at h1 h2
  exact Prod.ext h1 h2

/-- A crossing of the cable is determined by its triple. -/
theorem cableTriple_injective (D : PD) (m : D.Component → ℕ) :
    Function.Injective (D.cableTriple m) := by
  intro x y h
  have := congrArg (D.cableLabel m x) h
  rwa [cableLabel_cableTriple, cableLabel_cableTriple] at this

end PD

end Diagram
