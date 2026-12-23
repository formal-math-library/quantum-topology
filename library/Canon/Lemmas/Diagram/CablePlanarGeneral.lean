/-
Face potentials on the arcs of the blackboard cables of a planar diagram, whatever the numbers of
copies.
-/
import Canon.Lemmas.Diagram.CableArc
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Cables of planar diagrams: face potentials for arbitrary numbers of copies

Every integer flow on the arcs `Diagram.PD.cableArc` described for the blackboard cable of a
planar code `D` has a face potential, for every choice `m` of the numbers of copies of the
components, components that are removed included
(`Diagram.PD.IsPlanar.exists_potential_cableArc`).  By the flow criterion
`Diagram.PD.isPlanar_iff_flows_coboundaries`, a code is planar exactly when every integer flow on
it has a face potential, so the arcs satisfy Euler's formula for the sphere
(`Diagram.PD.IsPlanar.faceCount_cableArc`): they are the arcs of a diagram in the plane
(`Diagram.PD.isPlanarPairing_cableArc`), which the cable `Diagram.PD.cable`, defined over this
file, takes as its planarity.  The cable with the same number of copies of every component is
also treated in `Canon.Lemmas.Diagram.CablePlanar`, by counting faces on a model of the cable.

Let `w` be an integer flow on the arcs of the cable.

* The sums of `w` over the parallel arcs of the bands of the cable form a flow `Z` on the code
  `D` without the removed components, in which a strand that is kept runs straight across the
  crossings with removed strands (`Diagram.PD.sideFlux_nextInCable`,
  `Diagram.PD.sum_sideFlux_eq_zero`).
* Such a flow has a face potential `B` (`Diagram.PD.IsPlanar.exists_potential_nextInCable`):
  twice the flow, carried along the strands that are kept and zero on the removed ones
  (`Diagram.PD.arrivalValue`), is a flow on the planar code `D`, and its potential takes the
  same value on the two sides of a removed strand.
* Inside the grid that replaces a crossing of `D` the potential is defined by crossing the arcs
  of the grid from one corner (`Diagram.PD.gridBase`, `Diagram.PD.gridPot`); it is the potential
  of `w` there (`Diagram.PD.eq_gridPot_sub_gridPot`), along the sides of the grid it falls by
  the values of `w` (`Diagram.PD.gridPot_cableEntry`), and so it agrees across the bands
  between the grids when the corners carry the values of `B` (`Diagram.PD.gridPot_cableExit`,
  `Diagram.PD.gridPot_cableEdge`).
-/

namespace Diagram

namespace PD

/-! ### Following a strand to the next crossing that is kept -/

section Arrival

variable (D : PD) (m : D.Component → ℕ)

/-- A step along a strand stays on the strand, so the number of copies is the same. -/
theorem strandMult_strandStep (d : D.Dart) :
    D.strandMult m (D.strandStep d) = D.strandMult m d := by
  rw [strandStep, strandMult_opp, strandMult_edge]

/-- Any number of steps along a strand stays on the strand. -/
private theorem strandMult_iterate_strandStep (d : D.Dart) (t : ℕ) :
    D.strandMult m (D.strandStep^[t] d) = D.strandMult m d := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', strandMult_strandStep, ih]

variable {D m}

/-- Both strands through a crossing kept in the cable are drawn at least once. -/
theorem InCable.strandMult_pos {c : D.Crossing} (h : D.InCable m c) (i : ZMod 4) :
    0 < D.strandMult m (c, i) := by
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2
  · rw [strandMult_two]
    exact h.1
  · rw [strandMult_three]
    exact h.2

/-- At a crossing that is not kept in the cable, the strand across a strand that is drawn is
removed. -/
theorem strandMult_rot_eq_zero {d : D.Dart} (h : ¬ D.InCable m d.1)
    (hd : 0 < D.strandMult m d) : D.strandMult m (D.rot d) = 0 := by
  by_contra h0
  have h0' : 0 < D.strandMult m (D.rot d) := Nat.pos_of_ne_zero h0
  obtain ⟨c, i⟩ := d
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  rcases hi i with rfl | rfl | rfl | rfl
  · exact h ⟨hd, h0'⟩
  · have h1 : 0 < D.strandMult m (c, 2) := h0'
    have h2 : 0 < D.strandMult m (c, 0) := by omega
    exact h ⟨h2, hd⟩
  · have h1 : 0 < D.strandMult m (c, 3) := h0'
    have h2 : 0 < D.strandMult m (c, 0) := by omega
    have h3 : 0 < D.strandMult m (c, 1) := by omega
    exact h ⟨h2, h3⟩
  · have h1 : 0 < D.strandMult m (c, 0) := h0'
    have h3 : 0 < D.strandMult m (c, 1) := by omega
    exact h ⟨h1, h3⟩

variable (m)

open Classical in
/-- The value of a function `Z` on the darts, with the opposite sign, at the dart at which the
strand that leaves at `d` first arrives at a crossing kept in the cable; zero if the strand
meets no such crossing. -/
noncomputable def arrivalValue (Z : D.Dart → ℤ) (d : D.Dart) : ℤ :=
  if h : ∃ t, D.InCable m (D.edge (D.strandStep^[t] d)).1 then
    -Z (D.edge (D.strandStep^[Nat.find h] d))
  else 0

variable {m}

/-- The value at the arrival of a strand, when the strand first arrives at a crossing kept in
the cable after passing `t` crossings. -/
theorem arrivalValue_eq (Z : D.Dart → ℤ) {d : D.Dart} {t : ℕ}
    (hmin : ∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] d)).1)
    (ht : D.InCable m (D.edge (D.strandStep^[t] d)).1) :
    arrivalValue m Z d = -Z (D.edge (D.strandStep^[t] d)) := by
  classical
  have h : ∃ t, D.InCable m (D.edge (D.strandStep^[t] d)).1 := ⟨t, ht⟩
  have e : Nat.find h = t := (Nat.find_eq_iff h).2 ⟨ht, hmin⟩
  rw [arrivalValue, dif_pos h, e]

/-- The value at the arrival of a strand that meets no crossing kept in the cable is zero. -/
theorem arrivalValue_eq_zero (Z : D.Dart → ℤ) {d : D.Dart}
    (h : ∀ t, ¬ D.InCable m (D.edge (D.strandStep^[t] d)).1) : arrivalValue m Z d = 0 := by
  classical
  rw [arrivalValue, dif_neg fun ⟨t, ht⟩ => h t ht]

/-- If the arc at `d` ends at a crossing kept in the cable, the strand arrives there. -/
theorem arrivalValue_of_inCable_edge (Z : D.Dart → ℤ) {d : D.Dart}
    (h : D.InCable m (D.edge d).1) : arrivalValue m Z d = -Z (D.edge d) :=
  arrivalValue_eq Z (t := 0) (fun s hs => absurd hs (Nat.not_lt_zero s)) h

/-- If the arc at `d` ends at a crossing that is not kept, the strand runs across it. -/
theorem arrivalValue_strandStep (Z : D.Dart → ℤ) {d : D.Dart}
    (h : ¬ D.InCable m (D.edge d).1) :
    arrivalValue m Z (D.strandStep d) = arrivalValue m Z d := by
  classical
  by_cases hex : ∃ t, D.InCable m (D.edge (D.strandStep^[t] d)).1
  · have hmin : ∀ s < Nat.find hex, ¬ D.InCable m (D.edge (D.strandStep^[s] d)).1 :=
      fun s hs => Nat.find_min hex hs
    have hspec := Nat.find_spec hex
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := by
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | h1
      · rw [h0] at hspec
        exact absurd hspec h
      · exact ⟨_, h1⟩
    rw [ht] at hmin hspec
    have hmin' : ∀ s < t, ¬ D.InCable m (D.edge (D.strandStep^[s] (D.strandStep d))).1 := by
      intro s hs
      rw [← Function.iterate_succ_apply]
      exact hmin (s + 1) (by omega)
    have hspec' : D.InCable m (D.edge (D.strandStep^[t] (D.strandStep d))).1 := by
      rw [← Function.iterate_succ_apply]
      exact hspec
    rw [arrivalValue_eq Z hmin hspec, arrivalValue_eq Z hmin' hspec', Function.iterate_succ_apply]
  · rw [arrivalValue_eq_zero Z fun t ht => hex ⟨t, ht⟩, arrivalValue_eq_zero Z fun t ht => hex
      ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩]

/-- On a strand that is removed no crossing is kept. -/
theorem arrivalValue_of_strandMult_eq_zero (Z : D.Dart → ℤ) {d : D.Dart}
    (h : D.strandMult m d = 0) : arrivalValue m Z d = 0 := by
  refine arrivalValue_eq_zero Z fun t ht => ?_
  have h1 := ht.strandMult_pos (D.edge (D.strandStep^[t] d)).2
  rw [Prod.mk.eta, strandMult_edge, strandMult_iterate_strandStep, h] at h1
  exact absurd h1 (lt_irrefl 0)

/-- From a crossing kept in the cable the strand arrives where `Diagram.PD.nextInCable` says. -/
theorem arrivalValue_of_inCable (Z : D.Dart → ℤ) {d : D.Dart} (h : D.InCable m d.1) :
    arrivalValue m Z d = -Z (D.nextInCable m d) := by
  obtain ⟨t, -, hmin, ht, e⟩ := D.nextInCable_spec m d h
  rw [e]
  exact arrivalValue_eq Z hmin ht

end Arrival

/-- **Face potentials across removed strands.**  Let `D` be a planar code in which some
components are removed and the strands of the others run straight across the crossings with
them.  Let `Z` be an integer function on the darts at the crossings that are kept, which changes
sign along the arcs so obtained and has sum zero around every crossing kept.  Then there is a
rational function `B` on these darts with `B (rot d) = B d - Z d` and, for the other end `d'` of
the arc at `d`, `B d' = B d - Z d`: a face potential of `Z` on the code without the removed
components. -/
theorem IsPlanar.exists_potential_nextInCable {D : PD} (hD : D.IsPlanar) (m : D.Component → ℕ)
    (Z : D.Dart → ℤ) (hZ : ∀ d, D.InCable m d.1 → Z (D.nextInCable m d) = -Z d)
    (hc : ∀ c, D.InCable m c → ∑ i : ZMod 4, Z (c, i) = 0) :
    ∃ B : D.Dart → ℚ, ∀ d, D.InCable m d.1 →
      B (D.rot d) = B d - Z d ∧ B (D.nextInCable m d) = B d - Z d := by
  -- the flow `W` on the whole code: twice `Z`, carried along the strands across removed ones
  set F : D.Dart → ℤ := arrivalValue m Z with hF
  have hFin : ∀ d, D.InCable m d.1 → F d = Z d := fun d hd => by
    rw [hF, arrivalValue_of_inCable Z hd, hZ d hd, neg_neg]
  have hFedge : ∀ d, D.InCable m d.1 → F (D.edge d) = -Z d := fun d hd => by
    have h := arrivalValue_of_inCable_edge (m := m) Z (d := D.edge d) (by rwa [D.edge_edge])
    rw [hF, h, D.edge_edge]
  have hFstep : ∀ d, ¬ D.InCable m (D.edge d).1 → F (D.opp (D.edge d)) = F d := fun d hd =>
    arrivalValue_strandStep Z hd
  have hF0 : ∀ d, D.strandMult m d = 0 → F d = 0 := fun d hd =>
    arrivalValue_of_strandMult_eq_zero Z hd
  set W : D.Dart → ℤ := fun d => F d - F (D.edge d) with hW
  have hW1 : ∀ d, W (D.edge d) = -W d := fun d => by
    simp only [hW, D.edge_edge]
    ring
  have hWin : ∀ d, D.InCable m d.1 → W d = 2 * Z d := fun d hd => by
    simp only [hW]
    rw [hFin d hd, hFedge d hd]
    ring
  have hW0 : ∀ d, D.strandMult m d = 0 → W d = 0 := fun d hd => by
    simp only [hW]
    rw [hF0 d hd, hF0 (D.edge d) (by rw [strandMult_edge, hd]), sub_zero]
  have hWopp : ∀ d, ¬ D.InCable m d.1 → W d + W (D.opp d) = 0 := fun d hd => by
    have h1 : F (D.opp d) = F (D.edge d) := by
      have := hFstep (D.edge d) (by rwa [D.edge_edge])
      rwa [D.edge_edge] at this
    have h2 : F (D.edge (D.opp d)) = F d := by
      have := hFstep (D.edge (D.opp d)) (by rwa [D.edge_edge])
      rw [D.edge_edge, D.opp_opp] at this
      exact this.symm
    simp only [hW]
    rw [h1, h2]
    ring
  have hW2 : ∀ c, ∑ i : ZMod 4, W (c, i) = 0 := fun c => by
    by_cases hcc : D.InCable m c
    · have h1 : ∑ i : ZMod 4, W (c, i) = 2 * ∑ i : ZMod 4, Z (c, i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hWin (c, i) hcc
      rw [h1, hc c hcc, mul_zero]
    · have h1 : ∑ i : ZMod 4, W (c, i) = W (c, 0) + W (c, 1) + W (c, 2) + W (c, 3) :=
        Fin.sum_univ_four _
      have h2 := hWopp (c, 0) hcc
      have h3 := hWopp (c, 1) hcc
      have e2 : D.opp (c, 0) = (c, 2) := rfl
      have e3 : D.opp (c, 1) = (c, 3) := rfl
      rw [e2] at h2
      rw [e3] at h3
      rw [h1]
      linarith
  obtain ⟨G, hG1, hG2⟩ := hD.exists_flow_potential W hW1 hW2
  have hGrot : ∀ d, G (D.rot d) = G (D.edge d) := fun d => by
    have := hG1 (D.edge d)
    rwa [D.edge_edge] at this
  -- across a crossing with a removed strand the potential is the same on both sides of it
  have hcross : ∀ e : D.Dart, ¬ D.InCable m e.1 → 0 < D.strandMult m e →
      G (D.opp e) = G (D.edge e) := fun e he hpos => by
    have h0 := strandMult_rot_eq_zero he hpos
    have h1 := hG2 (D.rot e)
    rw [hW0 _ h0, ← hGrot, D.rot_rot] at h1
    rw [← hGrot]
    have h1' : (0 : ℚ) = G (D.rot e) - G (D.opp e) := by exact_mod_cast h1
    linarith
  refine ⟨fun d => G d / 2, fun d hd => ⟨?_, ?_⟩⟩
  · have h1 := hG2 d
    rw [hWin d hd, ← hGrot] at h1
    push_cast at h1
    change G (D.rot d) / 2 = G d / 2 - Z d
    linarith
  · obtain ⟨t, -, hmin, ht, e⟩ := D.nextInCable_spec m d hd
    have hpos : 0 < D.strandMult m d := hd.strandMult_pos d.2
    have hchain : ∀ s, s ≤ t → G (D.strandStep^[s] d) = G d := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs
        rw [Function.iterate_succ_apply', strandStep,
          hcross _ (hmin s (by omega))
            (by rw [strandMult_edge, strandMult_iterate_strandStep]; exact hpos),
          D.edge_edge]
        exact ih (by omega)
    have h1 := hG2 (D.strandStep^[t] d)
    have h2 : W (D.strandStep^[t] d) = 2 * Z d := by
      simp only [hW]
      have h3 : F (D.strandStep^[t] d) = -Z (D.nextInCable m d) := by
        rw [hF, arrivalValue_of_inCable_edge Z ht, e]
      have h4 : F (D.edge (D.strandStep^[t] d)) = Z (D.nextInCable m d) := by
        rw [← e]
        exact hFin _ (D.inCable_nextInCable m d hd)
      rw [h3, h4, hZ d hd]
      ring
    rw [h2, hchain t le_rfl, ← e] at h1
    push_cast at h1
    change G (D.nextInCable m d) / 2 = G d / 2 - Z d
    linarith

/-! ### Potentials on the grids of crossings -/

section Grid

variable (D : PD) (m : D.Component → ℕ) (z : (D.Crossing × ℕ × ℕ) × ZMod 4 → ℚ)
  (β : D.Crossing → ℚ)

/-- The potential at the corner between the darts `3` and `0` of the crossing `(c, a, b)` of a
grid of the cable: it is reached from the corner of the grid between the sides `3` and `0`,
where the potential is `β c`, by crossing the arcs at the darts `0` of the crossings `(c, 0, j)`
with `j < b` and then the arcs at the darts `3` of the crossings `(c, j, b)` with `j < a`. -/
def gridBase (t : D.Crossing × ℕ × ℕ) : ℚ :=
  β t.1 - ∑ j ∈ Finset.range t.2.2, z ((t.1, 0, j), 0) +
    ∑ j ∈ Finset.range t.2.1, z ((t.1, j, t.2.2), 3)

/-- The potential at the corner of a crossing of a grid of the cable that lies before a dart of
this crossing, counterclockwise: the four corners of a crossing are reached from the corner
between its darts `3` and `0` by crossing its darts. -/
def gridPot (y : (D.Crossing × ℕ × ℕ) × ZMod 4) : ℚ :=
  if y.2 = 0 then D.gridBase z β y.1
  else if y.2 = 1 then D.gridBase z β y.1 - z (y.1, 0)
  else if y.2 = 2 then D.gridBase z β y.1 - z (y.1, 0) - z (y.1, 1)
  else D.gridBase z β y.1 + z (y.1, 3)

/-- The sum of a function on the darts of the cable over the darts on a side of a grid. -/
def sideFlux (d : D.Dart) : ℚ :=
  ∑ p ∈ Finset.range (D.strandMult m d), z (D.cableEntry m d p)

/-- The potential before the dart `0` of a crossing of a grid. -/
theorem gridPot_zero (t : D.Crossing × ℕ × ℕ) : D.gridPot z β (t, 0) = D.gridBase z β t :=
  if_pos rfl

/-- The potential before the dart `1` of a crossing of a grid. -/
theorem gridPot_one (t : D.Crossing × ℕ × ℕ) :
    D.gridPot z β (t, 1) = D.gridBase z β t - z (t, 0) := by
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  rw [gridPot, if_neg h10, if_pos rfl]

/-- The potential before the dart `2` of a crossing of a grid. -/
theorem gridPot_two (t : D.Crossing × ℕ × ℕ) :
    D.gridPot z β (t, 2) = D.gridBase z β t - z (t, 0) - z (t, 1) := by
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  rw [gridPot, if_neg h20, if_neg h21, if_pos rfl]

/-- The potential before the dart `3` of a crossing of a grid. -/
theorem gridPot_three (t : D.Crossing × ℕ × ℕ) :
    D.gridPot z β (t, 3) = D.gridBase z β t + z (t, 3) := by
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  rw [gridPot, if_neg h30, if_neg h31, if_neg h32]

/-- The corner potentials of two crossings of a grid that follow each other along a copy of the
strand through the darts `0` and `2`. -/
theorem gridBase_succ_left (c : D.Crossing) (a b : ℕ) :
    D.gridBase z β (c, a + 1, b) = D.gridBase z β (c, a, b) + z ((c, a, b), 3) := by
  simp only [gridBase, Finset.sum_range_succ]
  ring

variable {D m z β}

section Flow

variable (hsum : ∀ t, D.CableValid m t → z (t, 0) + z (t, 1) + z (t, 2) + z (t, 3) = 0)
  (hedge : ∀ y : (D.Crossing × ℕ × ℕ) × ZMod 4, D.CableValid m y.1 → z (D.cableEdge m y) = -z y)

include hedge in
/-- The arc between two crossings of a grid that follow each other along a copy of the strand
through the darts `0` and `2`. -/
theorem grid_two_eq_neg (c : D.Crossing) (a b : ℕ) (h : D.CableValid m (c, a + 1, b)) :
    z ((c, a, b), 2) = -z ((c, a + 1, b), 0) := by
  have h1 := hedge ((c, a + 1, b), 0) h
  have h2 : D.cableEdge m ((c, a + 1, b), 0) = ((c, a, b), 2) := by
    simp only [cableEdge, if_true, if_pos (Nat.succ_pos a), Nat.add_sub_cancel]
  rwa [h2] at h1

include hedge in
/-- The arc between two crossings of a grid that follow each other along a copy of the strand
through the darts `1` and `3`. -/
theorem grid_three_eq_neg (c : D.Crossing) (a b : ℕ) (h : D.CableValid m (c, a, b + 1)) :
    z ((c, a, b + 1), 3) = -z ((c, a, b), 1) := by
  have hv : D.CableValid m (c, a, b) := ⟨h.1, Nat.lt_of_succ_lt h.2⟩
  have h1 := hedge ((c, a, b), 1) hv
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h2 : D.cableEdge m ((c, a, b), 1) = ((c, a, b + 1), 3) := by
    simp only [cableEdge, h10, if_false, if_true]
    rw [if_pos h.2]
  rwa [h2] at h1

include hsum hedge in
/-- The corner potentials of two crossings of a grid that follow each other along a copy of the
strand through the darts `1` and `3`. -/
theorem gridBase_succ_right (c : D.Crossing) (a b : ℕ) (h : D.CableValid m (c, a, b + 1)) :
    D.gridBase z β (c, a, b + 1) = D.gridBase z β (c, a, b) - z ((c, a, b), 0) := by
  induction a with
  | zero =>
    simp only [gridBase, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  | succ a ih =>
    have hv1 : D.CableValid m (c, a, b + 1) := ⟨Nat.lt_of_succ_lt h.1, h.2⟩
    have hv2 : D.CableValid m (c, a + 1, b) := ⟨h.1, Nat.lt_of_succ_lt h.2⟩
    have hv3 : D.CableValid m (c, a, b) := ⟨Nat.lt_of_succ_lt h.1, Nat.lt_of_succ_lt h.2⟩
    rw [gridBase_succ_left, gridBase_succ_left, ih hv1, grid_three_eq_neg hedge c a b hv1]
    have h1 := grid_two_eq_neg hedge c a b hv2
    have h2 := hsum _ hv3
    linarith

include hsum in
/-- The value at a dart of a grid is the difference of the potentials at the corners before and
after the dart. -/
theorem eq_gridPot_sub_gridPot (t : D.Crossing × ℕ × ℕ) (i : ZMod 4) (h : D.CableValid m t) :
    z (t, i) = D.gridPot z β (t, i) - D.gridPot z β (t, i + 1) := by
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h2 := hsum t h
  rcases hi i with rfl | rfl | rfl | rfl
  · have e : (0 : ZMod 4) + 1 = 1 := by decide
    rw [e, gridPot_zero, gridPot_one]
    ring
  · have e : (1 : ZMod 4) + 1 = 2 := by decide
    rw [e, gridPot_one, gridPot_two]
    ring
  · have e : (2 : ZMod 4) + 1 = 3 := by decide
    rw [e, gridPot_two, gridPot_three]
    linarith
  · have e : (3 : ZMod 4) + 1 = 0 := by decide
    rw [e, gridPot_three, gridPot_zero]
    ring

/-- The darts on the side `0` of a grid. -/
private theorem cableEntry_zero (D : PD) (m : D.Component → ℕ) (c : D.Crossing) (p : ℕ) :
    D.cableEntry m (c, 0) p = ((c, 0, p), 0) :=
  rfl

/-- The darts on the side `1` of a grid. -/
private theorem cableEntry_one (D : PD) (m : D.Component → ℕ) (c : D.Crossing) (p : ℕ) :
    D.cableEntry m (c, 1) p = ((c, p, D.strandMult m (c, 0) - 1), 1) :=
  rfl

/-- The darts on the side `2` of a grid. -/
private theorem cableEntry_two (D : PD) (m : D.Component → ℕ) (c : D.Crossing) (p : ℕ) :
    D.cableEntry m (c, 2) p =
      ((c, D.strandMult m (c, 1) - 1, D.strandMult m (c, 0) - 1 - p), 2) :=
  rfl

/-- The darts on the side `3` of a grid. -/
private theorem cableEntry_three (D : PD) (m : D.Component → ℕ) (c : D.Crossing) (p : ℕ) :
    D.cableEntry m (c, 3) p = ((c, D.strandMult m (c, 1) - 1 - p, 0), 3) :=
  rfl

include hsum hedge in
/-- Along a side of a grid, counterclockwise, the potential before a dart of the side falls by
the value at the dart before it. -/
theorem gridPot_cableEntry_succ (d : D.Dart) (k : ℕ) (hd : D.InCable m d.1)
    (hk : k + 1 < D.strandMult m d) :
    D.gridPot z β (D.cableEntry m d (k + 1)) =
      D.gridPot z β (D.cableEntry m d k) - z (D.cableEntry m d k) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · rw [cableEntry_zero, cableEntry_zero, gridPot_zero, gridPot_zero]
    exact gridBase_succ_right hsum hedge c 0 k ⟨h1, hk⟩
  · rw [cableEntry_one, cableEntry_one, gridPot_one, gridPot_one, gridBase_succ_left]
    have hb : D.strandMult m (c, 0) - 1 < D.strandMult m (c, 0) := by omega
    have h2 := grid_two_eq_neg hedge c k _ ⟨hk, hb⟩
    have h3 := hsum (c, k, D.strandMult m (c, 0) - 1) ⟨Nat.lt_of_succ_lt hk, hb⟩
    linarith
  · have hb : D.strandMult m (c, 0) - 1 - k = D.strandMult m (c, 0) - 1 - (k + 1) + 1 := by
      omega
    have ha : D.strandMult m (c, 1) - 1 < D.strandMult m (c, 1) := by omega
    have hv : D.CableValid m (c, D.strandMult m (c, 1) - 1,
        D.strandMult m (c, 0) - 1 - (k + 1) + 1) := ⟨ha, by dsimp only; omega⟩
    rw [cableEntry_two, cableEntry_two, hb, gridPot_two, gridPot_two,
      gridBase_succ_right hsum hedge c _ _ hv]
    have h2 := grid_three_eq_neg hedge c _ _ hv
    have h3 := hsum _ hv
    linarith
  · have ha : D.strandMult m (c, 1) - 1 - k = D.strandMult m (c, 1) - 1 - (k + 1) + 1 := by
      omega
    rw [cableEntry_three, cableEntry_three, ha, gridPot_three, gridPot_three,
      gridBase_succ_left]
    ring

include hsum hedge in
/-- Along a side of a grid, counterclockwise, the potential before a dart of the side is the
potential at the corner where the side begins minus the values at the darts before it. -/
theorem gridPot_cableEntry (d : D.Dart) (k : ℕ) (hd : D.InCable m d.1)
    (hk : k < D.strandMult m d) :
    D.gridPot z β (D.cableEntry m d k) =
      D.gridPot z β (D.cableEntry m d 0) - ∑ p ∈ Finset.range k, z (D.cableEntry m d p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gridPot_cableEntry_succ hsum hedge d k hd hk, ih (Nat.lt_of_succ_lt hk),
      Finset.sum_range_succ]
    ring

/-- The dart after the last dart of a side of a grid, counterclockwise at its crossing, is the
first dart of the next side. -/
theorem cableEntry_rot_zero (d : D.Dart) (hd : D.InCable m d.1) :
    D.cableEntry m (D.rot d) 0 =
      ((D.cableEntry m d (D.strandMult m d - 1)).1,
        (D.cableEntry m d (D.strandMult m d - 1)).2 + 1) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · have e : D.rot (c, 0) = (c, 1) := rfl
    rw [e, cableEntry_one, cableEntry_zero]
    rfl
  · have e : D.rot (c, 1) = (c, 2) := rfl
    rw [e, cableEntry_two, cableEntry_one, Nat.sub_zero]
    rfl
  · have e : D.rot (c, 2) = (c, 3) := rfl
    have h2 : D.strandMult m (c, 0) - 1 - (D.strandMult m (c, 2) - 1) = 0 := by omega
    rw [e, cableEntry_three, cableEntry_two, Nat.sub_zero, h2]
    rfl
  · have e : D.rot (c, 3) = (c, 0) := rfl
    have h2 : D.strandMult m (c, 1) - 1 - (D.strandMult m (c, 3) - 1) = 0 := by omega
    rw [e, cableEntry_zero, cableEntry_three, h2]
    rfl

include hsum hedge in
/-- From the corner where a side of a grid begins to the corner where it ends the potential
falls by the sum of the values at the darts of the side. -/
theorem gridPot_cableEntry_rot (d : D.Dart) (hd : D.InCable m d.1) :
    D.gridPot z β (D.cableEntry m (D.rot d) 0) =
      D.gridPot z β (D.cableEntry m d 0) - D.sideFlux m z d := by
  have hpos : 0 < D.strandMult m d := hd.strandMult_pos d.2
  have hlt : D.strandMult m d - 1 < D.strandMult m d := by omega
  have hv := D.cableEntry_valid m d _ hd hlt
  have h1 := eq_gridPot_sub_gridPot (β := β) hsum (D.cableEntry m d (D.strandMult m d - 1)).1
    (D.cableEntry m d (D.strandMult m d - 1)).2 hv
  rw [Prod.mk.eta, ← cableEntry_rot_zero d hd, gridPot_cableEntry hsum hedge d _ hd hlt] at h1
  have h2 : D.sideFlux m z d = ∑ p ∈ Finset.range (D.strandMult m d - 1),
      z (D.cableEntry m d p) + z (D.cableEntry m d (D.strandMult m d - 1)) := by
    rw [sideFlux, ← Finset.sum_range_succ]
    congr 2
    omega
  linarith

include hsum hedge in
/-- The values at the darts on the four sides of a grid add up to zero. -/
theorem sum_sideFlux_eq_zero (c : D.Crossing) (hc : D.InCable m c) :
    D.sideFlux m z (c, 0) + D.sideFlux m z (c, 1) + D.sideFlux m z (c, 2) +
      D.sideFlux m z (c, 3) = 0 := by
  have h0 := gridPot_cableEntry_rot (β := fun _ => 0) hsum hedge (c, 0) hc
  have h1 := gridPot_cableEntry_rot (β := fun _ => 0) hsum hedge (c, 1) hc
  have h2 := gridPot_cableEntry_rot (β := fun _ => 0) hsum hedge (c, 2) hc
  have h3 := gridPot_cableEntry_rot (β := fun _ => 0) hsum hedge (c, 3) hc
  have e0 : D.rot (c, 0) = (c, 1) := rfl
  have e1 : D.rot (c, 1) = (c, 2) := rfl
  have e2 : D.rot (c, 2) = (c, 3) := rfl
  have e3 : D.rot (c, 3) = (c, 0) := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  linarith

include hedge in
/-- The darts on the two sides of two grids that are joined by a band of parallel arcs carry
opposite values, in the opposite order. -/
theorem cableEntry_nextInCable_eq_neg (d : D.Dart) (hd : D.InCable m d.1) (q : ℕ)
    (hq : q < D.strandMult m d) :
    z (D.cableEntry m (D.nextInCable m d) q) =
      -z (D.cableEntry m d (D.strandMult m d - 1 - q)) := by
  have hlt : D.strandMult m d - 1 - q < D.strandMult m d := by omega
  have h1 := hedge _ (D.cableEntry_valid m d _ hd hlt)
  rw [D.cableEdge_cableEntry m d _ hd hlt, cableExit] at h1
  have h2 : D.strandMult m d - 1 - (D.strandMult m d - 1 - q) = q := by omega
  rwa [h2] at h1

include hedge in
/-- The sums of the values at the darts on the two sides of two grids that are joined by a band
of parallel arcs are opposite. -/
theorem sideFlux_nextInCable (d : D.Dart) (hd : D.InCable m d.1) :
    D.sideFlux m z (D.nextInCable m d) = -D.sideFlux m z d := by
  rw [sideFlux, sideFlux, D.strandMult_nextInCable, ← Finset.sum_neg_distrib,
    ← Finset.sum_range_reflect (fun p => -z (D.cableEntry m d p))]
  refine Finset.sum_congr rfl fun q hq => ?_
  exact cableEntry_nextInCable_eq_neg hedge d hd q (Finset.mem_range.1 hq)

variable (hB : ∀ d, D.InCable m d.1 →
  D.gridPot z β (D.cableEntry m (D.nextInCable m d) 0) =
    D.gridPot z β (D.cableEntry m d 0) - D.sideFlux m z d)

include hsum hedge hB in
/-- Across a band of parallel arcs between two grids the potentials agree: the potential
before the end of an arc that leaves a grid is the potential after the dart at which it
leaves. -/
theorem gridPot_cableExit (d : D.Dart) (p : ℕ) (hd : D.InCable m d.1)
    (hp : p < D.strandMult m d) :
    D.gridPot z β (D.cableExit m d p) =
      D.gridPot z β (D.cableEntry m d p) - z (D.cableEntry m d p) := by
  have he := D.inCable_nextInCable m d hd
  have hμ := D.strandMult_nextInCable m d
  have hlt : D.strandMult m d - 1 - p < D.strandMult m (D.nextInCable m d) := by omega
  rw [cableExit, gridPot_cableEntry hsum hedge _ _ he hlt, hB d hd,
    gridPot_cableEntry hsum hedge d p hd hp, sideFlux]
  have h1 : ∑ q ∈ Finset.range (D.strandMult m d - 1 - p),
      z (D.cableEntry m (D.nextInCable m d) q) =
        -∑ j ∈ Finset.range (D.strandMult m d - 1 - p), z (D.cableEntry m d (p + 1 + j)) := by
    rw [← Finset.sum_neg_distrib,
      ← Finset.sum_range_reflect (fun j => -z (D.cableEntry m d (p + 1 + j)))]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.1 hq
    rw [cableEntry_nextInCable_eq_neg hedge d hd q (by omega)]
    have e : D.strandMult m d - 1 - q = p + 1 + (D.strandMult m d - 1 - p - 1 - q) := by omega
    rw [e]
  have h2 : ∑ q ∈ Finset.range (D.strandMult m d), z (D.cableEntry m d q) =
      ∑ q ∈ Finset.range (p + 1), z (D.cableEntry m d q) +
        ∑ j ∈ Finset.range (D.strandMult m d - 1 - p), z (D.cableEntry m d (p + 1 + j)) := by
    rw [← Finset.sum_range_add]
    congr 2
    omega
  rw [h1, h2, Finset.sum_range_succ]
  ring

include hsum hedge hB in
/-- The potentials agree along every arc of the cable: the potential before the end of the arc
at a dart is the potential after the dart. -/
theorem gridPot_cableEdge (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1) :
    D.gridPot z β (D.cableEdge m y) = D.gridPot z β (y.1, y.2 + 1) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  have hs : D.InCable m c := hy.inCable
  have hloc := eq_gridPot_sub_gridPot (β := β) hsum (c, a, b) i hy
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb hloc ⊢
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
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have e1 : (0 : ZMod 4) + 1 = 1 := by decide
      rw [e, Nat.add_sub_cancel, gridPot_two, e1, gridPot_one, gridBase_succ_left]
      have h1 := grid_two_eq_neg hedge c a' b ⟨ha, hb⟩
      have h2 := hsum (c, a', b) ⟨Nat.lt_of_succ_lt ha, hb⟩
      linarith
    · have e : D.cableEdge m ((c, a, b), 0) = D.cableExit m (c, 0) b := by
        simp only [cableEdge, if_true, if_neg h]
      have ha0 : a = 0 := by omega
      subst ha0
      rw [e, gridPot_cableExit hsum hedge hB (c, 0) b hs hb, cableEntry_zero]
      linarith
  · by_cases h : b + 1 < D.strandMult m (c, 0)
    · have e : D.cableEdge m ((c, a, b), 1) = ((c, a, b + 1), 3) := by
        simp only [cableEdge, h10, if_false, if_true, if_pos h]
      have e1 : (1 : ZMod 4) + 1 = 2 := by decide
      rw [e, gridPot_three, e1, gridPot_two, gridBase_succ_right hsum hedge c a b ⟨ha, h⟩,
        grid_three_eq_neg hedge c a b ⟨ha, h⟩]
      ring
    · have e : D.cableEdge m ((c, a, b), 1) = D.cableExit m (c, 1) a := by
        simp only [cableEdge, h10, if_false, if_true, if_neg h]
      have hb' : D.strandMult m (c, 0) - 1 = b := by omega
      rw [e, gridPot_cableExit hsum hedge hB (c, 1) a hs ha, cableEntry_one, hb']
      linarith
  · by_cases h : a + 1 < D.strandMult m (c, 1)
    · have e : D.cableEdge m ((c, a, b), 2) = ((c, a + 1, b), 0) := by
        simp only [cableEdge, h20, h21, if_false, if_true, if_pos h]
      have e1 : (2 : ZMod 4) + 1 = 3 := by decide
      rw [e, gridPot_zero, e1, gridPot_three, gridBase_succ_left]
    · have e : D.cableEdge m ((c, a, b), 2) =
          D.cableExit m (c, 2) (D.strandMult m (c, 0) - 1 - b) := by
        simp only [cableEdge, h20, h21, if_false, if_true, if_neg h]
      have h1 : D.strandMult m (c, 1) - 1 = a := by omega
      have h2 : D.strandMult m (c, 0) - 1 - (D.strandMult m (c, 0) - 1 - b) = b := by omega
      rw [e, gridPot_cableExit hsum hedge hB (c, 2) _ hs (by omega), cableEntry_two, h1, h2]
      linarith
  · by_cases h : 0 < b
    · have e : D.cableEdge m ((c, a, b), 3) = ((c, a, b - 1), 1) := by
        simp only [cableEdge, h30, h31, h32, if_false, if_pos h]
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have e1 : (3 : ZMod 4) + 1 = 0 := by decide
      rw [e, Nat.add_sub_cancel, gridPot_one, e1, gridPot_zero,
        gridBase_succ_right hsum hedge c a b' ⟨ha, hb⟩]
    · have e : D.cableEdge m ((c, a, b), 3) =
          D.cableExit m (c, 3) (D.strandMult m (c, 1) - 1 - a) := by
        simp only [cableEdge, h30, h31, h32, if_false, if_neg h]
      have h1 : b = 0 := by omega
      have h2 : D.strandMult m (c, 1) - 1 - (D.strandMult m (c, 1) - 1 - a) = a := by omega
      subst h1
      rw [e, gridPot_cableExit hsum hedge hB (c, 3) _ hs (by omega), cableEntry_three, h2]
      linarith

end Flow

end Grid

/-- A triple that names a crossing of the cable is the triple of a crossing of the cable. -/
theorem exists_cableTriple_eq (D : PD) (m : D.Component → ℕ) {t : D.Crossing × ℕ × ℕ}
    (h : D.CableValid m t) : ∃ x, D.cableTriple m x = t :=
  ⟨(D.cableCode m).symm ⟨t.1, ⟨t.2.1, h.1⟩, ⟨t.2.2, h.2⟩⟩, by
    rw [cableTriple, Equiv.apply_symm_apply]⟩

/-- **Face potentials on the cables of a planar diagram.**  Every integer flow on the arcs
`Diagram.PD.cableArc` of a cable of a planar code, whatever the numbers of copies of the
components, has a rational face potential. -/
theorem IsPlanar.exists_potential_cableArc {D : PD} (hD : D.IsPlanar) (m : D.Component → ℕ)
    (w : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4 → ℤ)
    (hw : ∀ x, w (D.cableArc m x) = -w x) (hc : ∀ x, ∑ i : ZMod 4, w (x, i) = 0) :
    ∃ g : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4 → ℚ,
      (∀ x, g ((D.cableArc m x).1, (D.cableArc m x).2 + 1) = g x) ∧
        ∀ x, (w x : ℚ) = g x - g (D.cableArc m x) := by
  -- the flow, on the triples that name the crossings of the cable
  set ι : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4 →
      (D.Crossing × ℕ × ℕ) × ZMod 4 := fun x => (D.cableTriple m x.1, x.2) with hι
  have hιinj : Function.Injective ι := fun x x' h =>
    Prod.ext (D.cableTriple_injective m (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hιedge : ∀ x, D.cableEdge m (ι x) = ι (D.cableArc m x) := fun x => by
    have h1 := D.cableTriple_cableLabel m x.1 _
      (D.cableEdge_valid m (D.cableTriple m x.1, x.2) (D.cableTriple_valid m x.1))
    exact Prod.ext h1.symm rfl
  set zi : (D.Crossing × ℕ × ℕ) × ZMod 4 → ℤ := Function.extend ι w 0 with hzi
  have hziι : ∀ x, zi (ι x) = w x := fun x => hιinj.extend_apply w 0 x
  set z : (D.Crossing × ℕ × ℕ) × ZMod 4 → ℚ := fun y => (zi y : ℚ) with hz
  have hsum : ∀ t, D.CableValid m t → z (t, 0) + z (t, 1) + z (t, 2) + z (t, 3) = 0 := by
    intro t ht
    obtain ⟨x, rfl⟩ := D.exists_cableTriple_eq m ht
    have h4 : ∑ i : ZMod 4, w (x, i) = w (x, 0) + w (x, 1) + w (x, 2) + w (x, 3) :=
      Fin.sum_univ_four _
    have h1 : w (x, 0) + w (x, 1) + w (x, 2) + w (x, 3) = 0 := by
      rw [← h4]
      exact hc x
    have e : ∀ i, zi (D.cableTriple m x, i) = w (x, i) := fun i => hziι (x, i)
    simp only [hz, e]
    exact_mod_cast h1
  have hedge : ∀ y : (D.Crossing × ℕ × ℕ) × ZMod 4, D.CableValid m y.1 →
      z (D.cableEdge m y) = -z y := by
    rintro ⟨t, i⟩ ht
    obtain ⟨x, rfl⟩ := D.exists_cableTriple_eq m ht
    have h1 : zi (D.cableEdge m (ι (x, i))) = -zi (ι (x, i)) := by
      rw [hιedge, hziι, hziι, hw]
    simp only [hz]
    exact_mod_cast h1
  -- the flow that it induces on the code `D`, and a potential of that flow
  set Z : D.Dart → ℤ :=
    fun d => ∑ p ∈ Finset.range (D.strandMult m d), zi (D.cableEntry m d p) with hZdef
  have hZcast : ∀ d, (Z d : ℚ) = D.sideFlux m z d := fun d => by
    simp only [hZdef, sideFlux, hz, Int.cast_sum]
  have hZ : ∀ d, D.InCable m d.1 → Z (D.nextInCable m d) = -Z d := fun d hd => by
    have h1 := sideFlux_nextInCable hedge d hd
    rw [← hZcast, ← hZcast] at h1
    exact_mod_cast h1
  have hZc : ∀ c, D.InCable m c → ∑ i : ZMod 4, Z (c, i) = 0 := fun c hcc => by
    have h1 := sum_sideFlux_eq_zero hsum hedge c hcc
    rw [← hZcast, ← hZcast, ← hZcast, ← hZcast] at h1
    have h4 : ∑ i : ZMod 4, Z (c, i) = Z (c, 0) + Z (c, 1) + Z (c, 2) + Z (c, 3) :=
      Fin.sum_univ_four _
    rw [h4]
    exact_mod_cast h1
  obtain ⟨B, hB⟩ := hD.exists_potential_nextInCable m Z hZ hZc
  -- the potential on the cable
  set β : D.Crossing → ℚ := fun c => B (c, 0) with hβ
  have hcorner : ∀ d, D.InCable m d.1 → D.gridPot z β (D.cableEntry m d 0) = B d := by
    rintro ⟨c, i⟩ hd
    have hd' : D.InCable m c := hd
    have h0 : D.gridPot z β (D.cableEntry m (c, 0) 0) = B (c, 0) := by
      rw [cableEntry_zero, gridPot_zero]
      simp [gridBase, hβ]
    have step : ∀ j : ZMod 4, D.gridPot z β (D.cableEntry m (c, j) 0) = B (c, j) →
        D.gridPot z β (D.cableEntry m (c, j + 1) 0) = B (c, j + 1) := by
      intro j hj
      have h1 := gridPot_cableEntry_rot (β := β) hsum hedge (c, j) hd'
      have h2 := (hB (c, j) hd').1
      have e : D.rot (c, j) = (c, j + 1) := rfl
      rw [e] at h1 h2
      rw [h1, hj, h2, hZcast]
    have h1 := step 0 h0
    have h2 := step (0 + 1) h1
    have h3 := step (0 + 1 + 1) h2
    have hi : ∀ j : ZMod 4, j = 0 ∨ j = 0 + 1 ∨ j = 0 + 1 + 1 ∨ j = 0 + 1 + 1 + 1 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hBnext : ∀ d, D.InCable m d.1 →
      D.gridPot z β (D.cableEntry m (D.nextInCable m d) 0) =
        D.gridPot z β (D.cableEntry m d 0) - D.sideFlux m z d := fun d hd => by
    rw [hcorner _ (D.inCable_nextInCable m d hd), hcorner d hd, ← hZcast]
    exact (hB d hd).2
  refine ⟨fun x => D.gridPot z β (ι x), fun x => ?_, fun x => ?_⟩
  · have h1 := gridPot_cableEdge hsum hedge hBnext (ι (D.cableArc m x))
      (D.cableTriple_valid m _)
    rw [hιedge, D.cableArc_cableArc m] at h1
    exact h1.symm
  · have h1 := eq_gridPot_sub_gridPot (β := β) hsum (D.cableTriple m x.1) x.2
      (D.cableTriple_valid m x.1)
    have h2 := gridPot_cableEdge hsum hedge hBnext (ι x) (D.cableTriple_valid m x.1)
    rw [hιedge] at h2
    have h3 : z (ι x) = (w x : ℚ) := by
      simp only [hz]
      rw [hziι]
    change (w x : ℚ) = D.gridPot z β (ι x) - D.gridPot z β (ι (D.cableArc m x))
    rw [h2, ← h3]
    exact h1

/-- **Euler's formula for the arcs of the cables of a planar diagram.**  The arcs
`Diagram.PD.cableArc` described for a cable of a planar code, whatever the numbers of copies of
the components, cut out two more faces than crossings for each connected piece: they are the arcs
of a diagram on the sphere. -/
theorem IsPlanar.faceCount_cableArc {D : PD} (hD : D.IsPlanar) (m : D.Component → ℕ) :
    faceCount (D.cableArc m) (D.cableArc_cableArc m) =
      ∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0) +
        2 * pieceCount (D.cableArc m) :=
  faceCount_eq_of_flows _ _ (D.cableArc_ne m) fun w hw hc =>
    hD.exists_potential_cableArc m w hw hc

/-- The arcs described for a cable of a diagram are the arcs of a diagram in the plane, whatever
the numbers of copies of the components. -/
instance isPlanarPairing_cableArc (D : PD) (m : D.Component → ℕ) :
    Fact (IsPlanarPairing (D.cableArc m)) :=
  ⟨⟨D.cableArc_cableArc m, D.isPlanar.faceCount_cableArc m⟩⟩

end PD

end Diagram
