/-
The circles of a code through the crossings outside a set.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts

/-!
# Skipping crossings along the circles of a code

Given a set `K` of crossings of a code that meets every circle, each dart goes straight on to a
first crossing of `K`.  Leaving out the crossings outside `K` joins the arcs between two crossings
of `K` to one arc, and the resulting involution on the darts at `K` is again that of a code.

## Main results

* `FloerAnalysis.Gadget.far_far`: the arcs that skip crossings form an involution.
* `FloerAnalysis.Gadget.start_east`: going on across a skipped crossing keeps the line.
* `FloerAnalysis.Gadget.isDartCode_deleteEdge`: the code without the skipped crossings.
-/

open Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  (hc : IsDartCode edge circ) (K : Set (Fin m))

/-- The opposite end at the same crossing. -/
def turn (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  (d.1, d.2 + 2)

/-- Every circle through a crossing meets the set. -/
def MeetsCircles (circ : Fin m × Bool → Fin g) (K : Set (Fin m)) : Prop :=
  ∀ (b : Bool) (p : Fin m), ∃ q ∈ K, circ (q, b) = circ (p, b)

/-- The number of crossings outside the set in front of a dart. -/
noncomputable def steps (u : Fin m × ZMod 4) : ℕ :=
  sInf {n | ((codeMap hc).east^[n + 1] u).1 ∈ K}

/-- The dart before the first crossing of the set in front of a dart. -/
noncomputable def last (u : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  (codeMap hc).east^[steps hc K u] u

/-- The end at the first crossing of the set in front of a dart. -/
noncomputable def far (u : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  edge (last hc K u)

open scoped Classical in
/-- The dart at a crossing of the set whose line passes through a dart. -/
noncomputable def start (u : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  if u.1 ∈ K then u else far hc K (turn u)

open scoped Classical in
/-- The place of a dart on its line. -/
noncomputable def depth (u : Fin m × ZMod 4) : ℕ :=
  if u.1 ∈ K then 0 else steps hc K (turn u) + 1

@[simp] theorem turn_turn (d : Fin m × ZMod 4) : turn (turn d) = d := by
  refine Prod.ext rfl ?_
  have : ∀ j : ZMod 4, j + 2 + 2 = j := by decide
  exact this _

theorem turn_ne (d : Fin m × ZMod 4) : turn d ≠ d := by
  intro e
  have : ∀ j : ZMod 4, j + 2 ≠ j := by decide
  exact this _ (congrArg Prod.snd e)

theorem endColour_turn (d : Fin m × ZMod 4) : endColour (turn d) = endColour d := by
  have : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3) := by decide
  exact this _

theorem east_eq (u : Fin m × ZMod 4) : (codeMap hc).east u = turn (edge u) :=
  CodeDarts.codeMap_east hc u

theorem east_edge_turn (u : Fin m × ZMod 4) : (codeMap hc).east (edge (turn u)) = u := by
  rw [east_eq, hc.edge_edge, turn_turn]

theorem endColour_east (u : Fin m × ZMod 4) :
    endColour ((codeMap hc).east u) = endColour u :=
  (codeMap hc).colour_east u

/-- A dart does not run back into itself. -/
theorem edge_iterate_east_ne : ∀ (n : ℕ) (u : Fin m × ZMod 4),
    edge ((codeMap hc).east^[n] u) ≠ u
  | 0, u => hc.edge_ne u
  | 1, u => by
    intro e
    rw [iterate_one, east_eq] at e
    refine turn_ne (edge u) ?_
    conv_rhs => rw [← e, hc.edge_edge]
  | n + 2, u => by
    intro e
    refine edge_iterate_east_ne n ((codeMap hc).east u) ?_
    rw [iterate_succ_apply, iterate_succ_apply'] at e
    have h := congrArg edge e
    rw [hc.edge_edge, east_eq] at h
    conv_rhs => rw [east_eq hc u, ← h, turn_turn]

variable {hc K} (hK : MeetsCircles circ K)

theorem steps_le {u : Fin m × ZMod 4} {n : ℕ} (h : ((codeMap hc).east^[n + 1] u).1 ∈ K) :
    steps hc K u ≤ n :=
  Nat.sInf_le h

theorem steps_eq_zero {u : Fin m × ZMod 4} (h : (edge u).1 ∈ K) : steps hc K u = 0 :=
  Nat.le_zero.1 (steps_le (by rw [iterate_one, east_eq]; exact h))

theorem last_eq {u : Fin m × ZMod 4} (h : (edge u).1 ∈ K) : last hc K u = u := by
  rw [last, steps_eq_zero h, iterate_zero_apply]

theorem far_eq {u : Fin m × ZMod 4} (h : (edge u).1 ∈ K) : far hc K u = edge u := by
  rw [far, last_eq h]

theorem start_of_mem {u : Fin m × ZMod 4} (h : u.1 ∈ K) : start hc K u = u :=
  if_pos h

theorem depth_of_mem {u : Fin m × ZMod 4} (h : u.1 ∈ K) : depth hc K u = 0 :=
  if_pos h

include hK

theorem exists_steps (u : Fin m × ZMod 4) :
    ∃ n, ((codeMap hc).east^[n + 1] u).1 ∈ K := by
  obtain ⟨q, hq, e⟩ := hK (endColour u) ((codeMap hc).east u).1
  obtain ⟨n, hn⟩ := hc.exists_iterate ((codeMap hc).east u) q (by rw [endColour_east]; exact e)
  refine ⟨n, ?_⟩
  rw [iterate_succ_apply,
    show ((codeMap hc).east : _ → _) = fun e => ((edge e).1, (edge e).2 + 2) from
      funext (CodeDarts.codeMap_east hc)]
  rw [CodeDarts.codeMap_east] at hn
  exact hn.symm ▸ hq

theorem steps_spec (u : Fin m × ZMod 4) :
    ((codeMap hc).east^[steps hc K u + 1] u).1 ∈ K :=
  Nat.sInf_mem (exists_steps hK u)

theorem steps_succ {u : Fin m × ZMod 4} (h : (edge u).1 ∉ K) :
    steps hc K u = steps hc K ((codeMap hc).east u) + 1 := by
  have h0 := steps_spec (hc := hc) hK u
  have h1 := steps_spec (hc := hc) hK ((codeMap hc).east u)
  rw [← iterate_succ_apply] at h1
  obtain ⟨n, hn⟩ : ∃ n, steps hc K u = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e => h (by
      rw [e, Nat.zero_add, iterate_one, east_eq] at h0
      exact h0)
  rw [hn, iterate_succ_apply] at h0
  have h2 := steps_le h0
  have h3 := steps_le h1
  omega

theorem last_east {u : Fin m × ZMod 4} (h : (edge u).1 ∉ K) :
    last hc K ((codeMap hc).east u) = last hc K u := by
  rw [last, last, steps_succ hK h, ← iterate_succ_apply]

theorem far_east {u : Fin m × ZMod 4} (h : (edge u).1 ∉ K) :
    far hc K ((codeMap hc).east u) = far hc K u := by
  rw [far, far, last_east hK h]

theorem edge_last_mem (u : Fin m × ZMod 4) : (edge (last hc K u)).1 ∈ K := by
  have h := steps_spec (hc := hc) hK u
  rw [iterate_succ_apply', east_eq] at h
  exact h

theorem far_mem (u : Fin m × ZMod 4) : (far hc K u).1 ∈ K :=
  edge_last_mem hK u

/-- Induction along lines, backwards from their ends. -/
theorem line_induction {motive : Fin m × ZMod 4 → Prop}
    (hend : ∀ u, (edge u).1 ∈ K → motive u)
    (hstep : ∀ u, (edge u).1 ∉ K → motive ((codeMap hc).east u) → motive u)
    (u : Fin m × ZMod 4) : motive u := by
  induction hn : steps hc K u generalizing u with
  | zero =>
    refine hend u ?_
    by_contra h
    rw [steps_succ hK h] at hn
    omega
  | succ n ih =>
    by_cases h : (edge u).1 ∈ K
    · exact hend u h
    · exact hstep u h (ih _ (by rw [steps_succ hK h] at hn; omega))

/-- The end at the far side of a line, seen from there, is its start. -/
theorem far_edge (v : Fin m × ZMod 4) : far hc K (edge v) = start hc K v := by
  by_cases h : v.1 ∈ K
  · rw [start_of_mem h, far_eq (by rwa [hc.edge_edge]), hc.edge_edge]
  · have e : (edge (edge v)).1 ∉ K := by rwa [hc.edge_edge]
    rw [start, if_neg h, ← far_east hK e, east_eq, hc.edge_edge]

/-- Going on across a crossing outside the set keeps the line. -/
theorem start_east {u : Fin m × ZMod 4} (h : (edge u).1 ∉ K) :
    start hc K ((codeMap hc).east u) = start hc K u := by
  rw [start, if_neg (by rwa [east_eq]), east_eq, turn_turn, far_edge hK]

theorem depth_east {u : Fin m × ZMod 4} (h : (edge u).1 ∉ K) :
    depth hc K ((codeMap hc).east u) = depth hc K u + 1 := by
  rw [depth, if_neg (by rwa [east_eq]), east_eq, turn_turn]
  by_cases hu : u.1 ∈ K
  · rw [steps_eq_zero (by rwa [hc.edge_edge]), depth_of_mem hu]
  · have e : (edge (edge u)).1 ∉ K := by rwa [hc.edge_edge]
    rw [depth, if_neg hu, steps_succ hK e, east_eq, hc.edge_edge]

theorem start_mem (u : Fin m × ZMod 4) : (start hc K u).1 ∈ K := by
  rw [← far_edge hK]
  exact far_mem hK _

theorem start_last (u : Fin m × ZMod 4) :
    start hc K (last hc K u) = start hc K u := by
  refine line_induction (hc := hc)
    (motive := fun u => start hc K (last hc K u) = start hc K u) hK (fun u h => by rw [last_eq h]) (fun u h ih => ?_) u
  rw [← last_east hK h, ih, start_east hK h]

/-- A dart is determined by its line and its place on it. -/
theorem east_iterate_depth (u : Fin m × ZMod 4) :
    (codeMap hc).east^[depth hc K u] (start hc K u) = u := by
  induction hn : depth hc K u generalizing u with
  | zero =>
    have hu : u.1 ∈ K := by
      by_contra hu
      simp [depth, hu] at hn
    exact start_of_mem hu
  | succ n ih =>
    have hu : u.1 ∉ K := fun hu => by simp [depth_of_mem hu] at hn
    have e : (edge (edge (turn u))).1 ∉ K := by rw [hc.edge_edge]; exact hu
    rw [← east_edge_turn hc u, depth_east hK e, Nat.add_right_cancel_iff] at hn
    rw [iterate_succ_apply', ← east_edge_turn hc u, start_east hK e, ih _ hn]

theorem far_start (u : Fin m × ZMod 4) : far hc K (start hc K u) = far hc K u := by
  induction hn : depth hc K u generalizing u with
  | zero =>
    have hu : u.1 ∈ K := by
      by_contra hu
      simp [depth, hu] at hn
    rw [start_of_mem hu]
  | succ n ih =>
    have hu : u.1 ∉ K := fun hu => by simp [depth_of_mem hu] at hn
    have e : (edge (edge (turn u))).1 ∉ K := by rw [hc.edge_edge]; exact hu
    rw [← east_edge_turn hc u, depth_east hK e, Nat.add_right_cancel_iff] at hn
    rw [← east_edge_turn hc u, start_east hK e, ih _ hn, far_east hK e]

/-- **The arcs that skip crossings have two ends.** -/
theorem far_far (u : Fin m × ZMod 4) : far hc K (far hc K u) = start hc K u := by
  rw [show far hc K u = edge (last hc K u) from rfl, far_edge hK, start_last hK]

omit hK

theorem far_ne (u : Fin m × ZMod 4) : far hc K u ≠ u :=
  edge_iterate_east_ne hc _ u

theorem endColour_last (u : Fin m × ZMod 4) : endColour (last hc K u) = endColour u :=
  (CodeDarts.circ_east_iterate hc u _).2

theorem endColour_far (u : Fin m × ZMod 4) : endColour (far hc K u) = endColour u := by
  rw [far, hc.colour_edge, endColour_last]

theorem circ_far (u : Fin m × ZMod 4) :
    circ ((far hc K u).1, endColour u) = circ (u.1, endColour u) := by
  have h := hc.circ_edge (last hc K u)
  rw [endColour_last] at h
  exact h.trans (CodeDarts.circ_east_iterate hc u _).1

theorem endColour_start (u : Fin m × ZMod 4) : endColour (start hc K u) = endColour u := by
  rw [start]
  split_ifs
  · rfl
  · rw [endColour_far, endColour_turn]

/-! ### The code without the skipped crossings -/

section Delete

variable {m' : ℕ} (e : Fin m' → Fin m) (hR : MeetsCircles circ (Set.range e))
include hc hR

theorem exists_deleteEdge (d : Fin m' × ZMod 4) :
    ∃ d' : Fin m' × ZMod 4, (e d'.1, d'.2) = far hc (Set.range e) (e d.1, d.2) := by
  obtain ⟨q, hq⟩ := far_mem hR (e d.1, d.2)
  exact ⟨(q, (far hc (Set.range e) (e d.1, d.2)).2), Prod.ext hq rfl⟩

/-- The arcs of the code without the crossings outside the range of `e`. -/
noncomputable def deleteEdge (d : Fin m' × ZMod 4) : Fin m' × ZMod 4 :=
  (exists_deleteEdge e hR d (hc := hc)).choose

theorem lift_deleteEdge (d : Fin m' × ZMod 4) :
    (e (deleteEdge e hR d (hc := hc)).1, (deleteEdge e hR d (hc := hc)).2) =
      far hc (Set.range e) (e d.1, d.2) :=
  (exists_deleteEdge e hR d (hc := hc)).choose_spec

/-- **Deleting crossings of a code gives a code.** -/
theorem isDartCode_deleteEdge (he : Injective e) :
    IsDartCode (deleteEdge e hR (hc := hc)) (fun p => circ (e p.1, p.2)) := by
  set K := Set.range e with hKdef
  let lift : Fin m' × ZMod 4 → Fin m × ZMod 4 := fun d => (e d.1, d.2)
  have hinj : Injective lift := fun a b hab =>
    Prod.ext (he (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  have hlift : ∀ d, lift (deleteEdge e hR d) = far hc K (lift d) := lift_deleteEdge e hR
  refine ⟨fun d => hinj ?_, fun d hd => ?_, fun d => ?_, fun d => ?_, fun d q hq => ?_⟩
  · rw [hlift, hlift, far_far hR, start_of_mem (show (lift d).1 ∈ K from ⟨d.1, rfl⟩)]
  · exact far_ne (lift d) ((hlift d).symm.trans (congrArg lift hd))
  · have h := endColour_far (hc := hc) (K := K) (lift d)
    rw [← hlift] at h
    exact h
  · have h := circ_far (hc := hc) (K := K) (lift d)
    rw [← hlift] at h
    exact h
  · obtain ⟨n, hn⟩ := hc.exists_iterate (lift d) (e q) hq
    rw [show (fun a : Fin m × ZMod 4 => ((edge a).1, (edge a).2 + 2)) = (codeMap hc).east from
      (funext (CodeDarts.codeMap_east hc)).symm] at hn
    clear hq
    induction n using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      rcases n.eq_zero_or_pos with rfl | hpos
      · exact ⟨0, he hn⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hpos
      have hle : steps hc K (lift d) ≤ n := steps_le ⟨q, hn.symm⟩
      let d₁ : Fin m' × ZMod 4 := ((deleteEdge e hR d (hc := hc)).1,
        (deleteEdge e hR d (hc := hc)).2 + 2)
      have hd₁ : (codeMap hc).east^[steps hc K (lift d) + 1] (lift d) = lift d₁ := by
        rw [iterate_succ_apply', east_eq]
        exact (congrArg turn (hlift d)).symm
      obtain ⟨j, hj⟩ := ih (n - steps hc K (lift d)) (by omega) d₁ (by
        rw [← hd₁, ← iterate_add_apply,
          show n - steps hc K (lift d) + (steps hc K (lift d) + 1) = n + 1 by omega]
        exact hn)
      exact ⟨j + 1, by rw [iterate_succ_apply]; exact hj⟩

end Delete

end FloerAnalysis.Gadget
