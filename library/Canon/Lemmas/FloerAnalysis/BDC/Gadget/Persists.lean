/-
A strip in the code without crossings off its circle.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteCode
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Several

/-!
# A strip survives the deletion of crossings elsewhere

When crossings are deleted that do not lie on the circle of a strip, the rungs and squares of the
strip are left unchanged: its corners are kept, and no region that meets the basepoint in the code
without the deleted crossings reaches one of its squares.

## Main results

* `FloerAnalysis.Gadget.IsStrip.persists`: the strip of the code without the deleted crossings.
* `FloerAnalysis.Gadget.IsStrip.pt_mem_outsideArc`: deleting the first arc of one strip keeps the
  crossings of a strip on another circle.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}

/-- The crossings of a strip on another circle are outside the first arc of a strip. -/
theorem IsStrip.pt_mem_outsideArc {o o' : Fin m × ZMod 4} {L k N L' k' N' : ℕ}
    (h : IsStrip hc o P L k N) (h' : IsStrip hc o' P L' k' N')
    (hne : circ (o.1, false) ≠ circ (o'.1, false)) (i : ℕ) :
    pt hc o' i ∈ outsideArc hc o k :=
  fun j _ _ => h.pt_ne h' hne j i

variable {K : Set (Fin m)}

/-- A kept dart with a kept far end is alone on its line. -/
theorem eq_of_start_eq (hK : MeetsCircles circ K) {u : Fin m × ZMod 4}
    (h : (edge u).1 ∈ K) : ∀ {x : Fin m × ZMod 4}, start hc K x = u → x = u := by
  intro x
  induction hn : depth hc K x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro e
    by_cases hx : x.1 ∈ K
    · rwa [start_of_mem hx] at e
    · exfalso
      have hw : (edge (edge (turn x))).1 ∉ K := by rw [hc.edge_edge]; exact hx
      have hd := depth_east (hc := hc) hK hw
      have hs := start_east (hc := hc) hK hw
      rw [east_edge_turn] at hd hs
      have := ih _ (by omega) rfl (hs.symm.trans e)
      rw [← this, hc.edge_edge] at h
      exact hx h

variable {o : Fin m × ZMod 4} {L k N : ℕ} {m' : ℕ} {e : Fin m' → Fin m}
  {hR : MeetsCircles circ (Set.range e)} {hc' : IsDartCode (deleteEdge e hR (hc := hc))
    fun p => circ (e p.1, p.2)} {o₂ : Fin m' × ZMod 4}
  (ho : liftDart e o₂ = o) (hkeep : ∀ i, pt hc o i ∈ Set.range e)

include ho hkeep

/-- Along a circle whose crossings are all kept nothing changes. -/
theorem lift_pos : ∀ i, liftDart e (pos hc' o₂ i) = pos hc o i
  | 0 => ho
  | i + 1 => by
    have hmem : (edge (pos hc o i)).1 ∈ Set.range e := by
      rw [edge_pos hc o]
      exact hkeep (i + 1)
    have e1 := lift_deleteEdge e hR (pos hc' o₂ i) (hc := hc)
    change _ = far hc (Set.range e) (liftDart e (pos hc' o₂ i)) at e1
    rw [lift_pos i, far_eq hmem] at e1
    rw [pos_succ, pos_succ]
    exact Prod.ext (congrArg Prod.fst e1 :) (congrArg (fun d => d.2 + 2) e1 :)

theorem lift_pt (i : ℕ) : e (pt hc' o₂ i) = pt hc o i :=
  congrArg Prod.fst (lift_pos ho hkeep i)

theorem lift_corner (i : ℕ) (j : ZMod 4) :
    liftDart e (corner hc' o₂ i j) = corner hc o i j :=
  Prod.ext (lift_pt ho hkeep i) (congrArg (fun d => d.2 + j) (lift_pos ho hkeep i) :)

variable (h : IsStrip hc o P L k N) (he : Injective e)

include h

omit ho in
/-- The skipped next corner agrees with the next corner on a square. -/
theorem IsStrip.skipNext_square {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ N) {d : Fin m × ZMod 4}
    (hd : d ∈ square hc o k i) : skipNext hc (Set.range e) d = faceNext edge d := by
  have hnext := (h.mem_square_faceNext h1 hi d).2 hd
  have hmem : (edge d).1 ∈ Set.range e := by
    show (faceNext edge d).1 ∈ _
    rcases mem_square_iff.1 hnext with e | e | e | e <;> rw [e] <;> exact hkeep _
  rw [skipNext, last_eq hmem]

include he

open scoped Classical in
/-- **A strip survives the deletion of crossings off its circle.** -/
theorem IsStrip.persists (hd : IsDeletable hc (Set.range e) P) :
    IsStrip hc' o₂ (deleteBase hc e P) L k N where
  colour := by
    have := h.colour
    rw [← ho] at this
    exact this
  period := by
    have e1 := lift_pos (hc' := hc') ho hkeep L
    rw [h.period, ← ho] at e1
    exact Prod.ext (he (congrArg Prod.fst e1 :)) (congrArg Prod.snd e1 :)
  pt_inj i j hi hj e' := h.pt_inj i j hi hj (by
    rw [← lift_pt (hc' := hc') ho hkeep i, e', lift_pt (hc' := hc') ho hkeep j])
  one_le := h.one_le
  lt_left := h.lt_left
  lt_right := h.lt_right
  rung i hi := by
    have e1 := lift_deleteEdge e hR (corner hc' o₂ (k + i) 1) (hc := hc)
    change liftDart e _ = far hc (Set.range e) (liftDart e _) at e1
    rw [lift_corner ho hkeep, far_eq (by rw [h.rung i hi]; exact hkeep i), h.rung i hi,
      ← lift_corner (hc' := hc') ho hkeep i 3] at e1
    exact Prod.ext (he (congrArg Prod.fst e1 :)) (congrArg Prod.snd e1 :)
  top := by
    have hcol : endColour (corner hc o 0 2) = false := by
      rw [endColour_corner hc o h.colour]
      decide
    have hup : endColour (facePrev edge (corner hc o 0 2)) = true := by
      rw [endColour_facePrev hc, hcol]
      rfl
    refine mem_filter.2 ⟨mem_univ _, _, (hd.sat _).1 ?_, hup, 1, ?_⟩
    · rw [faceNext_facePrev hc]
      exact h.top
    rw [iterate_one, hd.skipNext_start (by
      rw [facePrev, hc.edge_edge]
      exact hkeep 0), faceNext_facePrev hc, lift_corner ho hkeep]
  bottom := by
    refine mem_filter.2 ⟨mem_univ _, corner hc o N 3, h.bottom, ?_, 0, ?_⟩
    · rw [endColour_corner hc o h.colour]
      decide
    · rw [iterate_zero_apply, start_of_mem (show (corner hc o N 3).1 ∈ _ from hkeep N),
        lift_corner ho hkeep]
  off i h1 hi d hdsq hdQ := by
    obtain ⟨-, x, hxP, -, n, hn⟩ := mem_filter.1 hdQ
    have hlift : liftDart e d ∈ square hc o k i := by
      rw [mem_square_iff] at hdsq ⊢
      rcases hdsq with rfl | rfl | rfl | rfl <;> rw [lift_corner ho hkeep] <;> tauto
    suffices hs : start hc (Set.range e) x ∈ square hc o k i by
      have hedge : (edge (start hc (Set.range e) x)).1 ∈ Set.range e := by
        show (faceNext edge (start hc (Set.range e) x)).1 ∈ _
        rcases mem_square_iff.1 ((h.mem_square_faceNext h1 hi _).2 hs) with e | e | e | e <;>
          rw [e] <;> exact hkeep _
      refine h.off i h1 hi x ?_ hxP
      exact (congrArg (· ∈ square hc o k i) (eq_of_start_eq hd.meets hedge rfl)).mpr hs
    clear hdsq hdQ
    induction n generalizing d with
    | zero =>
      rw [iterate_zero_apply] at hn
      rw [hn]
      exact hlift
    | succ n ih =>
      rw [iterate_succ_apply'] at hn
      set v := (skipNext hc (Set.range e))^[n] (start hc (Set.range e) x) with hv
      have hvK : v.1 ∈ Set.range e := by
        rcases n with _ | n
        · exact start_mem hd.meets _
        · rw [hv, iterate_succ_apply']
          exact edge_last_mem hd.meets _
      obtain ⟨p, hp⟩ := hvK
      refine ih (p, v.2) (Prod.ext hp.symm rfl) ?_
      show (e p, v.2) ∈ _
      obtain ⟨w, hw⟩ := faceNext_surjective hc.edge_edge (liftDart e d)
      have hwsq : w ∈ square hc o k i := (h.mem_square_faceNext h1 hi w).1 (hw ▸ hlift)
      have hwK : w.1 ∈ Set.range e := by
        rcases mem_square_iff.1 hwsq with e | e | e | e <;> rw [e] <;> exact hkeep _
      have e1 : skipNext hc (Set.range e) v = skipNext hc (Set.range e) w :=
        hn.trans (((h.skipNext_square hkeep h1 hi hwsq).trans hw).symm)
      have hfar : far hc (Set.range e) v = far hc (Set.range e) w := by
        refine Prod.ext (congrArg Prod.fst e1 :) ?_
        exact sub_left_injective (congrArg Prod.snd e1 :)
      have hvw := congrArg (far hc (Set.range e)) hfar
      rw [far_far hd.meets, far_far hd.meets,
        start_of_mem (show v.1 ∈ Set.range e from ⟨p, hp⟩),
        start_of_mem hwK] at hvw
      rw [show ((e p, v.2) : Fin m × ZMod 4) = v from Prod.ext hp rfl, hvw]
      exact hwsq

end FloerAnalysis.Gadget
