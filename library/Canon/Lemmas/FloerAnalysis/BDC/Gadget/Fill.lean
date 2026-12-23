/-
Functions on the corners of a code and of the code without some of its crossings.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Lines

/-!
# Filling in deleted crossings

A function on the corners of a code that does not jump across the arcs of the lower circles at
the crossings outside a set `K` is determined by its values at `K`, which are constant on the
regions of the code without those crossings.  Conversely such values fill in the code, and the
filled function is constant on all regions but the few that meet an arc from a deleted crossing
to one of `K`.

## Main results

* `FloerAnalysis.Gadget.IsFlat.isKeptInvariant`: restricting to `K`.
* `FloerAnalysis.Gadget.IsDeletable.fill_faceNext`: the filled function on regions.
* `FloerAnalysis.Gadget.IsDeletable.fill_edge`: jumps along one family after filling in.
-/

open Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  (hc : IsDartCode edge circ) (K : Set (Fin m)) (P : Finset (Fin m × ZMod 4))

/-- The next end at the same crossing. -/
def rotate (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  (d.1, d.2 + 1)

/-- The corner before a corner in its region. -/
def facePrev (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  edge (rotate d)

/-- The next corner in the code without the crossings outside the set. -/
noncomputable def skipNext (u : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  faceNext edge (last hc K u)

/-- A set of crossings that may be deleted: off the basepoint the regions have at most four
corners, and an arc from a deleted crossing to a kept one lies only on squares whose other two
corners at that side continue the circles of the code without those crossings. -/
structure IsDeletable : Prop where
  /-- Every circle keeps a crossing. -/
  meets : MeetsCircles circ K
  /-- The basepoint lies in a union of regions. -/
  sat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P
  /-- The regions off the basepoint have at most four corners. -/
  nice : ∀ d, d ∉ P →
    faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d
  /-- Before an arc from a deleted crossing to a kept one there is a kept crossing, and after it
  a deleted one. -/
  boundary : ∀ w, endColour w = false → w.1 ∉ K → (edge w).1 ∈ K →
    (facePrev edge w).1 ∈ K ∧ (edge (faceNext edge w)).1 ∉ K
  /-- A region with such an arc is no bigon. -/
  boundary_ne : ∀ w, endColour w = false → w.1 ∉ K → (edge w).1 ∈ K →
    faceNext edge w ≠ facePrev edge w
  /-- The regions continue along the circles of the code without the deleted crossings. -/
  junction : ∀ w, endColour w = false → w.1 ∈ K →
    skipNext hc K w = start hc K (faceNext edge w)

/-- A function on corners without jumps across the lower arcs at the deleted crossings. -/
structure IsFlat (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (K : Set (Fin m))
    (P : Finset (Fin m × ZMod 4)) (D : Fin m × ZMod 4 → ℤ) : Prop where
  /-- It is constant along upper arcs in each region. -/
  upper : ∀ d, endColour d = true → D (faceNext edge d) = D d
  /-- It is constant along lower arcs that start at a kept crossing. -/
  kept : ∀ d, endColour d = false → d.1 ∈ K → D (faceNext edge d) = D d
  /-- It does not jump at deleted crossings. -/
  flat : ∀ x, endColour x = true → x.1 ∉ K → D (rotate x) = D x
  /-- It vanishes at the basepoint. -/
  zero : ∀ x ∈ P, endColour x = true → D x = 0

/-- Values at the kept crossings that are constant on the regions without the deleted ones. -/
structure IsKeptInvariant (G : Fin m × ZMod 4 → ℤ) : Prop where
  /-- They are constant on regions. -/
  next : ∀ u : Fin m × ZMod 4, u.1 ∈ K → G (skipNext hc K u) = G u
  /-- They vanish where a line meets the basepoint. -/
  zero : ∀ x ∈ P, endColour x = true → G (start hc K x) = 0

/-- Filling in the values at the deleted crossings. -/
noncomputable def fill (G : Fin m × ZMod 4 → ℤ) (d : Fin m × ZMod 4) : ℤ :=
  if endColour d then G (start hc K d) else G (start hc K (facePrev edge d))

theorem endColour_rotate (d : Fin m × ZMod 4) : endColour (rotate d) = !endColour d := by
  have : ∀ j : ZMod 4, decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
  exact this _

include hc in
theorem endColour_faceNext (d : Fin m × ZMod 4) :
    endColour (faceNext edge d) = !endColour d := by
  have e : rotate (faceNext edge d) = edge d := Prod.ext rfl (sub_add_cancel _ _)
  have h := endColour_rotate (faceNext edge d)
  rw [e, hc.colour_edge] at h
  rw [h, Bool.not_not]

include hc in
theorem faceNext_facePrev (d : Fin m × ZMod 4) : faceNext edge (facePrev edge d) = d := by
  rw [facePrev, faceNext, hc.edge_edge]
  exact Prod.ext rfl (add_sub_cancel_right _ _)

include hc in
theorem facePrev_faceNext (d : Fin m × ZMod 4) : facePrev edge (faceNext edge d) = d := by
  rw [facePrev, rotate, faceNext, sub_add_cancel, hc.edge_edge]

include hc in
theorem endColour_facePrev (d : Fin m × ZMod 4) :
    endColour (facePrev edge d) = !endColour d := by
  rw [facePrev, hc.colour_edge, endColour_rotate]

include hc in
theorem faceNext_edge_turn (u : Fin m × ZMod 4) :
    faceNext edge (edge (turn u)) = rotate u := by
  rw [faceNext, hc.edge_edge]
  refine Prod.ext rfl ?_
  have : ∀ j : ZMod 4, j + 2 - 1 = j + 1 := by decide
  exact this _

variable {hc K P}

theorem last_start (hK : MeetsCircles circ K) (u : Fin m × ZMod 4) :
    last hc K (start hc K u) = last hc K u := by
  have h := far_start (hc := hc) hK u
  rw [far, far] at h
  exact (CodeDarts.codeMap hc).flip.injective h

/-- A flat function is constant along a line. -/
theorem IsFlat.apply_start {D : Fin m × ZMod 4 → ℤ} (h : IsFlat edge K P D)
    (hK : MeetsCircles circ K) {u : Fin m × ZMod 4} (hu : endColour u = true) :
    D (start hc K u) = D u := by
  induction hn : depth hc K u generalizing u with
  | zero =>
    have hm : u.1 ∈ K := by
      by_contra hm
      simp [depth, hm] at hn
    rw [start_of_mem hm]
  | succ n ih =>
    have hm : u.1 ∉ K := fun hm => by simp [depth_of_mem hm] at hn
    have e : (edge (edge (turn u))).1 ∉ K := by rw [hc.edge_edge]; exact hm
    have hw : endColour (edge (turn u)) = true := by rw [hc.colour_edge, endColour_turn, hu]
    rw [← east_edge_turn hc u, depth_east hK e, Nat.add_right_cancel_iff] at hn
    rw [← east_edge_turn hc u, start_east hK e, ih hw hn, east_edge_turn, ← h.upper _ hw,
      faceNext_edge_turn hc, h.flat u hu hm]

/-- **Restricting a flat function to the kept crossings.** -/
theorem IsFlat.isKeptInvariant {D : Fin m × ZMod 4 → ℤ} (h : IsFlat edge K P D)
    (hd : IsDeletable hc K P) : IsKeptInvariant hc K P D := by
  refine ⟨fun u hu => ?_, fun x hx hcol => by rw [h.apply_start hd.meets hcol]; exact h.zero x hx hcol⟩
  cases hcol : endColour u
  · rw [hd.junction u hcol hu, h.apply_start hd.meets (by rw [endColour_faceNext hc, hcol]; rfl),
      h.kept u hcol hu]
  · have hl : endColour (last hc K u) = true := (endColour_last u).trans hcol
    rw [skipNext, h.upper _ hl, ← h.apply_start (hc := hc) hd.meets hl, start_last hd.meets,
      start_of_mem hu]

/-- A flat function is filled in from its values at the kept crossings. -/
theorem IsFlat.fill_eq {D : Fin m × ZMod 4 → ℤ} (h : IsFlat edge K P D)
    (hK : MeetsCircles circ K) : fill hc K D = D := by
  funext d
  cases hd : endColour d
  · have hp : endColour (facePrev edge d) = true := by rw [endColour_facePrev hc, hd]; rfl
    rw [fill, hd, if_neg (by decide), h.apply_start hK hp, ← h.upper _ hp,
      faceNext_facePrev hc]
  · rw [fill, hd, if_pos rfl, h.apply_start hK hd]

/-- A flat function satisfies the equation of a domain at deleted crossings. -/
theorem IsFlat.balanced {D : Fin m × ZMod 4 → ℤ} (h : IsFlat edge K P D) {p : Fin m}
    (hp : p ∉ K) : D (p, 1) + D (p, 3) - D (p, 0) - D (p, 2) = 0 := by
  have h1 : D (p, 2) = D (p, 1) := h.flat (p, 1) (by simp [endColour]) hp
  have h3 : D (p, 0) = D (p, 3) := h.flat (p, 3) (by simp [endColour]) hp
  omega

variable {G : Fin m × ZMod 4 → ℤ} (hd : IsDeletable hc K P) (hG : IsKeptInvariant hc K P G)

include hd in
/-- The corner at the end of a line is reached from its start. -/
theorem IsDeletable.skipNext_start {x : Fin m × ZMod 4} (h : (edge x).1 ∈ K) :
    skipNext hc K (start hc K x) = faceNext edge x := by
  rw [skipNext, last_start hd.meets, last_eq h]

include hd hG in
theorem IsDeletable.fill_of_mem {d : Fin m × ZMod 4} (h : d.1 ∈ K) : fill hc K G d = G d := by
  cases hcol : endColour d
  · rw [fill, hcol, if_neg (by decide), ← hG.next _ (start_mem hd.meets _),
      hd.skipNext_start (show (edge (facePrev edge d)).1 ∈ K by
        rw [facePrev, hc.edge_edge]; exact h), faceNext_facePrev hc]
  · rw [fill, hcol, if_pos rfl, start_of_mem h]

include hd hG in
/-- Across an arc between two deleted crossings. -/
theorem IsDeletable.start_eq_of_deleted {d : Fin m × ZMod 4} (hcol : endColour d = false)
    (hp : d.1 ∉ K) (hq : (edge d).1 ∉ K) :
    G (start hc K (facePrev edge d)) = G (start hc K (faceNext edge d)) := by
  induction hn : depth hc K (facePrev edge d) using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have hx : endColour (facePrev edge d) = true := by rw [endColour_facePrev hc, hcol]; rfl
    have hx' : endColour (faceNext edge d) = true := by rw [endColour_faceNext hc, hcol]; rfl
    by_cases hP : d ∈ P
    · rw [hG.zero _ ((hd.sat _).1 (by rwa [faceNext_facePrev hc])) hx,
        hG.zero _ ((hd.sat d).2 hP) hx']
    have e2 : faceNext edge (faceNext edge (faceNext edge d)) = facePrev edge d := by
      refine faceNext_injective hc.edge_edge ?_
      rw [faceNext_facePrev hc]
      exact hd.nice d hP
    set x := facePrev edge d
    set x' := faceNext edge d
    have hd2 : endColour (faceNext edge x') = false := by rw [endColour_faceNext hc, hx']; rfl
    have hA : (edge (faceNext edge x')).1 = x.1 := (congrArg Prod.fst e2 :)
    by_cases hB : (edge x').1 ∈ K
    · have hk : (faceNext edge x').1 ∈ K := hB
      have e := hd.junction _ hd2 hk
      rw [e2] at e
      rw [← e, hG.next _ hk, ← hd.skipNext_start hB, hG.next _ (start_mem hd.meets _)]
    · have hA' : x.1 ∉ K := fun hA' => by
        have h := (hd.boundary _ hd2 hB (hA ▸ hA')).1
        rw [facePrev_faceNext hc] at h
        exact hq h
      have e3 : edge (faceNext edge x') = rotate x := by
        rw [← e2, rotate, faceNext, faceNext]
        exact Prod.ext rfl (sub_add_cancel _ _).symm
      have hw : (edge (edge (turn x))).1 ∉ K := by rw [hc.edge_edge]; exact hA'
      have hp3 : facePrev edge (rotate x) = edge (turn x) := by
        rw [facePrev, rotate, rotate, turn, add_assoc]
        rfl
      have hn3 : faceNext edge (rotate x) = (codeMap hc).east x' := by
        rw [← e3, east_eq, turn, faceNext, faceNext, hc.edge_edge]
        refine Prod.ext rfl ?_
        have : ∀ j : ZMod 4, j - 1 - 1 = j + 2 := by decide
        exact this _
      have hlt : depth hc K (edge (turn x)) < n := by
        have h := depth_east (hc := hc) hd.meets hw
        rw [east_edge_turn] at h
        omega
      have h := ih _ hlt (d := rotate x) (by rw [endColour_rotate, hx]; rfl) hA'
        (by rw [← e3, hc.edge_edge]; exact hB) (by rw [hp3])
      rw [hp3, hn3, ← start_east hd.meets hw, east_edge_turn, start_east hd.meets hB] at h
      exact h

include hd hG in
/-- **The filled function is constant on regions** away from the arcs from deleted crossings to
kept ones, and there when the values on both sides agree. -/
theorem IsDeletable.fill_faceNext (d : Fin m × ZMod 4)
    (hb : endColour d = false → d.1 ∉ K → (edge d).1 ∈ K →
      G (facePrev edge d) = G (start hc K (faceNext edge d))) :
    fill hc K G (faceNext edge d) = fill hc K G d := by
  cases hcol : endColour d
  · rw [fill, endColour_faceNext hc, hcol, Bool.not_false, if_pos rfl]
    by_cases hp : d.1 ∈ K
    · rw [hd.fill_of_mem hG hp, ← hd.junction d hcol hp, hG.next d hp]
    · rw [fill, hcol, if_neg (by decide)]
      by_cases hq : (edge d).1 ∈ K
      · rw [start_of_mem (hd.boundary d hcol hp hq).1, hb hcol hp hq]
      · exact (hd.start_eq_of_deleted hG hcol hp hq).symm
  · rw [fill, fill, endColour_faceNext hc, hcol, if_neg (by decide), if_pos rfl,
      facePrev_faceNext hc]

include hd hG in
theorem IsDeletable.isFlat_fill : IsFlat edge K P (fill hc K G) where
  upper d h := hd.fill_faceNext hG d fun h' => absurd (h.symm.trans h') (by decide)
  kept d _ hk := hd.fill_faceNext hG d fun _ h' => absurd hk h'
  flat x hx hp := by
    have e : facePrev edge (rotate x) = edge (turn x) := by
      rw [facePrev, rotate, rotate, turn, add_assoc]
      rfl
    have hw : (edge (edge (turn x))).1 ∉ K := by rw [hc.edge_edge]; exact hp
    rw [fill, fill, endColour_rotate, hx, if_neg (by decide), if_pos rfl, e,
      ← start_east hd.meets hw, east_edge_turn]
  zero x hx hcol := by rw [fill, hcol, if_pos rfl]; exact hG.zero x hx hcol

include hd hG in
/-- Values without jumps along one family fill in without jumps along it. -/
theorem IsDeletable.fill_edge (e : Bool)
    (hface : ∀ d, fill hc K G (faceNext edge d) = fill hc K G d)
    (he : ∀ u : Fin m × ZMod 4, u.1 ∈ K → endColour u = e → G (far hc K u) = G u)
    {d : Fin m × ZMod 4} (hcol : endColour d = e) :
    fill hc K G (edge d) = fill hc K G d := by
  cases e
  · have hf := hd.isFlat_fill hG
    by_cases hq : (edge d).1 ∈ K
    · by_cases hp : d.1 ∈ K
      · rw [hd.fill_of_mem hG hq, hd.fill_of_mem hG hp, ← far_eq (hc := hc) hq, he d hp hcol]
      · have hx : endColour (faceNext edge (edge d)) = true := by
          rw [endColour_faceNext hc, hc.colour_edge, hcol]; rfl
        have e1 : rotate (faceNext edge (edge d)) = d := by
          rw [rotate, faceNext, hc.edge_edge]
          exact Prod.ext rfl (sub_add_cancel _ _)
        have h := hf.flat _ hx (by rw [faceNext, hc.edge_edge]; exact hp)
        rw [e1] at h
        rw [h, hface]
    · have hx : endColour (faceNext edge d) = true := by rw [endColour_faceNext hc, hcol]; rfl
      have h := hf.flat _ hx hq
      rw [rotate, faceNext, sub_add_cancel] at h
      rw [← hface d]
      exact h
  · rw [fill, fill, hc.colour_edge, hcol, if_pos rfl, if_pos rfl]
    have hs : start hc K (edge d) = far hc K (start hc K d) := by
      rw [far_start hd.meets]
      by_cases hq : (edge d).1 ∈ K
      · rw [start_of_mem hq, far_eq hq]
      · rw [start, if_neg hq, ← east_eq hc, far_east hd.meets hq]
    rw [hs, he _ (start_mem hd.meets d) ((endColour_start d).trans hcol)]

end FloerAnalysis.Gadget
