/-
A face of a code surrounded by one more component.
-/
import Canon.Lemmas.Diagram.ErasePlanar

/-!
# A ring around a face

The corners of a face of a code lie at different crossings.  A further component runs once around
the face and crosses, in turn, the strands that leave these crossings on the side away from the
face.  The arcs so obtained are planar: a flow on them, corrected along the sides of the face, is a
flow on the code, and a potential of the latter gives one of the former.

## Main definitions and results

* `Checks.CodeMoves.exists_code`: the code of given arcs between finitely many crossings.
* `Checks.CodeMoves.IsFace`: a face with its corners at different crossings.
* `Checks.CodeMoves.ringEdge`: the arcs with the ring.
* `Checks.CodeMoves.exists_potential_ringEdge`: they satisfy the flow criterion.
-/

open Diagram

noncomputable section

namespace Checks.CodeMoves

/-- **The code of given arcs** between finitely many crossings, if every flow on them has a
potential. -/
theorem exists_code {C : Type} [Finite C] (edge : C × ZMod 4 → C × ZMod 4)
    (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hflow : ∀ z : C × ZMod 4 → ℤ, (∀ d, z (edge d) = -z d) →
      (∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) →
        ∃ g : C × ZMod 4 → ℚ, (∀ d, g (d.1, d.2 + 1) = g d - z d) ∧ ∀ d, g (edge d) = g d - z d)
    (ov : C × ZMod 4 → Bool) (hov : ∀ c i, ov (c, i + 1) = !ov (c, i)) (l : ℕ) :
    ∃ (Z : PD) (e : C ≃ Z.Crossing), Z.loops = l ∧
      (∀ d, Z.edge (e d.1, d.2) = (e (edge d).1, (edge d).2)) ∧
        ∀ d, Z.isOver (e d.1, d.2) = ov d := by
  have := Fintype.ofFinite C
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let E : C × ZMod 4 ≃ Fin (Fintype.card C) × ZMod 4 := e.prodCongr (Equiv.refl _)
  have h1 : ∀ d, E (edge (E.symm (E (edge (E.symm d))))) = d := fun d => by simp [hee]
  have h2 : ∀ d, E (edge (E.symm d)) ≠ d := fun d hd =>
    hne (E.symm d) (by rw [Equiv.eq_symm_apply]; exact hd)
  refine ⟨{ numCrossings := Fintype.card C
            edge := fun d => E (edge (E.symm d))
            edge_edge := h1
            edge_ne := h2
            isOver := fun d => ov (E.symm d)
            isOver_rot := fun c i => hov (e.symm c) i
            loops := l
            planar := ⟨h1, faceCount_eq_of_flows _ h1 h2 fun z hz hc => ?_⟩ },
    e, rfl, fun d => ?_, fun d => ?_⟩
  · obtain ⟨g, hg1, hg2⟩ := hflow (fun d => z (E d))
      (fun d => by simpa using hz (E d)) fun c => by
        have := hc (e c)
        rw [show ∑ i : ZMod 4, z (e c, i) = z (e c, 0) + z (e c, 1) + z (e c, 2) + z (e c, 3) from
          Fin.sum_univ_four _] at this
        exact this
    refine ⟨fun d => g (E.symm d), fun d => ?_, fun d => ?_⟩
    · have h3 := hg1 (edge (E.symm d))
      have h4 := hg2 (E.symm d)
      have h5 := hz d
      simp only [Equiv.apply_symm_apply] at h3 h4
      have h6 : g (E.symm ((E (edge (E.symm d))).1, (E (edge (E.symm d))).2 + 1)) =
          g ((edge (E.symm d)).1, (edge (E.symm d)).2 + 1) :=
        congrArg g (Prod.ext (e.symm_apply_apply _) rfl)
      show g _ = g _
      rw [h6, h3, h4, h5]
      push_cast
      ring
    · have h4 := hg2 (E.symm d)
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h4 ⊢
      rw [h4]
      ring
  · exact congrArg (fun x => E (edge x)) (E.symm_apply_apply d)
  · exact congrArg ov (E.symm_apply_apply d)

variable {Y : PD} {n : ℕ}

/-- The darts `a j` are the corners of a face: from the dart after `a j` an arc leads to the next
corner, and the corners are at different crossings. -/
structure IsFace (a : ZMod n → Y.Dart) : Prop where
  /-- The corners are at different crossings. -/
  inj : Function.Injective fun j => (a j).1
  /-- The sides of the face. -/
  edge : ∀ j, Y.edge (Y.rot (a j)) = a (j + 1)

/-- The darts at the corners of a face that point away from it, two at every corner. -/
def leg (a : ZMod n → Y.Dart) (l : ZMod n × Bool) : Y.Dart :=
  if l.2 then Y.opp (Y.rot (a l.1)) else Y.opp (a l.1)

/-- The next leg counterclockwise around the face. -/
def next : ZMod n × Bool ≃ ZMod n × Bool where
  toFun l := if l.2 then (l.1 - 1, false) else (l.1, true)
  invFun l := if l.2 then (l.1, false) else (l.1 + 1, true)
  left_inv := by rintro ⟨j, _ | _⟩ <;> simp
  right_inv := by rintro ⟨j, _ | _⟩ <;> simp

namespace IsFace

variable {a : ZMod n → Y.Dart} (h : IsFace a)
include h

/-- The darts at the corners are different. -/
theorem spoke_inj {j j' : ZMod n} {k k' : ZMod 4}
    (e : ((a j).1, (a j).2 + k) = ((a j').1, (a j').2 + k')) : j = j' ∧ k = k' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  obtain rfl := h.inj h1
  exact ⟨rfl, add_left_cancel h2⟩

/-- Different legs are different darts. -/
theorem leg_injective : Function.Injective (leg a) := by
  have e2 : ∀ j, Y.opp (a j) = ((a j).1, (a j).2 + 2) := fun _ => rfl
  have e3 : ∀ j, Y.opp (Y.rot (a j)) = ((a j).1, (a j).2 + 3) := fun j =>
    Prod.ext rfl (by show (a j).2 + 1 + 2 = _; rw [add_assoc]; rfl)
  rintro ⟨j, _ | _⟩ ⟨j', _ | _⟩ hl <;> simp only [leg, e2, e3, if_true, if_false,
    Bool.false_eq_true] at hl <;> obtain ⟨h1, h2⟩ := h.spoke_inj hl
  · rw [h1]
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)
  · rw [h1]

/-- A leg is not a corner, nor the dart after one. -/
theorem leg_ne (l : ZMod n × Bool) (j : ZMod n) : leg a l ≠ a j ∧ leg a l ≠ Y.rot (a j) := by
  have e0 : ∀ j, a j = ((a j).1, (a j).2 + 0) := fun _ => by rw [add_zero]
  have e1 : ∀ j, Y.rot (a j) = ((a j).1, (a j).2 + 1) := fun _ => rfl
  have e2 : ∀ j, Y.opp (a j) = ((a j).1, (a j).2 + 2) := fun _ => rfl
  have e3 : ∀ j, Y.opp (Y.rot (a j)) = ((a j).1, (a j).2 + 3) := fun j =>
    Prod.ext rfl (by show (a j).2 + 1 + 2 = _; rw [add_assoc]; rfl)
  obtain ⟨i, _ | _⟩ := l <;> simp only [leg, if_true, if_false, Bool.false_eq_true] <;>
    refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e0 j, e2] at e
    exact absurd (h.spoke_inj e).2 (by decide)
  · rw [e1 j, e2] at e
    exact absurd (h.spoke_inj e).2 (by decide)
  · rw [e0 j, e3] at e
    exact absurd (h.spoke_inj e).2 (by decide)
  · rw [e1 j, e3] at e
    exact absurd (h.spoke_inj e).2 (by decide)

/-- The dart after a corner is not a corner. -/
theorem rot_ne (i j : ZMod n) : Y.rot (a i) ≠ a j := fun e => by
  have e' : ((a i).1, (a i).2 + 1) = ((a j).1, (a j).2 + 0) := by rw [add_zero]; exact e
  exact absurd (h.spoke_inj e').2 (by decide)

/-- The arc that ends at a corner comes from the corner before. -/
theorem edge_corner (j : ZMod n) : Y.edge (a j) = Y.rot (a (j - 1)) := by
  have := h.edge (j - 1)
  rw [sub_add_cancel] at this
  rw [← this, Y.edge_edge]

end IsFace

/-! ### The arcs with the ring -/

/-- The crossings of the code with the ring. -/
abbrev RingCrossing (Y : PD) (n : ℕ) : Type := Y.Crossing ⊕ (ZMod n × Bool)

variable (a : ZMod n → Y.Dart)

/-- A dart of the code, as a dart of the code with the ring. -/
def ringLift (n : ℕ) (d : Y.Dart) : RingCrossing Y n × ZMod 4 := (.inl d.1, d.2)

open Classical in
/-- The dart at which the arc of a dart begins behind the ring. -/
def ringFar (d : Y.Dart) : RingCrossing Y n × ZMod 4 :=
  if h : ∃ l, leg a l = d then (.inr h.choose, 2) else ringLift n d

open Classical in
/-- **The arcs with the ring**: the ring crosses the legs, its darts `0` point to the face, and it
runs counterclockwise from the dart `3` of one crossing to the dart `1` of the next. -/
def ringEdge (x : RingCrossing Y n × ZMod 4) : RingCrossing Y n × ZMod 4 :=
  match x with
  | (.inl c, i) =>
      if h : ∃ l, leg a l = (c, i) then (.inr h.choose, 0) else ringFar a (Y.edge (c, i))
  | (.inr l, i) =>
      if i = 0 then ringLift n (leg a l) else if i = 1 then (.inr (next.symm l), 3)
      else if i = 2 then ringFar a (Y.edge (leg a l)) else (.inr (next l), 1)

variable {a}

section

variable (h : IsFace a)
include h

/-- Behind the ring the arc of a leg begins at the crossing of the ring. -/
theorem ringFar_leg (l : ZMod n × Bool) : ringFar a (leg a l) = (.inr l, 2) := by
  have hl : ∃ l', leg a l' = leg a l := ⟨l, rfl⟩
  rw [ringFar, dif_pos hl, h.leg_injective hl.choose_spec]

/-- The ring cuts the legs. -/
theorem ringEdge_leg (l : ZMod n × Bool) : ringEdge a (ringLift n (leg a l)) = (.inr l, 0) := by
  have hl : ∃ l', leg a l' = ((leg a l).1, (leg a l).2) := ⟨l, rfl⟩
  refine (dif_pos hl).trans ?_
  rw [h.leg_injective hl.choose_spec]

end

/-- Away from the legs an arc begins where it began. -/
theorem ringFar_of_ne {d : Y.Dart} (hd : ∀ l, leg a l ≠ d) : ringFar a d = ringLift n d := by
  rw [ringFar, dif_neg (by simpa using hd)]

/-- Behind the ring the arcs are those of the code. -/
theorem ringEdge_far (h : IsFace a) (d : Y.Dart) :
    ringEdge a (ringFar a d) = ringFar a (Y.edge d) := by
  by_cases hd : ∃ l, leg a l = d
  · obtain ⟨l, rfl⟩ := hd
    rw [ringFar_leg h]
    rfl
  · rw [ringFar_of_ne (by simpa using hd)]
    exact dif_neg hd

/-- The darts of the code with the ring. -/
theorem ring_cases (h : IsFace a) (x : RingCrossing Y n × ZMod 4) :
    (∃ d, x = ringFar a d) ∨ (∃ l, x = ringLift n (leg a l)) ∨
      ∃ l, x = (.inr l, 0) ∨ x = (.inr l, 1) ∨ x = (.inr l, 3) := by
  obtain ⟨c | l, i⟩ := x
  · by_cases hd : ∃ l, leg a l = (c, i)
    · obtain ⟨l, hl⟩ := hd
      exact Or.inr (Or.inl ⟨l, by rw [hl]; rfl⟩)
    · exact Or.inl ⟨(c, i), (ringFar_of_ne (by simpa using hd)).symm⟩
  · have key : ∀ i : ZMod 4, i = 2 ∨ i = 0 ∨ i = 1 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨leg a l, (ringFar_leg h l).symm⟩
    · exact Or.inr (Or.inr ⟨l, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨l, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr ⟨l, Or.inr (Or.inr rfl)⟩)

/-- The arcs pair the darts. -/
theorem ringEdge_ringEdge (h : IsFace a) (x : RingCrossing Y n × ZMod 4) :
    ringEdge a (ringEdge a x) = x := by
  rcases ring_cases h x with ⟨d, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl | rfl | rfl⟩
  · rw [ringEdge_far h, ringEdge_far h, Y.edge_edge]
  · rw [ringEdge_leg h]
    rfl
  · exact ringEdge_leg h l
  · exact congrArg (fun l => ((.inr l, 1) : RingCrossing Y n × ZMod 4)) (next.apply_symm_apply l)
  · exact congrArg (fun l => ((.inr l, 3) : RingCrossing Y n × ZMod 4)) (next.symm_apply_apply l)

/-- The arcs have two ends. -/
theorem ringEdge_ne (h : IsFace a) (x : RingCrossing Y n × ZMod 4) : ringEdge a x ≠ x := by
  have hfar : ∀ d d', ringFar a d = ringFar a d' → d = d' := by
    intro d d' e
    by_cases hd : ∃ l, leg a l = d <;> by_cases hd' : ∃ l, leg a l = d'
    · obtain ⟨l, rfl⟩ := hd
      obtain ⟨l', rfl⟩ := hd'
      rw [ringFar_leg h, ringFar_leg h] at e
      rw [Sum.inr.inj (Prod.mk.inj e).1]
    · obtain ⟨l, rfl⟩ := hd
      rw [ringFar_leg h, ringFar_of_ne (by simpa using hd')] at e
      exact absurd (Prod.mk.inj e).1 (by simp)
    · obtain ⟨l', rfl⟩ := hd'
      rw [ringFar_leg h, ringFar_of_ne (by simpa using hd)] at e
      exact absurd (Prod.mk.inj e).1 (by simp)
    · rw [ringFar_of_ne (by simpa using hd), ringFar_of_ne (by simpa using hd')] at e
      exact Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2
  rcases ring_cases h x with ⟨d, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl | rfl | rfl⟩
  · rw [ringEdge_far h]
    exact fun e => Y.edge_ne d (hfar _ _ e)
  · rw [ringEdge_leg h]
    simp [ringLift]
  · show ringLift n (leg a l) ≠ _
    simp [ringLift]
  · exact fun e => absurd (congrArg Prod.snd e) (show (3 : ZMod 4) ≠ 1 by decide)
  · exact fun e => absurd (congrArg Prod.snd e) (show (1 : ZMod 4) ≠ 3 by decide)

/-! ### Planarity -/

/-- **Every flow on the arcs with the ring has a potential.** -/
theorem exists_potential_ringEdge (h : IsFace a) (z : RingCrossing Y n × ZMod 4 → ℤ)
    (hz : ∀ x, z (ringEdge a x) = -z x)
    (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) :
    ∃ g : RingCrossing Y n × ZMod 4 → ℚ,
      (∀ x, g (x.1, x.2 + 1) = g x - z x) ∧ ∀ x, g (ringEdge a x) = g x - z x := by
  classical
  have hainj : Function.Injective a := fun i j e => h.inj (congrArg Prod.fst e)
  -- the correction at the corners
  obtain ⟨s, hsa, hs0⟩ : ∃ s : Y.Dart → ℤ, (∀ j, s (a j) = -z (.inr (j, true), 3)) ∧
      ∀ d, (∀ j, a j ≠ d) → s d = 0 :=
    ⟨Function.extend a (fun j => -z (.inr (j, true), 3)) 0, fun j => hainj.extend_apply _ _ j,
      fun d hd => Function.extend_apply' _ _ _ (by simpa using hd)⟩
  have hsleg : ∀ l, s (leg a l) = 0 := fun l => hs0 _ fun j e => (h.leg_ne l j).1 e.symm
  have hsrot : ∀ j, s (Y.rot (a j)) = 0 := fun j => hs0 _ fun i e => h.rot_ne j i e.symm
  have hsedge : ∀ d, (∀ j, Y.rot (a j) ≠ d) → s (Y.edge d) = 0 := fun d hd => hs0 _ fun j e =>
    hd (j - 1) (by rw [← h.edge_corner, e, Y.edge_edge])
  have hz0 : ∀ l, z (ringLift n (leg a l)) = -z (.inr l, 0) := fun l => by
    have := hz (ringLift n (leg a l))
    rw [ringEdge_leg h] at this
    omega
  have hz1 : ∀ l, z (.inr (next l), 1) = -z (.inr l, 3) := fun l => hz (.inr l, 3)
  -- the flow on the code
  obtain ⟨y, hy⟩ : ∃ y : Y.Dart → ℤ, ∀ d, y d = z (ringFar a d) + (s (Y.edge d) - s d) :=
    ⟨_, fun _ => rfl⟩
  have hyleg : ∀ l, y (leg a l) = z (.inr l, 2) := fun l => by
    rw [hy, ringFar_leg h, hsleg, hsedge _ fun j e => (h.leg_ne l j).2 e.symm]
    ring
  have hyold : ∀ d, (∀ l, leg a l ≠ d) → y d = z (ringLift n d) + (s (Y.edge d) - s d) :=
    fun d hd => by rw [hy, ringFar_of_ne hd]
  have hya : ∀ j, y (a j) = z (ringLift n (a j)) + z (.inr (j, true), 3) := fun j => by
    rw [hyold _ fun l => (h.leg_ne l j).1, hsa, h.edge_corner, hsrot]
    ring
  have hyr : ∀ j, y (Y.rot (a j)) = z (ringLift n (Y.rot (a j))) - z (.inr (j + 1, true), 3) :=
    fun j => by
    rw [hyold _ fun l => (h.leg_ne l j).2, hsrot, h.edge, hsa]
    ring
  have hopp : ∀ j, Y.rot (Y.rot (a j)) = leg a (j, false) := fun j => Y.rot_rot _
  have hopp' : ∀ j, Y.rot (Y.rot (Y.rot (a j))) = leg a (j, true) := fun j => Y.rot_rot _
  have hround : ∀ j, Y.rot (leg a (j, true)) = a j := fun j => by
    rw [← hopp', Y.rot_rot_rot_rot]
  obtain ⟨g, hg1, hg2⟩ := Y.isPlanar.exists_flow_potential y
    (fun d => by
      have h1 := hz (ringFar a d)
      rw [ringEdge_far h] at h1
      rw [hy, hy, h1, Y.edge_edge]
      ring)
    fun c => by
      by_cases hcc : ∃ j, (a j).1 = c
      · obtain ⟨j, rfl⟩ := hcc
        have h1 := Y.sum_crossing_eq_rot (fun d => z (ringLift n d)) (a j)
        have h2 : ∑ i : ZMod 4, z (ringLift n ((a j).1, i)) = 0 :=
          (Fin.sum_univ_four _).trans (hc (.inl (a j).1))
        have h3 := hc (.inr (j, false))
        have h4 := hc (.inr (j, true))
        have h5 := hz1 (j + 1, true)
        have h6 := hz1 (j, false)
        simp only [next, Equiv.coe_fn_mk, if_true, if_false, Bool.false_eq_true,
          add_sub_cancel_right] at h5 h6
        rw [h2, hopp', hopp, hz0, hz0] at h1
        rw [Y.sum_crossing_eq_rot y (a j), hopp', hopp, hya, hyr, hyleg, hyleg]
        omega
      · push Not at hcc
        have h1 : ∀ i, y (c, i) = z (.inl c, i) := fun i => by
          rw [hyold (c, i), hs0 (c, i), hsedge (c, i)]
          · show z (.inl c, i) + (0 - 0) = _
            ring
          · exact fun j e => hcc j (congrArg Prod.fst e)
          · exact fun j e => hcc j (congrArg Prod.fst e)
          · rintro ⟨j, _ | _⟩ e <;> exact hcc j (congrArg Prod.fst e)
        rw [Finset.sum_congr rfl fun i _ => h1 i]
        exact (Fin.sum_univ_four _).trans (hc (.inl c))
  have hrot : ∀ d, g (Y.rot d) = g d - y d := fun d => by
    have h1 := hg1 (Y.edge d)
    rw [Y.edge_edge] at h1
    rw [h1, hg2 d]
    ring
  have hedge : ∀ d, g (Y.edge d) = g d - y d := fun d => by
    rw [hg2 d]
    ring
  -- the potential
  obtain ⟨G, hGleg, hGold, hG0, hG1, hG2, hG3⟩ : ∃ G : RingCrossing Y n × ZMod 4 → ℚ,
      (∀ l, G (ringLift n (leg a l)) = g (leg a l) + z (.inr l, 1)) ∧
      (∀ d, (∀ l, leg a l ≠ d) → G (ringLift n d) = g d + s d) ∧
      (∀ l, G (.inr l, 0) = g (leg a l) - z (.inr l, 2) - z (.inr l, 3)) ∧
      (∀ l, G (.inr l, 1) = g (leg a l) + z (.inr l, 1)) ∧
      (∀ l, G (.inr l, 2) = g (leg a l)) ∧ ∀ l, G (.inr l, 3) = g (leg a l) - z (.inr l, 2) := by
    refine ⟨fun x => match x with
      | (.inl c, i) => if h : ∃ l, leg a l = (c, i) then g (c, i) + z (.inr h.choose, 1)
          else g (c, i) + s (c, i)
      | (.inr l, i) => if i = 0 then g (leg a l) - z (.inr l, 2) - z (.inr l, 3)
          else if i = 1 then g (leg a l) + z (.inr l, 1)
          else if i = 2 then g (leg a l) else g (leg a l) - z (.inr l, 2),
      fun l => ?_, fun d hd => ?_, fun l => rfl, fun l => rfl, fun l => rfl, fun l => rfl⟩
    · have hl : ∃ l', leg a l' = ((leg a l).1, (leg a l).2) := ⟨l, rfl⟩
      refine (dif_pos hl).trans ?_
      rw [h.leg_injective hl.choose_spec]
    · exact dif_neg (by simpa using hd)
  have hsum : ∀ l, (z (.inr l, 0) : ℚ) + z (.inr l, 1) + z (.inr l, 2) + z (.inr l, 3) = 0 :=
    fun l => by exact_mod_cast hc (.inr l)
  have hfar : ∀ d, G (ringFar a d) = g d + s d := fun d => by
    by_cases hd : ∃ l, leg a l = d
    · obtain ⟨l, rfl⟩ := hd
      rw [ringFar_leg h, hG2, hsleg]
      simp
    · rw [ringFar_of_ne (by simpa using hd), hGold _ (by simpa using hd)]
  have hring : ∀ l, G (.inr (next l), 1) = G (.inr l, 3) - z (.inr l, 3) := by
    intro l
    have h1 : g (leg a (next l)) = g (leg a l) - z (.inr l, 2) := by
      rw [← hyleg, ← hrot]
      obtain ⟨j, _ | _⟩ := l
      · show g (leg a (j, true)) = g (Y.rot (leg a (j, false)))
        rw [← hopp', ← hopp]
      · show g (leg a (j - 1, false)) = _
        rw [hround, ← hopp, ← h.edge_corner]
        exact hg1 (a j)
    rw [hG1, hG3, h1, hz1]
    push_cast
    ring
  refine ⟨G, fun x => ?_, fun x => ?_⟩
  · obtain ⟨c | l, i⟩ := x
    · show G (ringLift n (Y.rot (c, i))) = G (ringLift n (c, i)) - z (ringLift n (c, i))
      generalize ((c, i) : Y.Dart) = d
      by_cases hd : ∃ l, leg a l = d
      · obtain ⟨⟨j, _ | _⟩, rfl⟩ := hd
        · have h1 := hsum (j, false)
          have h2 : (z (.inr (j, true), 1) : ℚ) = -z (.inr (j, false), 3) := by
            exact_mod_cast hz1 (j, false)
          rw [show Y.rot (leg a (j, false)) = leg a (j, true) by rw [← hopp, hopp'], hGleg, hGleg,
            hz0, ← hopp', hrot, hopp, hyleg]
          push_cast
          linarith
        · have h1 := hsum (j, true)
          rw [hround, hGold _ fun l => (h.leg_ne l j).1, hGleg, hz0, hsa]
          have h2 := hrot (leg a (j, true))
          rw [hround, hyleg] at h2
          rw [h2]
          push_cast
          linarith
      · have hd' : ∀ l, leg a l ≠ d := by simpa using hd
        rw [hGold d hd']
        have h1 : g d + s d - z (ringLift n d) = g (Y.rot d) + s (Y.edge d) := by
          rw [hrot, hyold d hd']
          push_cast
          ring
        rw [h1]
        by_cases hr : ∃ j, Y.rot (a j) = d
        · obtain ⟨j, rfl⟩ := hr
          have h2 : (z (.inr (j, false), 1) : ℚ) = -z (.inr (j + 1, true), 3) := by
            have := hz1 (j + 1, true)
            simp only [next, Equiv.coe_fn_mk, if_true, add_sub_cancel_right] at this
            exact_mod_cast this
          rw [hopp, hGleg, h.edge, hsa, h2]
          push_cast
          ring
        · push Not at hr
          have h2 : ∀ l, leg a l ≠ Y.rot d := by
            rintro ⟨j, _ | _⟩ e
            · exact hr j (Y.rotPerm.injective (show Y.rot (Y.rot (a j)) = Y.rot d by rw [hopp, e]))
            · refine hd' (j, false) (Y.rotPerm.injective ?_)
              show Y.rot (leg a (j, false)) = Y.rot d
              rw [← e, ← hopp, hopp']
          rw [hGold _ h2, hsedge d hr, hs0 (Y.rot d) fun j e => hd' (j, true)
            (Y.rotPerm.injective (show Y.rot (leg a (j, true)) = Y.rot d by rw [hround, e]))]
    · have h1 := hsum l
      have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · show G (.inr l, 1) = _
        rw [hG1, hG0]
        linarith
      · show G (.inr l, 2) = _
        rw [hG1, hG2]
        ring
      · show G (.inr l, 3) = _
        rw [hG2, hG3]
      · show G (.inr l, 0) = _
        rw [hG3, hG0]
  · rcases ring_cases h x with ⟨d, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl | rfl | rfl⟩
    · rw [ringEdge_far h, hfar, hfar, hedge, hy]
      push_cast
      ring
    · have h1 := hsum l
      rw [ringEdge_leg h, hG0, hGleg, hz0]
      push_cast
      linarith
    · have h1 := hsum l
      show G (ringLift n (leg a l)) = _
      rw [hG0, hGleg]
      linarith
    · obtain ⟨l, rfl⟩ := next.surjective l
      have h1 := hring l
      show G (.inr (next.symm (next l)), 3) = _
      rw [Equiv.symm_apply_apply, h1, hz1]
      push_cast
      ring
    · exact hring l

end Checks.CodeMoves
