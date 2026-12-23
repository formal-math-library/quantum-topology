/-
Regions with a deleted crossing have distinct corners.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FlatCorners

/-!
# Regions at deleted crossings

When the first arc of a strip is deleted, the regions of the new code are chains of old ones,
glued along the lower arcs at deleted crossings.  A function that is flat for the deletion is
constant along such a chain, so where it is not zero the chain avoids the basepoint.  There no
region meets one crossing in two corners: such a pinched region would make the next region down
the arc pinched too, as far as the first square, which is not pinched.

## Main results

* `FloerAnalysis.Gadget.IsStrip.injOn_fst_faceOf`: the corners of such a region are at different
  crossings.
* `FloerAnalysis.Gadget.IsStrip.edge_notMem_faceOf`: the regions on the two sides of a deleted
  lower arc are different.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {D : Fin m × ZMod 4 → ℤ}

/-- No circle with a deleted crossing has only that one. -/
theorem IsDeletable.fst_edge_ne {K : Set (Fin m)} (hd : IsDeletable hc K P) {u : Fin m × ZMod 4}
    (hu : u.1 ∉ K) : (edge u).1 ≠ u.1 := by
  intro e
  have hne : edge u ≠ u := hc.edge_ne u
  have hcol := hc.colour_edge u
  have hturn : edge u = turn u := by
    refine Prod.ext e ?_
    have h2 : (edge u).2 ≠ u.2 := fun e2 => hne (Prod.ext e e2)
    simp only [endColour, decide_eq_decide] at hcol
    show (edge u).2 = u.2 + 2
    revert hcol h2
    generalize (edge u).2 = i
    generalize u.2 = j
    revert i j
    decide
  have heast : ∀ n, (codeMap hc).east^[n] u = u := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, east_eq, hturn, turn_turn]
  obtain ⟨n, hn⟩ := exists_steps (hc := hc) hd.meets u
  rw [heast] at hn
  exact hu hn

variable (h : IsStrip hc o P L k N) (hd : IsDeletable hc (outsideArc hc o k) P)
  (hD : IsFlat edge (outsideArc hc o k) P D)

theorem corner_notMem_outsideArc {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k) (j : ZMod 4) :
    (corner hc o i j).1 ∉ outsideArc hc o k := fun hm => hm i h1 hi rfl

/-- A dart at a crossing with number `i` is a corner with that number. -/
theorem exists_corner_eq {u : Fin m × ZMod 4} {i : ℕ} (hu : pt hc o i = u.1) :
    ∃ j, u = corner hc o i j :=
  ⟨u.2 - (pos hc o i).2, Prod.ext hu.symm (add_sub_cancel _ _).symm⟩

include hd hD in
theorem notMem_of_ne_zero {d : Fin m × ZMod 4} (h0 : D d ≠ 0) : d ∉ P :=
  fun hm => h0 (hD.apply_of_mem hd hm)

include h hd hD in
/-- No region is pinched at the upper corners of a crossing of the first arc or of its ends. -/
theorem IsStrip.not_pinched_upper : ∀ i ≤ k + 1, D (corner hc o i 1) ≠ 0 →
    faceNext edge (faceNext edge (corner hc o i 1)) ≠ corner hc o i 3 := by
  have hk := h.lt_left
  have hN := h.one_le
  have hL := h.lt_right
  have hinj := faceNext_injective hc.edge_edge
  intro i
  induction i with
  | zero =>
    intro _ h0 e
    have hP := notMem_of_ne_zero hd hD h0
    have e' := hd.nice _ hP
    rw [e, (h.faceNext_rung (Nat.zero_le N)).1, Nat.add_zero, faceNext_corner_zero,
      h.corner_inj (by omega) (by omega)] at e'
    omega
  | succ i ih =>
    intro hi h0 e
    have hP := notMem_of_ne_zero hd hD h0
    have e' := hd.nice _ hP
    rw [e] at e'
    rcases eq_or_lt_of_le (show i ≤ k by omega) with rfl | hik
    · -- the end at the crossing `k + 1`
      have e2 := (h.faceNext_rung h.one_le).2
      have e3 := faceNext_corner_two hc o 0
      rw [Nat.zero_add] at e3
      rw [e2, e3, h.corner_inj (by omega) (by omega)] at e
      omega
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · -- the crossing `1`
      rcases eq_or_lt_of_le hN with rfl | hN2
      · exact absurd ((hd.sat _).1 ((hd.sat _).1 (by rw [e]; exact h.bottom))) hP
      · rw [(h.faceNext_rung h.one_le).1, faceNext_corner_zero,
          h.corner_inj (by omega) (by omega)] at e'
        omega
    -- the region across the arc is pinched one crossing further down
    have hout : (corner hc o (i + 1) 1).1 ∉ outsideArc hc o k :=
      corner_notMem_outsideArc (by omega) (by omega) 1
    have hprev : faceNext edge (corner hc o (i + 1) 3) = corner hc o i 0 :=
      hinj (e'.trans (faceNext_corner_zero hc o i).symm)
    have hedge : edge (corner hc o i 1) = corner hc o (i + 1) 3 := by
      have e1 : edge (corner hc o (i + 1) 3) = corner hc o i 1 := by
        have h1 := congrArg rotate hprev
        rw [rotate_corner, show (0 : ZMod 4) + 1 = 1 from rfl] at h1
        rw [← h1, faceNext]
        exact Prod.ext rfl (sub_add_cancel _ _).symm
      rw [← e1, hc.edge_edge]
    have hnext : faceNext edge (corner hc o i 1) = corner hc o (i + 1) 2 := by
      rw [faceNext, hedge]
      refine Prod.ext rfl ?_
      show (pos hc o (i + 1)).2 + 3 - 1 = (pos hc o (i + 1)).2 + 2
      rw [add_sub_assoc]
      rfl
    have hval : D (corner hc o i 1) = D (corner hc o (i + 1) 1) := by
      have e1 := hD.upper (corner hc o i 1) (by rw [endColour_corner hc o h.colour]; rfl)
      rw [hnext] at e1
      rw [← e1, ← hD.flat _ (by rw [endColour_corner hc o h.colour]; rfl) hout,
        rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl]
    exact ih (by omega) (hval ▸ h0) (by rw [hnext, faceNext_corner_two])

include h hd hD in
/-- No region is pinched at the lower corners of a deleted crossing. -/
theorem IsStrip.not_pinched_lower : ∀ i, 1 ≤ i → i ≤ k → D (corner hc o i 0) ≠ 0 →
    faceNext edge (faceNext edge (corner hc o i 0)) ≠ corner hc o i 2 := by
  have hk := h.lt_left
  have hN := h.one_le
  have hL := h.lt_right
  have hcol := endColour_corner hc o h.colour
  intro i h1
  induction i, h1 using Nat.le_induction with
  | base =>
    intro _ h0 e
    have e' := hd.nice _ (notMem_of_ne_zero hd hD h0)
    rw [e] at e'
    have e1 := faceNext_corner_two hc o 0
    rw [Nat.zero_add] at e1
    rw [e1, (h.faceNext_rung (Nat.zero_le N)).1, Nat.add_zero,
      h.corner_inj (by omega) (by omega)] at e'
    omega
  | succ i hi ih =>
    intro hik h0 e
    rcases eq_or_lt_of_le hik with rfl | hlt
    · rw [faceNext_corner_zero, (h.faceNext_rung h.one_le).2,
        h.corner_inj (by omega) (by omega)] at e
      omega
    have e' := hd.nice _ (notMem_of_ne_zero hd hD h0)
    rw [e, faceNext_corner_two] at e'
    have hlow : faceNext edge (faceNext edge (corner hc o i 0)) = corner hc o i 2 := by
      have e1 := opposite_edge_turn (hc := hc) (corner hc o (i + 1) 2)
      rw [faceNext_corner_two, e', turn_corner, show (0 : ZMod 4) + 2 = 2 from rfl,
        edge_corner_two hc o, ← corner_zero hc o i, east_eq, edge_corner_two hc o, ← corner_zero hc o i,
        turn_corner] at e1
      exact e1
    refine ih (by omega) ?_ hlow
    have hout : (corner hc o (i + 1) 1).1 ∉ outsideArc hc o k :=
      corner_notMem_outsideArc (by omega) (by omega) 1
    have e1 := h.flat_faceNext hd hD (d := corner hc o i 0)
      (fun e => absurd ((h.corner_inj (by omega) (by omega)).1 e).2 (by decide))
      (fun e => by have := ((h.corner_inj (by omega) (by omega)).1 e).1; omega)
    rw [faceNext_corner_zero,
      ← hD.flat _ (by rw [hcol]; rfl) hout, rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl]
      at e1
    rw [← e1]
    have e2 := hD.upper (faceNext edge (corner hc o (i + 1) 0))
      (by rw [endColour_faceNext hc, hcol]; rfl)
    rw [e] at e2
    rw [e2, h.flat_faceNext hd hD
      (fun e => absurd ((h.corner_inj (by omega) (by omega)).1 e).2 (by decide))
      (fun e => by have := ((h.corner_inj (by omega) (by omega)).1 e).1; omega)]
    exact h0

include h in
/-- At an end of the first arc no region off the basepoint is pinched at the lower corners. -/
theorem IsStrip.not_pinched_end (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) {i : ℕ}
    (hi : i = 0 ∨ i = k + 1) (hP : corner hc o i 0 ∉ P) :
    faceNext edge (faceNext edge (corner hc o i 0)) ≠ corner hc o i 2 := by
  have hk := h.lt_left
  have hN := h.one_le
  have hL := h.lt_right
  intro e
  rcases hi with rfl | rfl
  · exact hP ((hsat _).1 ((hsat _).1 (e ▸ h.top)))
  rcases eq_or_lt_of_le hN with rfl | hN2
  · -- the square beyond the first is the basepoint
    refine hP ?_
    have e1 : faceNext edge (corner hc o 1 3) = corner hc o (k + 1) 0 :=
      (h.faceNext_rung le_rfl).1
    rw [← e1, hsat]
    exact h.bottom
  · obtain ⟨-, -, e3, e4⟩ := h.faceNext_square (show 1 + 1 ≤ N by omega)
    rw [e3, e4, h.corner_inj (by omega) (by omega)] at e
    omega

include h in
/-- The crossings next to a deleted one along an arc are on the first arc or at its ends. -/
theorem IsStrip.exists_edge_index {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k) {u : Fin m × ZMod 4}
    (hu : endColour u = false) (hpt : pt hc o i = u.1) :
    ∃ n ≤ k + 1, pt hc o n = (edge u).1 ∧
      ((n = 0 ∨ n = k + 1) ∨ (1 ≤ n ∧ n ≤ k)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rcases h.lower_cases hu hpt with rfl | rfl
  · refine ⟨j + 1 + 1, by omega, ?_, by omega⟩
    rw [corner_zero, edge_pos hc o]
    rfl
  · refine ⟨j, by omega, ?_, by omega⟩
    rw [edge_corner_two hc o]
    rfl

include h hd hD in
/-- No region is pinched at a crossing of the first arc or at its ends. -/
theorem IsStrip.not_pinched {n : ℕ} (hn : n ≤ k + 1) {x : Fin m × ZMod 4} (hx : pt hc o n = x.1)
    (h0 : D x ≠ 0) (h0' : D (turn x) ≠ 0) :
    faceNext edge (faceNext edge x) ≠ turn x := by
  intro e
  have hback : faceNext edge (faceNext edge (turn x)) = x := by
    have e4 := hd.nice x (notMem_of_ne_zero hd hD h0)
    rwa [e] at e4
  obtain ⟨j, rfl⟩ := exists_corner_eq hx
  rw [turn_corner] at e hback h0'
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · by_cases hmid : 1 ≤ n ∧ n ≤ k
    · exact h.not_pinched_lower hd hD n hmid.1 hmid.2 h0 e
    · exact h.not_pinched_end hd.sat (by omega) (notMem_of_ne_zero hd hD h0) e
  · exact h.not_pinched_upper hd hD n hn h0 e
  · by_cases hmid : 1 ≤ n ∧ n ≤ k
    · exact h.not_pinched_lower hd hD n hmid.1 hmid.2 h0' hback
    · exact h.not_pinched_end hd.sat (by omega) (notMem_of_ne_zero hd hD h0') hback
  · exact h.not_pinched_upper hd hD n hn h0' hback

/-- A corner followed by one at the same crossing is followed by its neighbour. -/
theorem eq_rotate_of_fst_eq (hc : IsDartCode edge circ) {x : Fin m × ZMod 4}
    (e : (faceNext edge x).1 = x.1) : faceNext edge x = rotate x := by
  have hne : (edge x).2 ≠ x.2 := fun e2 => hc.edge_ne x (Prod.ext e e2)
  have hcol := hc.colour_edge x
  simp only [endColour, decide_eq_decide] at hcol
  refine Prod.ext e ?_
  show (edge x).2 - 1 = x.2 + 1
  revert hcol hne
  generalize (edge x).2 = i
  generalize x.2 = j
  revert i j
  decide

/-- Two corners of one colour at one crossing are equal or opposite. -/
theorem eq_or_eq_turn {x y : Fin m × ZMod 4} (e : x.1 = y.1) (hcol : endColour x = endColour y) :
    y = x ∨ y = turn x := by
  obtain ⟨p, i⟩ := x
  obtain ⟨q, j⟩ := y
  obtain rfl : p = q := e
  have key : ∀ i j : ZMod 4, decide (i = 1 ∨ i = 3) = decide (j = 1 ∨ j = 3) →
      j = i ∨ j = i + 2 := by decide
  rcases key i j hcol with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

include h hd hD in
/-- **A region with a deleted crossing, where a flat function is not zero, meets no crossing in
two corners.** -/
theorem IsStrip.injOn_fst_faceOf {u : Fin m × ZMod 4} (hu : u.1 ∉ outsideArc hc o k)
    (h0 : D u ≠ 0) : Set.InjOn Prod.fst (faceOf edge u : Set (Fin m × ZMod 4)) := by
  classical
  have hk := h.lt_left
  have hN := h.one_le
  have hL := h.lt_right
  have hP := notMem_of_ne_zero hd hD h0
  set a := faceNext edge u with hadef
  set b := faceNext edge a with hbdef
  set c := faceNext edge b with hcdef
  have e4 : faceNext edge c = u := hd.nice u hP
  have hmem : ∀ d ∈ (faceOf edge u : Set (Fin m × ZMod 4)), d = u ∨ d = a ∨ d = b ∨ d = c := by
    intro d hd'
    simp only [faceOf, coe_image, Set.mem_image, mem_coe, mem_range] at hd'
    obtain ⟨n, -, rfl⟩ := hd'
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with e | e | e | e <;> rw [e]
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)),
        Or.inl e4]
  by_cases hsq : ∃ x, (x = u ∨ x = a ∨ x = b ∨ x = c) ∧
      (x = corner hc o 1 2 ∨ x = corner hc o k 0)
  · -- the first square of the strip
    have e1 := faceNext_corner_two hc o 0
    rw [Nat.zero_add] at e1
    have e2 : faceNext edge (corner hc o 0 3) = corner hc o k 0 :=
      (h.faceNext_rung (Nat.zero_le N)).1
    have e3 := faceNext_corner_zero hc o k
    have e5 := (h.faceNext_rung h.one_le).2
    have hinj := faceNext_injective hc.edge_edge
    have hstep : ∀ d, (faceNext edge d = corner hc o 1 2 ∨ faceNext edge d = corner hc o 0 3 ∨
        faceNext edge d = corner hc o k 0 ∨ faceNext edge d = corner hc o (k + 1) 1) →
        (d = corner hc o 1 2 ∨ d = corner hc o 0 3 ∨ d = corner hc o k 0 ∨
          d = corner hc o (k + 1) 1) := by
      rintro d (e | e | e | e)
      exacts [.inr (.inr (.inr (hinj (e.trans e5.symm)))), .inl (hinj (e.trans e1.symm)),
        .inr (.inl (hinj (e.trans e2.symm))), .inr (.inr (.inl (hinj (e.trans e3.symm))))]
    obtain ⟨x, hx, hxs⟩ := hsq
    have hxs' : x = corner hc o 1 2 ∨ x = corner hc o 0 3 ∨ x = corner hc o k 0 ∨
        x = corner hc o (k + 1) 1 := hxs.elim .inl (fun e => .inr (.inr (.inl e)))
    have hu4 : u = corner hc o 1 2 ∨ u = corner hc o 0 3 ∨ u = corner hc o k 0 ∨
        u = corner hc o (k + 1) 1 := by
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hxs', hstep _ hxs', hstep _ (hstep _ hxs'), hstep _ (hstep _ (hstep _ hxs'))]
    have hpts : ∀ d ∈ (faceOf edge u : Set (Fin m × ZMod 4)),
        d = corner hc o 1 2 ∨ d = corner hc o 0 3 ∨ d = corner hc o k 0 ∨
          d = corner hc o (k + 1) 1 := by
      intro d hd'
      rcases hmem d hd' with rfl | rfl | rfl | rfl <;> rcases hu4 with e | e | e | e <;>
        simp [hadef, hbdef, hcdef, e, e1, e2, e3, e5]
    intro x hx y hy exy
    rcases hpts x hx with rfl | rfl | rfl | rfl <;> rcases hpts y hy with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd (h.pt_inj _ _ (by omega) (by omega) exy) (by omega)
  rw [not_exists] at hsq
  have hconst : ∀ x, (x = u ∨ x = a ∨ x = b ∨ x = c) → D (faceNext edge x) = D x :=
    fun x hx => h.flat_faceNext hd hD (fun e => hsq x ⟨hx, Or.inl e⟩)
      (fun e => hsq x ⟨hx, Or.inr e⟩)
  have hDa : D a = D u := hconst u (Or.inl rfl)
  have hDb : D b = D u := (hconst a (Or.inr (Or.inl rfl))).trans hDa
  have hDc : D c = D u := (hconst b (Or.inr (Or.inr (Or.inl rfl)))).trans hDb
  -- neighbouring corners
  have hua : u.1 ≠ a.1 := fun e => hd.fst_edge_ne hu e.symm
  have hedge_c : edge c = rotate u := by
    refine Eq.trans ?_ (congrArg rotate e4)
    show edge c = ((edge c).1, (edge c).2 - 1 + 1)
    rw [sub_add_cancel]
  have hedge_u : edge (rotate u) = c := by rw [← hedge_c, hc.edge_edge]
  have huc : u.1 ≠ c.1 := fun e => hd.fst_edge_ne (u := rotate u) hu (by rw [hedge_u]; exact e.symm)
  have hab : a.1 ≠ b.1 := by
    intro e
    have eb : b = rotate a := eq_rotate_of_fst_eq hc e.symm
    have e1 : edge b = u := by
      rw [eb]
      exact facePrev_faceNext hc u
    exact huc ((congrArg Prod.fst e1).symm)
  have hbc : b.1 ≠ c.1 := by
    intro e
    have ec : c = rotate b := eq_rotate_of_fst_eq hc e.symm
    have e1 : edge c = a := by
      rw [ec]
      exact facePrev_faceNext hc a
    exact hua (congrArg Prod.fst (hedge_c.symm.trans e1) :)
  -- opposite corners
  have hcol_a : endColour a = !endColour u := endColour_faceNext hc u
  have hcol_b : endColour b = endColour u := by
    rw [hbdef, endColour_faceNext hc, hcol_a, Bool.not_not]
  have hcol_c : endColour c = !endColour u := by rw [hcdef, endColour_faceNext hc, hcol_b]
  obtain ⟨i, h1, hi, hpt⟩ := not_mem_outsideArc hu
  have hub : u.1 = b.1 → u = b := by
    intro e
    rcases eq_or_eq_turn e hcol_b.symm with e' | e'
    · exact e'.symm
    · exact absurd e' (h.not_pinched hd hD (by omega) hpt h0 (e' ▸ hDb ▸ h0))
  have hac : a.1 = c.1 → a = c := by
    intro e
    rcases eq_or_eq_turn e (hcol_a.trans hcol_c.symm) with e' | e'
    · exact e'.symm
    obtain ⟨n, hn, hpn⟩ : ∃ n ≤ k + 1, pt hc o n = a.1 := by
      cases hcolu : endColour u
      · obtain ⟨n, hn, hpn, -⟩ := h.exists_edge_index h1 hi hcolu hpt
        exact ⟨n, hn, hpn⟩
      · obtain ⟨n, hn, hpn, -⟩ := h.exists_edge_index h1 hi (u := rotate u)
          (by rw [endColour_rotate, hcolu]; rfl) hpt
        exact ⟨n, hn, by rw [hpn, hedge_u, e]⟩
    exact absurd e' (h.not_pinched hd hD hn hpn (hDa ▸ h0) (e' ▸ hDc ▸ h0))
  intro x hx y hy exy
  rcases hmem x hx with rfl | rfl | rfl | rfl <;> rcases hmem y hy with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd exy hua | exact absurd exy.symm hua
      | exact absurd exy huc | exact absurd exy.symm huc
      | exact absurd exy hab | exact absurd exy.symm hab
      | exact absurd exy hbc | exact absurd exy.symm hbc
      | exact hub exy | exact (hub exy.symm).symm
      | exact hac exy | exact (hac exy.symm).symm

include h hd hD in
/-- **The regions on the two sides of a deleted lower arc differ.** -/
theorem IsStrip.edge_notMem_faceOf {w : Fin m × ZMod 4} (hcol : endColour w = false)
    (hw : w.1 ∉ outsideArc hc o k) (h0 : D w ≠ 0) : edge w ∉ faceOf edge w := by
  intro hmem
  have hinj := h.injOn_fst_faceOf hd hD hw h0
  have hnext : faceNext edge w ∈ (faceOf edge w : Set (Fin m × ZMod 4)) :=
    (mem_faceOf_iff hc.edge_edge).2 ⟨1, rfl⟩
  have e : edge w = faceNext edge w := hinj hmem hnext rfl
  have hcf := endColour_faceNext hc w
  rw [← e, hc.colour_edge, hcol] at hcf
  exact absurd hcf (by decide)

end FloerAnalysis.Gadget
