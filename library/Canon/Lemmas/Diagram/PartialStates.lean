/-
Diagrams with at most two crossings left after smoothing the others.
-/
import Canon.Lemmas.Diagram.CrossingDependency
import Canon.Lemmas.Diagram.FaceExtension.Basic
import Canon.Lemmas.Diagram.TreeState

/-!
# States on all crossings but one or two

Smoothing a crossing as a state prescribes keeps the circles of the state and the behaviour of the
other crossings.  So a diagram with no crossing left has as many loops as circles, a crossing left
alone is a curl, and two interleaved splits left on one circle bound a bigon whose two ends are
under and over.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `Diagram.PD.card_circle_resolve`, `Diagram.PD.isSelfMeet_resolve_iff`: smoothing as prescribed.
* `Diagram.PD.loops_eq_card_circle_of_numCrossings_eq_zero`.
* `Diagram.PD.addsCurl_of_monogon`: a monogon is a curl on the smoothing with one circle there.
* `Diagram.PD.exists_bigon_of_interleaved`: two interleaved splits.
-/

namespace Diagram

namespace PD

/-! ### Smoothing as a state prescribes -/

/-- Smoothing a crossing as a state prescribes keeps the number of circles. -/
theorem card_circle_resolve (D : PD) (s : D.State) (c : D.Crossing) :
    Fintype.card ((D.resolve c (s c)).Circle fun j => s (skip c j)) =
      Fintype.card (D.Circle s) :=
  Fintype.card_of_bijective
    ⟨KhovanovB.resolveCircle_injective rfl, KhovanovB.resolveCircle_surjective rfl⟩

/-- Smoothing a crossing as a state prescribes keeps the behaviour of the other crossings. -/
theorem isSelfMeet_resolve_iff (D : PD) (s : D.State) (c : D.Crossing)
    (j : (D.resolve c (s c)).Crossing) :
    (D.resolve c (s c)).IsSelfMeet (fun k => s (skip c k)) j ↔ D.IsSelfMeet s (skip c j) := by
  unfold IsSelfMeet
  rw [← (KhovanovB.resolveCircle_injective (D := D) (c := c) (e := s c) (s := s) rfl).eq_iff,
    KhovanovB.resolveCircle_dartCircle rfl, KhovanovB.resolveCircle_dartCircle rfl]
  exact Iff.rfl

/-- Changing a remaining crossing commutes with forgetting the smoothed one. -/
theorem toggle_comp_skip (D : PD) (s : D.State) (c : D.Crossing) (b : Bool)
    (j : (D.resolve c b).Crossing) :
    toggle (D := D.resolve c b) (fun k => s (skip c k)) j =
      fun k => toggle s (skip c j) (skip c k) := funext fun k => by
  by_cases h : k = j
  · subst h
    rw [toggle_self, toggle_self]
  · rw [toggle_of_ne _ h, toggle_of_ne _ ((skip_injective c).ne h)]

/-! ### No crossing, one crossing -/

/-- A diagram without crossings has as many loops as a state has circles. -/
theorem loops_eq_card_circle_of_numCrossings_eq_zero {D : PD} (hD : D.numCrossings = 0)
    (s : D.State) : D.loops = Fintype.card (D.Circle s) := by
  rw [← Fintype.card_fin D.loops]
  refine Fintype.card_of_bijective ⟨D.loopCircle_injective s, fun C => ?_⟩
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact (Fin.cast hD d.1).elim0
  · exact ⟨l, rfl⟩

/-- An arc from a crossing to itself joins neighbouring darts. -/
theorem eq_add_one_or_sub_one_of_edge_eq (D : PD) {c : D.Crossing} {i j : ZMod 4}
    (h : D.edge (c, i) = (c, j)) : j = i + 1 ∨ j = i - 1 := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  have alt : ∀ k, χ (c, k + 1) = !χ (c, k) := fun k => by
    have := h1 (D.edge (c, k))
    rwa [D.edge_edge, h2] at this
  have hij : χ (c, j) = !χ (c, i) := by rw [← h, h2]
  rcases (by decide : ∀ i j : ZMod 4,
    j = i ∨ j = i + 1 + 1 ∨ j = i + 1 ∨ j = i - 1) i j with e | e | e | e
  · exact absurd (h.trans (by rw [e])) (D.edge_ne (c, i))
  · rw [e, alt, alt, Bool.not_not] at hij
    exact absurd hij (by simp)
  exacts [Or.inl e, Or.inr e]

/-- An arc from a crossing to itself bounds a monogon. -/
theorem exists_monogon (D : PD) {c : D.Crossing} {i j : ZMod 4} (h : D.edge (c, i) = (c, j)) :
    ∃ d : D.Dart, d.1 = c ∧ D.edge d = D.rot d := by
  rcases D.eq_add_one_or_sub_one_of_edge_eq h with e | e <;> subst e
  · exact ⟨(c, i), rfl, h⟩
  · refine ⟨(c, i - 1), rfl, ?_⟩
    show D.edge (c, i - 1) = (c, i - 1 + 1)
    rw [← h, D.edge_edge, sub_add_cancel]

/-- A set of darts that arcs and smoothing arcs do not leave and that contains one pair of
neighbouring darts of a crossing, and no other dart of it, separates its circles. -/
theorem not_isSelfMeet_of_closed (D : PD) {s : D.State} {c : D.Crossing} {i : ZMod 4}
    (S : Finset D.Dart) (he : ∀ d ∈ S, D.edge d ∈ S) (hs : ∀ d ∈ S, D.smooth s d ∈ S)
    (hc : ∀ j, (c, j) ∈ S ↔ j = i ∨ j = i + 1) : ¬ D.IsSelfMeet s c := fun h => by
  have := D.eq_of_dartCircle_eq s (fun d => d ∈ S)
    (fun d => propext ⟨fun hd => by simpa only [D.edge_edge] using he _ hd, he d⟩)
    (fun d => propext ⟨fun hd => by simpa only [D.smooth_involutive s d] using hs _ hd, hs d⟩) h
  rw [eq_iff_iff, hc, hc] at this
  exact (by decide : ∀ i : ZMod 4,
    ¬((0 = i ∨ (0 : ZMod 4) = i + 1) ↔ (2 = i ∨ (2 : ZMod 4) = i + 1))) i this

/-- A smoothing turns forward at a dart that lies over as the state says. -/
theorem smooth_eq_rot_of_isOver (D : PD) {s : D.State} {c : D.Crossing} {i : ZMod 4}
    (h : D.isOver (c, i) = s c) :
    D.smooth s (c, i) = (c, i + 1) ∧ D.smooth s (c, i + 1) = (c, i) := by
  have e : D.smooth s (c, i) = (c, i + 1) := if_pos h
  exact ⟨e, by rw [← e, D.smooth_involutive s]⟩

/-- **A monogon decides the behaviour of its crossing.** -/
theorem isSelfMeet_iff_of_monogon (D : PD) {d : D.Dart} (hd : D.edge d = D.rot d) (s : D.State) :
    D.IsSelfMeet s d.1 ↔ s d.1 ≠ D.isOver d := by
  obtain ⟨c, i⟩ := d
  change D.edge (c, i) = (c, i + 1) at hd
  show D.IsSelfMeet s c ↔ s c ≠ D.isOver (c, i)
  have key : ∀ t : D.State, D.isOver (c, i) = t c → ¬ D.IsSelfMeet t c := fun t ht => by
    have hsm := D.smooth_eq_rot_of_isOver ht
    refine D.not_isSelfMeet_of_closed (i := i) {(c, i), (c, i + 1)} (fun d h => ?_) (fun d h => ?_)
      fun j => by simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl
      · exact Or.inr hd
      · exact Or.inl (by rw [← hd, D.edge_edge])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl
      exacts [Or.inr hsm.1, Or.inl hsm.2]
  refine ⟨fun h e => key s e.symm h, fun h => by_contra fun hn => ?_⟩
  refine key (toggle s c) ?_ ((isSelfMeet_toggle_self s c).2 hn)
  rw [toggle_self]
  revert h
  cases s c <;> cases D.isOver (c, i) <;> simp

/-- **A monogon is a curl** on the smoothing in which its crossing meets one circle. -/
theorem addsCurl_of_monogon (D : PD) {d : D.Dart} (hd : D.edge d = D.rot d) {t : D.State}
    (hm : D.IsSelfMeet t d.1) : AddsCurl (t d.1) (D.resolve d.1 (t d.1)) D := by
  have ht : t d.1 = !D.isOver d := by
    have := (D.isSelfMeet_iff_of_monogon hd t).1 hm
    revert this
    cases t d.1 <;> cases D.isOver d <;> simp
  refine ⟨d, hd, by rw [ht, Bool.not_not], _, _, D.erasesVia_resolve_of_curl hd ?_⟩
  rw [ht, Bool.not_not]

/-- One of the two states at a crossing has one circle there, and then fewer circles. -/
theorem exists_isSelfMeet_min (D : PD) (s : D.State) (c : D.Crossing) :
    ∃ t : D.State, D.IsSelfMeet t c ∧ Fintype.card (D.Circle t) =
      min (Fintype.card (D.Circle s)) (Fintype.card (D.Circle (toggle s c))) := by
  rcases card_circle_toggle s c with ⟨h, e⟩ | ⟨h, e⟩
  · exact ⟨s, h, by omega⟩
  · exact ⟨toggle s c, (isSelfMeet_toggle_self s c).2 h, by omega⟩

/-! ### Two crossings -/

/-- An arc of a crossing whose behaviour varies ends at another crossing. -/
theorem Varies.edge_fst_ne {D : PD} {c : D.Crossing} (h : D.Varies c) (i : ZMod 4) :
    (D.edge (c, i)).1 ≠ c := fun e => by
  obtain ⟨d, rfl, hd⟩ := D.exists_monogon (j := (D.edge (c, i)).2) (Prod.ext e rfl)
  obtain ⟨s, t, hst, hs, ht⟩ := h
  rw [D.isSelfMeet_iff_of_monogon hd, hst] at hs
  exact ht ((D.isSelfMeet_iff_of_monogon hd t).2 hs)

/-- **The four arcs between two crossings reverse the cyclic order.** -/
theorem exists_reflection (D : PD) {c g : D.Crossing} (hcg : c ≠ g)
    (h : ∀ i, (D.edge (c, i)).1 = g) : ∃ k : ZMod 4, ∀ i, D.edge (c, i) = (g, k - i) := by
  let φ : ZMod 4 → ZMod 4 := fun i => (D.edge (c, i)).2
  have hφ : ∀ i, D.edge (c, i) = (g, φ i) := fun i => Prod.ext (h i) rfl
  have hinj : Function.Injective φ := fun a b e => by
    have : D.edge (c, a) = D.edge (c, b) := (hφ a).trans (e ▸ (hφ b).symm)
    exact congrArg Prod.snd (by simpa only [D.edge_edge] using congrArg D.edge this)
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  have alt : ∀ e k, χ (e, k + 1) = !χ (e, k) := fun e k => by
    have := h1 (D.edge (e, k))
    rwa [D.edge_edge, h2] at this
  have hstep : ∀ i, φ (i + 1) = φ i + 1 ∨ φ (i + 1) = φ i - 1 := fun i => by
    have hne : χ (g, φ (i + 1)) = !χ (g, φ i) := by rw [← hφ, ← hφ, h2, h2, alt]
    rcases (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 + 1 ∨ b = a + 1 ∨ b = a - 1)
      (φ i) (φ (i + 1)) with e | e | e | e
    · rw [e] at hne; exact absurd hne (by simp)
    · rw [e, alt, alt, Bool.not_not] at hne; exact absurd hne (by simp)
    exacts [Or.inl e, Or.inr e]
  have hne2 : ∀ i, φ (i + 1 + 1) ≠ φ i := fun i e =>
    (by decide : ∀ j : ZMod 4, j + 1 + 1 ≠ j) i (hinj e)
  -- two steps in a row go the same way
  have hall2 : (∀ i, φ i = φ 0 + i) ∨ ∀ i, φ i = φ 0 - i := by
    have key : ∀ a b c : ZMod 4, (b = a + 1 ∨ b = a - 1) → (c = b + 1 ∨ c = b - 1) → c ≠ a →
        (b = a + 1 ∧ c = a + 2) ∨ (b = a - 1 ∧ c = a - 2) := by decide
    have s0 := hstep 0
    have s1 := hstep 1
    have s2 := hstep 2
    have n0 := hne2 0
    have n1 := hne2 1
    rw [zero_add] at s0 n0
    rw [show (1 : ZMod 4) + 1 = 2 by decide] at s1 n0 n1
    rw [show (2 : ZMod 4) + 1 = 3 by decide] at s2 n1
    rcases key _ _ _ s0 s1 n0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e3 : φ 3 = φ 0 + 3 := by
        rcases key _ _ _ s1 s2 n1 with ⟨-, e⟩ | ⟨f, -⟩
        · rw [e, e1]; ring
        · rw [e1, e2, add_sub_cancel_right] at f
          exact absurd f ((by decide : ∀ a : ZMod 4, a + 2 ≠ a) _)
      refine Or.inl fun i => ?_
      rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
        rfl | rfl | rfl | rfl
      exacts [(add_zero _).symm, e1, e2, e3]
    · have e3 : φ 3 = φ 0 - 3 := by
        rcases key _ _ _ s1 s2 n1 with ⟨f, -⟩ | ⟨-, e⟩
        · rw [e1, e2, sub_add_cancel] at f
          exact absurd f ((by decide : ∀ a : ZMod 4, a - 2 ≠ a) _)
        · rw [e, e1]; ring
      refine Or.inr fun i => ?_
      rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
        rfl | rfl | rfl | rfl
      exacts [(sub_zero _).symm, e1, e2, e3]
  rcases hall2 with hall | hall
  · -- a translation: two faces with four sides, which is not planar
    exfalso
    let w : ZMod 4 → ℤ := fun j => if j = 0 then 1 else if j = 2 then -1 else 0
    let z : D.Dart → ℤ := fun d =>
      if d.1 = c then w d.2 else if d.1 = g then -w (d.2 - φ 0) else 0
    have zc : ∀ i, z (c, i) = w i := fun i => if_pos rfl
    have zg : ∀ i, z (g, i) = -w (i - φ 0) := fun i => (if_neg hcg.symm).trans (if_pos rfl)
    have hg : ∀ i, D.edge (g, i) = (c, i - φ 0) := fun i => by
      have := hφ (i - φ 0)
      rw [hall (i - φ 0), add_sub_cancel] at this
      rw [← this, D.edge_edge]
    obtain ⟨P, p1, p2⟩ := D.isPlanar.exists_flow_potential z
      (fun d => by
        obtain ⟨e, i⟩ := d
        by_cases hc : e = c
        · subst hc
          rw [hφ, zg, zc, hall, add_sub_cancel_left]
        by_cases hg' : e = g
        · subst hg'
          rw [hg, zg, zc, neg_neg]
        · have hz : z (e, i) = 0 := (if_neg hc).trans (if_neg hg')
          have hz' : z (D.edge (e, i)) = 0 := by
            refine (if_neg fun e1 => ?_).trans (if_neg fun e1 => ?_)
            · refine hg' ?_
              have := D.edge_edge (e, i)
              rw [show D.edge (e, i) = (c, (D.edge (e, i)).2) from Prod.ext e1 rfl, hφ] at this
              exact (congrArg Prod.fst this).symm
            · refine hc ?_
              have := D.edge_edge (e, i)
              rw [show D.edge (e, i) = (g, (D.edge (e, i)).2) from Prod.ext e1 rfl, hg] at this
              exact (congrArg Prod.fst this).symm
          rw [hz, hz', neg_zero])
      (fun e => by
        by_cases hc : e = c
        · subst hc
          simp only [zc]
          decide
        by_cases hg' : e = g
        · subst hg'
          simp only [zg]
          generalize φ 0 = k
          revert k
          decide
        · exact Finset.sum_eq_zero fun i _ => (if_neg hc).trans (if_neg hg'))
    have a0 := p1 (c, 0)
    have a1 := p1 (g, φ 0 + 1)
    have b0 := p1 (g, φ 0)
    have b1 := p1 (c, 1)
    rw [hφ, hall, add_zero] at a0
    rw [hg] at a1 b0
    rw [hφ, hall] at b1
    have c0 := p2 (c, 0)
    have c2 := p2 (c, 2)
    rw [zc, hφ, hall, add_zero] at c0
    rw [zc, hφ, hall] at c2
    simp only [rot, sub_self, add_sub_cancel_left, add_assoc] at a0 a1 b0 b1
    rw [show (1 : ZMod 4) + 1 = 2 by decide] at a1 b1
    rw [show (0 : ZMod 4) + 1 = 1 by decide] at b0
    have w0 : w 0 = 1 := rfl
    have w2 : w 2 = -1 := rfl
    rw [w0] at c0
    rw [w2] at c2
    push_cast at c0 c2
    linarith
  · exact ⟨φ 0, fun i => (hφ i).trans (by rw [hall i])⟩

/-- **Two interleaved splits bound a bigon.**  When a diagram has two crossings with the
`0`-smoothing in `s`, one circle of `s` meets the first and a change at the second separates its
two darts, four arcs join the crossings in reversed order, the bigon at one of them is under at
the first crossing and over at the second, and `s` has one circle besides the loops. -/
theorem exists_bigon_of_interleaved {D : PD} (hD : D.numCrossings = 2) {c g : D.Crossing}
    (hcg : c ≠ g) {s : D.State} (hsc : s c = false) (hsg : s g = false) (hc : D.IsSelfMeet s c)
    (hcg' : ¬ D.IsSelfMeet (toggle s g) c) :
    ∃ k i : ZMod 4, (∀ j, D.edge (c, j) = (g, k - j)) ∧ D.isOver (c, i) = false ∧
      D.isOver (g, k - i - 1) = true ∧ Fintype.card (D.Circle s) = D.loops + 1 := by
  have hdep : D.Dependent c g := ⟨hcg, s, fun h => hcg' (h.2 hc)⟩
  have hall : ∀ k : D.Crossing, k = c ∨ k = g := fun k => by
    by_contra hk
    push Not at hk
    have h1 := Fin.val_ne_of_ne hk.1
    have h2 := Fin.val_ne_of_ne hk.2
    have h3 := Fin.val_ne_of_ne hcg
    omega
  obtain ⟨k, hk⟩ := D.exists_reflection hcg fun i =>
    (hall _).resolve_left (hdep.varies.edge_fst_ne i)
  have hk' : ∀ i, D.edge (g, i) = (c, k - i) := fun i => by
    have := hk (k - i)
    rw [sub_sub_cancel] at this
    rw [← this, D.edge_edge]
  obtain ⟨i, hi⟩ : ∃ i : ZMod 4, D.isOver (c, i) = false := by
    rcases h0 : D.isOver (c, 0) with _ | _
    · exact ⟨0, h0⟩
    · exact ⟨0 + 1, by rw [D.isOver_rot, h0, Bool.not_true]⟩
  -- the strand below at `c` is the strand above at the other end of the bigon
  have hb : D.isOver (g, k - i - 1) = true := by
    by_contra hn
    rw [Bool.not_eq_true] at hn
    have hc' := D.smooth_eq_rot_of_isOver (s := s) (hi.trans hsc.symm)
    have hg' := D.smooth_eq_rot_of_isOver (s := s) (hn.trans hsg.symm)
    rw [sub_add_cancel] at hg'
    refine D.not_isSelfMeet_of_closed (i := i)
      {(c, i), (c, i + 1), (g, k - i - 1), (g, k - i)} (fun d h => ?_) (fun d h => ?_)
      (fun j => by simp [hcg]) hc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (hk i)))
      · exact Or.inr (Or.inr (Or.inl ((hk _).trans (by rw [← sub_sub]))))
      · exact Or.inr (Or.inl ((hk' _).trans (by rw [sub_sub, sub_sub_cancel])))
      · exact Or.inl ((hk' _).trans (by rw [sub_sub_cancel]))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      exacts [Or.inr (Or.inl hc'.1), Or.inl hc'.2, Or.inr (Or.inr (Or.inr hg'.1)),
        Or.inr (Or.inr (Or.inl hg'.2))]
  have hcirc : Fintype.card (D.Circle s) = D.loops + 1 := by
    have hone : ∀ d, D.dartCircle s d = D.dartCircle s (c, 0) := by
      rintro ⟨x, j⟩
      have hcc : ∀ j, D.dartCircle s (c, j) = D.dartCircle s (c, 0) := fun j =>
        (D.dartCircle_eq_zero_or_two s c j).elim id fun e => e.trans hc.symm
      rcases hall x with rfl | rfl
      · exact hcc j
      · rw [← D.dartCircle_edge s, hk']
        exact hcc _
    rw [← Fintype.card_fin D.loops, ← Fintype.card_option]
    refine (Fintype.card_of_bijective (f := fun x : Option (Fin D.loops) =>
      x.elim (D.dartCircle s (c, 0)) (D.loopCircle s)) ⟨?_, fun C => ?_⟩).symm
    · rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h (D.dartCircle_ne_loopCircle s _ b)
      · exact absurd h.symm (D.dartCircle_ne_loopCircle s _ a)
      · exact congrArg some (D.loopCircle_injective s h)
    · rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      exacts [⟨none, (hone d).symm⟩, ⟨some l, rfl⟩]
  exact ⟨k, i, hk, hi, hb, hcirc⟩

end PD

end Diagram
