/-
A connected diagram as a face of one whose crossings depend on each other.
-/
import Canon.Lemmas.Diagram.CrossingDependency
import Canon.Lemmas.Diagram.FaceExtension.Exists

/-!
# Extensions with dependent crossings

A diagram in one piece is a face of one in which every crossing varies and any two crossings are
joined by a chain of dependent ones.  A crossing that does not vary gets one more crossing in a
corner that a state separates, on which it then depends; two crossings at the ends of an arc get
one more crossing across a face next to the arc, on which both depend, unless they depend on each
other already.  On the Tait graph this makes the diagram two-connected.

## Main results

* `Diagram.PD.exists_face_varies`: every crossing varies.
* `Diagram.PD.exists_face_dependent`: the crossings are connected by dependence.
* `Diagram.PD.exists_faceExtension_dependent`: the extension of a diagram with a marked arc.
-/

namespace Diagram

namespace PD

/-! ### Dependence along faces and pinches -/

section Face

variable {D E : PD} (f : FaceMap D E)

/-- A crossing meets one circle in the face exactly when it does in the larger diagram. -/
theorem isSelfMeet_ext (s : D.State) (c : D.Crossing) :
    E.IsSelfMeet (f.ext s) (f.cr c) ↔ D.IsSelfMeet s c :=
  f.sep s (Sum.inl (c, 0)) (Sum.inl (c, 2))

/-- The extension commutes with changes at the crossings of the face. -/
theorem toggle_ext (s : D.State) (c : D.Crossing) :
    toggle (f.ext s) (f.cr c) = f.ext (toggle s c) := by
  rw [toggle, toggle, f.ext_update, f.ext_cr]

/-- A face keeps varying crossings varying. -/
theorem Varies.map {c : D.Crossing} (h : D.Varies c) : E.Varies (f.cr c) := by
  obtain ⟨s, t, hst, hs, ht⟩ := h
  exact ⟨f.ext s, f.ext t, by rw [f.ext_cr, f.ext_cr, hst], (isSelfMeet_ext f s c).2 hs,
    mt (isSelfMeet_ext f t c).1 ht⟩

/-- A face keeps dependent crossings dependent. -/
theorem Dependent.map {c g : D.Crossing} (h : D.Dependent c g) :
    E.Dependent (f.cr c) (f.cr g) := by
  obtain ⟨hne, s, hs⟩ := h
  refine ⟨f.cr_injective.ne hne, f.ext s, fun h => hs ?_⟩
  rwa [toggle_ext, isSelfMeet_ext, isSelfMeet_ext] at h

/-- A face keeps crossings connected by dependence connected. -/
theorem eqvGen_dependent_map {c g : D.Crossing} (h : Relation.EqvGen D.Dependent c g) :
    Relation.EqvGen E.Dependent (f.cr c) (f.cr g) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (h.map f)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b e _ _ ih ih' => exact ih.trans _ _ _ ih'

end Face

/-- The arcs at the darts `0` and `2` of two crossings lie on the same two circles: the two
crossings depend on each other. -/
theorem dependent_of_same_pair {D : PD} {c g : D.Crossing} (hne : c ≠ g) {s : D.State}
    (hc : ¬ D.IsSelfMeet s c)
    (h : (D.dartCircle s (g, 0) = D.dartCircle s (c, 0) ∧
        D.dartCircle s (g, 2) = D.dartCircle s (c, 2)) ∨
      (D.dartCircle s (g, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle s (g, 2) = D.dartCircle s (c, 0))) :
    D.Dependent c g := by
  have hg : ¬ D.IsSelfMeet s g := fun hg => hc <| by
    rcases h with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · exact h0.symm.trans (hg.trans h2)
    · exact h2.symm.trans (hg.symm.trans h0)
  refine ⟨hne, s, fun hiff => hc (hiff.1 ((dartCircle_toggle_eq_iff hg _ _).2 (Or.inr ?_)))⟩
  rcases h with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact ⟨Or.inl h0.symm, Or.inr h2.symm⟩
  · exact ⟨Or.inr h2.symm, Or.inl h0.symm⟩

/-- Two darts of a crossing that its smoothing does not join lie on its two circles. -/
theorem dartCircle_split_pair (D : PD) (s : D.State) {c : D.Crossing} {i j : ZMod 4}
    (hij : i ≠ j) (hs : D.smooth s (c, i) ≠ (c, j)) :
    (D.dartCircle s (c, i) = D.dartCircle s (c, 0) ∧
        D.dartCircle s (c, j) = D.dartCircle s (c, 2)) ∨
      (D.dartCircle s (c, i) = D.dartCircle s (c, 2) ∧
        D.dartCircle s (c, j) = D.dartCircle s (c, 0)) := by
  obtain ⟨w, hw⟩ : ∃ w : Bool, ∀ k : ZMod 4, D.smooth s (c, k) =
      (c, if (decide (k = 1 ∨ k = 3) == w) = true then k + 1 else k - 1) := by
    refine ⟨D.oddOver c == s c, fun k => ?_⟩
    rw [smooth_apply]
    cases decide (k = 1 ∨ k = 3) <;> cases D.oddOver c <;> cases s c <;> rfl
  have hpair : ∀ (w : Bool) (k : ZMod 4),
      (k = 0 ∨ k = if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == w) = true
          then 0 + 1 else 0 - 1) ∨
        (k = 2 ∨ k = if (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == w) = true
          then 2 + 1 else 2 - 1) := by decide
  have huniq : ∀ (w : Bool) (l i j : ZMod 4),
      (i = l ∨ i = if (decide (l = 1 ∨ l = 3) == w) = true then l + 1 else l - 1) →
      (j = l ∨ j = if (decide (l = 1 ∨ l = 3) == w) = true then l + 1 else l - 1) →
      i = j ∨ j = if (decide (i = 1 ∨ i = 3) == w) = true then i + 1 else i - 1 := by decide
  have on : ∀ {k l : ZMod 4},
      (k = l ∨ k = if (decide (l = 1 ∨ l = 3) == w) = true then l + 1 else l - 1) →
        D.dartCircle s (c, k) = D.dartCircle s (c, l) := by
    rintro k l (rfl | rfl)
    · rfl
    · rw [← hw l]
      exact D.dartCircle_smooth s (c, l)
  have apart : ∀ l : ZMod 4,
      (i = l ∨ i = if (decide (l = 1 ∨ l = 3) == w) = true then l + 1 else l - 1) →
      ¬(j = l ∨ j = if (decide (l = 1 ∨ l = 3) == w) = true then l + 1 else l - 1) :=
    fun l hi hj => (huniq w l i j hi hj).elim hij fun e => hs (by rw [hw, ← e])
  rcases hpair w i with hi | hi <;> rcases hpair w j with hj | hj
  · exact absurd hj (apart 0 hi)
  · exact Or.inl ⟨on hi, on hj⟩
  · exact Or.inr ⟨on hi, on hj⟩
  · exact absurd hj (apart 2 hi)

variable {D : PD} {x y : D.Dart} {hp : IsPlanarPairing (insEdge D.edge x y)}

/-- **A pinch of arcs on the two circles of a crossing** makes it depend on the new crossing. -/
theorem dependent_pinch (hxy : x ≠ y) {c : D.Crossing} {s : D.State}
    (hc : ¬ D.IsSelfMeet s c)
    (h : (D.dartCircle s x = D.dartCircle s (c, 0) ∧ D.dartCircle s y = D.dartCircle s (c, 2)) ∨
      (D.dartCircle s x = D.dartCircle s (c, 2) ∧ D.dartCircle s y = D.dartCircle s (c, 0))) :
    (D.pinch x y hp).Dependent c.castSucc (Fin.last D.numCrossings) := by
  obtain ⟨v0, v1, -, -, -, -, -⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  let t : (D.pinch x y hp).State := extState Fin.castSucc s
  have hmap : ∀ d d' : D.Dart,
      (D.pinch x y hp).dartCircle t (liftDart d) = (D.pinch x y hp).dartCircle t (liftDart d') ↔
        D.dartCircle s d = D.dartCircle s d' :=
    fun d d' => (pinch_circles (hp := hp) hxy s).1 (Sum.inl d) (Sum.inl d')
  have e0 : (D.pinch x y hp).dartCircle t (Fin.last D.numCrossings, 0) =
      (D.pinch x y hp).dartCircle t (liftDart x) := by
    rw [← (D.pinch x y hp).dartCircle_edge t (Fin.last D.numCrossings, 0)]
    exact congrArg _ v0
  have e2 : (D.pinch x y hp).dartCircle t (Fin.last D.numCrossings, 2) =
      (D.pinch x y hp).dartCircle t (liftDart y) := by
    have h12 := (D.pinch x y hp).dartCircle_smooth t (Fin.last D.numCrossings, 1)
    rw [pinch_smooth_last (pinch_ext_last s), show (3 : ZMod 4) - 1 = 2 by decide] at h12
    rw [h12, ← (D.pinch x y hp).dartCircle_edge t (Fin.last D.numCrossings, 1)]
    exact congrArg _ v1
  refine dependent_of_same_pair (Fin.castSucc_ne_last c) (s := t)
    (fun hh => hc ((hmap (c, 0) (c, 2)).1 hh)) ?_
  rcases h with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact Or.inl ⟨e0.trans ((hmap x (c, 0)).2 h0), e2.trans ((hmap y (c, 2)).2 h2)⟩
  · exact Or.inr ⟨e0.trans ((hmap x (c, 2)).2 h0), e2.trans ((hmap y (c, 0)).2 h2)⟩

/-- The crossings of a pinched diagram are those of the diagram and one more. -/
theorem forall_pinch {P : (D.pinch x y hp).Crossing → Prop}
    (h : ∀ c : D.Crossing, P c.castSucc) (hlast : P (Fin.last D.numCrossings)) :
    ∀ k, P k :=
  fun k => Fin.lastCases hlast h k

/-! ### Every crossing varies -/

/-- A crossing is given a corner whose pinch makes it vary. -/
theorem exists_pinch_corner_dependent (D : PD) (c : D.Crossing) :
    ∃ y : D.Dart,
      (D.pinch (D.rot y) y (D.isPlanarPairing_pinch_rot y)).Dependent c.castSucc
        (Fin.last D.numCrossings) := by
  obtain ⟨s, hs⟩ : ∃ s : D.State, ¬ D.IsSelfMeet s c := by
    by_cases h : D.IsSelfMeet (fun _ => false) c
    · exact ⟨toggle (fun _ => false) c, fun h' => (isSelfMeet_toggle_self _ c).1 h' h⟩
    · exact ⟨_, h⟩
  obtain ⟨i, hi⟩ : ∃ i : ZMod 4, D.smooth s (c, i + 1) ≠ (c, i) := by
    by_contra hall
    push Not at hall
    have h1 := D.smooth_involutive s (c, 0 + 1)
    rw [hall 0] at h1
    have h2 := hall 3
    rw [show (3 : ZMod 4) + 1 = 0 by decide, h1] at h2
    exact absurd (congrArg Prod.snd h2) (show (0 + 1 : ZMod 4) ≠ 3 by decide)
  exact ⟨(c, i), dependent_pinch
    (fun h => (by decide : ∀ j : ZMod 4, j + 1 ≠ j) i (congrArg Prod.snd h)) hs
    (D.dartCircle_split_pair s ((by decide : ∀ j : ZMod 4, j + 1 ≠ j) i) hi)⟩

/-- **A diagram in one piece is a face of one in which every crossing varies.** -/
theorem exists_face_varies (D : PD) (hD : ∀ a b, D.Joined a b) :
    ∃ (E : PD) (f : FaceMap D E), E.loops = D.loops ∧ (∀ a b, E.Joined a b) ∧
      (SmoothsTo E D f.cr fun _ => false) ∧ ∀ c, E.Varies c := by
  classical
  suffices key : ∀ (n : ℕ) (D : PD), (∀ a b, D.Joined a b) →
      (Finset.univ.filter fun c => ¬ D.Varies c).card = n →
      ∃ (E : PD) (f : FaceMap D E), E.loops = D.loops ∧ (∀ a b, E.Joined a b) ∧
        (SmoothsTo E D f.cr fun _ => false) ∧ ∀ c, E.Varies c from key _ D hD rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hD hn
    by_cases hall : ∀ c, D.Varies c
    · exact ⟨D, FaceMap.refl D, rfl, hD, SmoothsTo.refl D _, hall⟩
    obtain ⟨c, hc⟩ := not_forall.1 hall
    obtain ⟨y, hy⟩ := D.exists_pinch_corner_dependent c
    have hxy : D.rot y ≠ y := fun h =>
      (by decide : ∀ j : ZMod 4, j + 1 ≠ j) _ (congrArg Prod.snd h)
    set f := pinchFace D (D.rot y) y (D.isPlanarPairing_pinch_rot y) hxy
    have hsub : (Finset.univ.filter fun k => ¬ (D.pinch _ _
        (D.isPlanarPairing_pinch_rot y)).Varies k) ⊆
        ((Finset.univ.filter fun k => ¬ D.Varies k).erase c).map Fin.castSuccEmb := by
      intro k hk
      have hk' := (Finset.mem_filter.1 hk).2
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · refine Finset.mem_map.2 ⟨j, Finset.mem_erase.2 ⟨fun e => hk' ?_,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hj => hk' (hj.map f)⟩⟩, rfl⟩
        rw [e]
        exact hy.varies
      · exact absurd hy.symm.varies hk'
    have hlt : (Finset.univ.filter fun k => ¬ (D.pinch _ _
        (D.isPlanarPairing_pinch_rot y)).Varies k).card < n := by
      refine (Finset.card_le_card hsub).trans_lt ?_
      rw [Finset.card_map, ← hn]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    obtain ⟨E, g, hl, hE, hs, hv⟩ := ih _ hlt _ (joined_pinch_of_joined hxy hD) rfl
    exact ⟨E, f.trans g, hl, hE, hs.trans (D.smoothsTo_pinch _ hxy) fun _ _ => rfl, hv⟩

/-! ### Connected by dependence -/

/-- **Two crossings at the ends of an arc** depend on each other or on one crossing that a pinch
across a face next to the arc adds. -/
theorem exists_pinch_arc (D : PD) (hD : ∀ a b, D.Joined a b) (hv : ∀ c, D.Varies c) (u : D.Dart)
    (hne : u.1 ≠ (D.edge u).1) :
    D.Dependent u.1 (D.edge u).1 ∨
      ∃ (E : PD) (f : FaceMap D E) (k : E.Crossing), E.loops = D.loops ∧
        (∀ a b, E.Joined a b) ∧ (∀ e, e = k ∨ ∃ c, e = f.cr c) ∧
        (SmoothsTo E D f.cr fun _ => false) ∧
        E.Dependent (f.cr u.1) k ∧ E.Dependent (f.cr (D.edge u).1) k := by
  obtain ⟨χ, h1, h2, hu⟩ : ∃ χ : D.Dart → Bool, (∀ d, χ (D.rot (D.edge d)) = χ d) ∧
      (∀ d, χ (D.edge d) = !χ d) ∧ χ u = false := by
    obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
    rcases hu : χ u with _ | _
    · exact ⟨χ, h1, h2, hu⟩
    · refine ⟨fun d => !χ d, fun d => ?_, fun d => ?_, ?_⟩
      · simp only [h1]
      · simp only [h2]
      · simp [hu]
  set σ := D.checkerState χ
  have hsm : ∀ d : D.Dart,
      D.smooth σ d = if χ d = false then (d.1, d.2 + 1) else (d.1, d.2 - 1) := by
    intro d
    show (if D.isOver d = σ d.1 then _ else _) = _
    rw [isOver_eq_xor_checkerboard h1 h2 d]
    show (if (σ d.1 != χ d) = σ d.1 then _ else _) = _
    cases σ d.1 <;> cases χ d <;> rfl
  obtain ⟨e, i⟩ := u
  obtain ⟨g, j, hw⟩ : ∃ g j, D.edge (e, i) = (g, j) := ⟨_, _, rfl⟩
  rw [hw] at hne ⊢
  have hwχ : χ (g, j) = true := by rw [← hw, h2, hu, Bool.not_false]
  have he := (hv e).not_isSelfMeet_checkerState h1 h2
  have hg := (hv g).not_isSelfMeet_checkerState h1 h2
  -- the arcs `a` between the crossings, `b` before it at `e` and `d` after it at `g`
  have sep_e := D.dartCircle_split_pair σ ((by decide : ∀ k : ZMod 4, k ≠ k - 1) i)
    (show D.smooth σ (e, i) ≠ (e, i - 1) by
      rw [hsm, if_pos hu]
      exact fun h => (by decide : ∀ k : ZMod 4, k + 1 ≠ k - 1) i (congrArg Prod.snd h))
  have sep_g := D.dartCircle_split_pair σ ((by decide : ∀ k : ZMod 4, k + 1 ≠ k) j)
    (show D.smooth σ (g, j + 1) ≠ (g, j) by
      intro h
      have h' := D.smooth_involutive σ (g, j + 1)
      rw [h, hsm, if_neg (by simp [hwχ])] at h'
      exact (by decide : ∀ k : ZMod 4, k - 1 ≠ k + 1) j (congrArg Prod.snd h'))
  have ha : D.dartCircle σ (g, j) = D.dartCircle σ (e, i) := by rw [← hw, dartCircle_edge]
  have hab : D.dartCircle σ (e, i) ≠ D.dartCircle σ (e, i - 1) := fun h => he <| by
    rcases sep_e with ⟨x0, x2⟩ | ⟨x2, x0⟩
    · exact x0.symm.trans (h.trans x2)
    · exact x0.symm.trans (h.symm.trans x2)
  have had : D.dartCircle σ (g, j) ≠ D.dartCircle σ (g, j + 1) := fun h => hg <| by
    rcases sep_g with ⟨x0, x2⟩ | ⟨x2, x0⟩
    · exact x0.symm.trans (h.symm.trans x2)
    · exact x0.symm.trans (h.trans x2)
  by_cases hbd : D.dartCircle σ (e, i - 1) = D.dartCircle σ (g, j + 1)
  · refine Or.inl (dependent_of_same_pair hne he ?_)
    rcases sep_e with ⟨x0, x2⟩ | ⟨x2, x0⟩ <;> rcases sep_g with ⟨y0, y2⟩ | ⟨y2, y0⟩
    · exact Or.inr ⟨y0.symm.trans (hbd.symm.trans x2), y2.symm.trans (ha.trans x0)⟩
    · exact Or.inl ⟨y0.symm.trans (ha.trans x0), y2.symm.trans (hbd.symm.trans x2)⟩
    · exact Or.inl ⟨y0.symm.trans (hbd.symm.trans x0), y2.symm.trans (ha.trans x2)⟩
    · exact Or.inr ⟨y0.symm.trans (ha.trans x2), y2.symm.trans (hbd.symm.trans x0)⟩
  have hxy : ((g, j + 1) : D.Dart) ≠ (e, i - 1) := fun h => hne (congrArg Prod.fst h).symm
  have hp : IsPlanarPairing (insEdge D.edge (g, j + 1) (e, i - 1)) :=
    isPlanarPairing_insEdge D.edge_edge D.edge_ne hxy fun z hz hc => by
      obtain ⟨φ, p1, p2⟩ := D.isPlanar.exists_flow_potential z hz hc
      refine ⟨φ, p1, p2, ?_⟩
      have q1 := p1 (e, i)
      rw [hw] at q1
      have q2 := p1 (D.edge (e, i - 1))
      rw [D.edge_edge] at q2
      have q3 : D.rot (e, i - 1) = (e, i) := Prod.ext rfl (sub_add_cancel i 1)
      rw [q3] at q2
      exact q1.trans q2
  refine Or.inr ⟨D.pinch _ _ hp, pinchFace D _ _ hp hxy, Fin.last _, rfl,
    joined_pinch_of_joined hxy hD, forall_pinch (fun c => Or.inr ⟨c, rfl⟩) (Or.inl rfl),
    D.smoothsTo_pinch hp hxy, ?_, ?_⟩
  · -- after a change at `g` the crossing `e` has `b` and `d` on its two circles
    have he' : ¬ D.IsSelfMeet (toggle σ g) e := by
      intro h
      rcases (dartCircle_toggle_eq_iff hg _ _).1 h with h | ⟨h0, h2'⟩
      · exact he h
      · -- the circle of the arc before `e` is neither of the two at `g`
        have hB : D.dartCircle σ (e, i - 1) = D.dartCircle σ (g, 0) ∨
            D.dartCircle σ (e, i - 1) = D.dartCircle σ (g, 2) := by
          rcases sep_e with ⟨-, x2⟩ | ⟨-, x0⟩
          exacts [h2'.imp x2.trans x2.trans, h0.imp x0.trans x0.trans]
        rcases sep_g with ⟨y0, y2⟩ | ⟨y2, y0⟩ <;> rcases hB with hB | hB
        exacts [hbd (hB.trans y0.symm), hab (ha.symm.trans (y2.trans hB.symm)),
          hab (ha.symm.trans (y0.trans hB.symm)), hbd (hB.trans y2.symm)]
    refine dependent_pinch hxy he' ?_
    have hd : D.dartCircle (toggle σ g) (g, j + 1) = D.dartCircle (toggle σ g) (e, i) := by
      refine (dartCircle_toggle_eq_iff hg _ _).2 (Or.inr ?_)
      rcases sep_g with ⟨y0, y2⟩ | ⟨y2, y0⟩
      · exact ⟨Or.inl y0, Or.inr (ha.symm.trans y2)⟩
      · exact ⟨Or.inr y2, Or.inl (ha.symm.trans y0)⟩
    have up : ∀ {p q : D.Dart}, D.dartCircle σ p = D.dartCircle σ q →
        D.dartCircle (toggle σ g) p = D.dartCircle (toggle σ g) q := fun {p q} h =>
      (dartCircle_toggle_eq_iff hg p q).2 (Or.inl h)
    rcases sep_e with ⟨x0, x2⟩ | ⟨x2, x0⟩
    · exact Or.inl ⟨hd.trans (up x0), up x2⟩
    · exact Or.inr ⟨hd.trans (up x2), up x0⟩
  · have hg' : ¬ D.IsSelfMeet (toggle σ e) g := by
      intro h
      rcases (dartCircle_toggle_eq_iff he _ _).1 h with h | ⟨h0, h2'⟩
      · exact hg h
      · -- the circle of the arc after `g` is neither of the two at `e`
        have hB : D.dartCircle σ (g, j + 1) = D.dartCircle σ (e, 0) ∨
            D.dartCircle σ (g, j + 1) = D.dartCircle σ (e, 2) := by
          rcases sep_g with ⟨y0, -⟩ | ⟨y2, -⟩
          exacts [h0.imp y0.trans y0.trans, h2'.imp y2.trans y2.trans]
        rcases sep_e with ⟨x0, x2⟩ | ⟨x2, x0⟩ <;> rcases hB with hB | hB
        exacts [had (ha.trans (x0.trans hB.symm)), hbd (x2.trans hB.symm),
          hbd (x0.trans hB.symm), had (ha.trans (x2.trans hB.symm))]
    refine dependent_pinch hxy hg' ?_
    have hb : D.dartCircle (toggle σ e) (e, i - 1) = D.dartCircle (toggle σ e) (g, j) := by
      refine (dartCircle_toggle_eq_iff he _ _).2 (Or.inr ?_)
      rcases sep_e with ⟨x0, x2⟩ | ⟨x2, x0⟩
      · exact ⟨Or.inr x2, Or.inl (ha.trans x0)⟩
      · exact ⟨Or.inl x0, Or.inr (ha.trans x2)⟩
    have up : ∀ {p q : D.Dart}, D.dartCircle σ p = D.dartCircle σ q →
        D.dartCircle (toggle σ e) p = D.dartCircle (toggle σ e) q := fun {p q} h =>
      (dartCircle_toggle_eq_iff he p q).2 (Or.inl h)
    rcases sep_g with ⟨y0, y2⟩ | ⟨y2, y0⟩
    · exact Or.inl ⟨up y0, hb.trans (up y2)⟩
    · exact Or.inr ⟨up y2, hb.trans (up y0)⟩

/-- **A diagram in one piece is a face of one whose crossings are connected by dependence.** -/
theorem exists_face_dependent (D : PD) (hD : ∀ a b, D.Joined a b) (c₀ : D.Crossing) :
    ∃ (E : PD) (f : FaceMap D E), E.loops = D.loops ∧ (∀ a b, E.Joined a b) ∧
      (SmoothsTo E D f.cr fun _ => false) ∧
      (∀ c, E.Varies c) ∧ ∀ a b : E.Crossing, Relation.EqvGen E.Dependent a b := by
  classical
  obtain ⟨E₀, f₀, hl₀, hE₀, hs₀, hv₀⟩ := D.exists_face_varies hD
  suffices key : ∀ (n : ℕ) (E : PD) (f : FaceMap E₀ E), E.loops = E₀.loops →
      (∀ a b, E.Joined a b) → (∀ c, E.Varies c) →
      (∀ e, ∃ c, Relation.EqvGen E.Dependent (f.cr c) e) →
      (SmoothsTo E E₀ f.cr fun _ => false) →
      (Finset.univ.filter fun c =>
        ¬ Relation.EqvGen E.Dependent (f.cr (f₀.cr c₀)) (f.cr c)).card = n →
      ∃ (E' : PD) (f' : FaceMap E₀ E'), E'.loops = E₀.loops ∧ (∀ a b, E'.Joined a b) ∧
        (SmoothsTo E' E₀ f'.cr fun _ => false) ∧ (∀ c, E'.Varies c) ∧ ∀ a b : E'.Crossing, Relation.EqvGen E'.Dependent a b by
    obtain ⟨E, g, hl, hE, hs, hv, hdep⟩ := key _ E₀ (FaceMap.refl E₀) rfl hE₀ hv₀
      (fun e => ⟨e, Relation.EqvGen.refl _⟩) (SmoothsTo.refl E₀ _) rfl
    exact ⟨E, f₀.trans g, hl.trans hl₀, hE, hs.trans hs₀ fun _ _ => rfl, hv, hdep⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E f hl hE hv hcover hs hn
    set o := f.cr (f₀.cr c₀)
    by_cases hall : ∀ e, Relation.EqvGen E.Dependent o e
    · exact ⟨E, f, hl, hE, hs, hv, fun a b =>
        (Relation.EqvGen.symm _ _ (hall a)).trans _ _ _ (hall b)⟩
    obtain ⟨e₁, he₁⟩ := not_forall.1 hall
    -- an arc leaves the class of `o`
    obtain ⟨u, hu, hu'⟩ : ∃ u : E.Dart, Relation.EqvGen E.Dependent o u.1 ∧
        ¬ Relation.EqvGen E.Dependent o (E.edge u).1 := by
      by_contra hno
      push Not at hno
      have inv : ∀ a b : E.Dart, E.Joined a b →
          (Relation.EqvGen E.Dependent o a.1 ↔ Relation.EqvGen E.Dependent o b.1) := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact ⟨hno a, fun h => by simpa only [E.edge_edge] using hno _ h⟩
          · exact Iff.rfl
        | refl a => exact Iff.rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      exact he₁ ((inv _ _ (hE (o, 0) (e₁, 0))).1 (Relation.EqvGen.refl o))
    have hne : u.1 ≠ (E.edge u).1 := fun h => hu' (h ▸ hu)
    rcases E.exists_pinch_arc hE hv u hne with hdep |
      ⟨E', g, k, hl', hE', hcr, hsg, hdu, hdw⟩
    · exact absurd (hu.trans _ _ _ (Relation.EqvGen.rel _ _ hdep)) hu'
    have hstep : Relation.EqvGen E'.Dependent (g.cr o) (g.cr (E.edge u).1) :=
      ((eqvGen_dependent_map g hu).trans _ _ _ (Relation.EqvGen.rel _ _ hdu)).trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hdw))
    obtain ⟨c₁, hc₁⟩ := hcover (E.edge u).1
    refine ih _ ?_ E' (f.trans g) (hl'.trans hl) hE' (fun e => ?_) (fun e => ?_)
      (hsg.trans hs fun _ _ => rfl) rfl
    · rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => ?_).2 ⟨c₁, ?_, ?_⟩)
      · rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_univ c, fun h => hc.2 (eqvGen_dependent_map g h)⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hu' (h.trans _ _ _ hc₁)⟩
      · exact fun h => (Finset.mem_filter.1 h).2
          (hstep.trans _ _ _ (Relation.EqvGen.symm _ _ (eqvGen_dependent_map g hc₁)))
    · rcases hcr e with rfl | ⟨c, rfl⟩
      exacts [hdu.symm.varies, (hv c).map g]
    · rcases hcr e with rfl | ⟨c, rfl⟩
      · obtain ⟨c, hc⟩ := hcover u.1
        exact ⟨c, (eqvGen_dependent_map g hc).trans _ _ _ (Relation.EqvGen.rel _ _ hdu)⟩
      · obtain ⟨c', hc'⟩ := hcover c
        exact ⟨c', eqvGen_dependent_map g hc'⟩

/-- **The extension of a diagram with a marked arc, with dependent crossings**: as in
`Diagram.PD.exists_faceExtension`, every crossing of the connected diagram varying and any two
being joined by a chain of dependent ones. -/
theorem exists_faceExtension_dependent (D : PD) (p : D.Edge) :
    ∃ (D₁ E : PD) (f : FaceMap D D₁) (g : FaceMap D₁ E) (q : D₁.Dart) (k₁ k₂ : D₁.Crossing),
      k₁ ≠ k₂ ∧ k₁ ∉ Set.range f.cr ∧ k₂ ∉ Set.range f.cr ∧
      D₁.IsSplitKink k₁ q ∧ D₁.IsSplitKink k₂ q ∧
      (∀ s, D₁.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p)) ∧
      D₁.loops = 0 ∧ E.loops = 0 ∧ E.IsConnected ∧ (∀ c, E.Varies c) ∧
      (∀ a b : E.Crossing, Relation.EqvGen E.Dependent a b) ∧
      (∀ (t : D₁.State) (A B : E.Circle (g.ext t)), E.Linked (g.ext t) A B) ∧
      (SmoothsTo D₁ D f.cr fun _ => false) ∧ SmoothsTo E D₁ g.cr fun _ => false := by
  obtain ⟨D₁, E, f, g, q, k₁, k₂, hk, hk₁, hk₂, hK₁, hK₂, hq, hl₁, hlE, hE, hlink, hsf, hsg⟩ :=
    D.exists_faceExtension p
  obtain ⟨E', h, hl', hE', hsh, hv, hdep⟩ := E.exists_face_dependent (fun a b => by
    exact E.joined_of_isConnected hE a b) (g.cr k₁)
  refine ⟨D₁, E', f, g.trans h, q, k₁, k₂, hk, hk₁, hk₂, hK₁, hK₂, hq, hl₁, hl'.trans hlE,
    E'.isConnected_of_joined (hl'.trans hlE) (h.cr (g.cr k₁)) hE', hv, hdep, fun t A B => ?_,
    hsf, hsh.trans hsg fun _ _ => rfl⟩
  obtain ⟨a, rfl⟩ := (g.trans h).surj t A
  obtain ⟨b, rfl⟩ := (g.trans h).surj t B
  exact (hlink t _ _).map_pt g h

end PD

end Diagram
