import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterInside

/-!
# Matchings that follow a drawn Reidemeister move

A matching that follows the relations of a Reidemeister move drawn over a set, with as much inside
as a Reidemeister move has and the marks inside on edges over the set, is made by this move.

## Main results

* `KhovanovRozansky.DiagramMatching.isMove_of_isDrawnOver`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology

open LinkDiagram
open LinkDiagram.IsProjectionOf (component)

/-- What two maps reach from an element, this element and its images among it, is joined to it by
steps of the maps. -/
theorem closureUnder_facts {α : Type*} [Fintype α] [DecidableEq α] (f g : α → α) (x : α) :
    (x ∈ closureUnder f g x ∧ f x ∈ closureUnder f g x ∧ g x ∈ closureUnder f g x) ∧
      ∀ y ∈ closureUnder f g x, generatedSetoid f g x y := by
  let step (S : Finset α) := S ∪ Finset.image f S ∪ Finset.image g S
  have key : ∀ n, x ∈ step^[n] {x} ∧ ∀ y ∈ step^[n] {x}, generatedSetoid f g x y := by
    intro n
    induction n with
    | zero => exact ⟨Finset.mem_singleton_self x, fun y hy => Finset.mem_singleton.1 hy ▸ .refl _⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply', step, Finset.mem_union, Finset.mem_image]
      refine ⟨.inl (.inl ih.1), ?_⟩
      rintro y ((hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      exacts [ih.2 y hy, .trans _ _ _ (ih.2 z hz) (.rel _ _ (.inl rfl)),
        .trans _ _ _ (ih.2 z hz) (.rel _ _ (.inr rfl))]
  refine ⟨⟨(key _).1, ?_⟩, (key _).2⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨x⟩).ne'
  simp only [closureUnder, hn, Function.iterate_succ_apply', Finset.mem_union, Finset.mem_image]
  exact ⟨.inl (.inr ⟨x, (key n).1, rfl⟩), .inr ⟨x, (key n).1, rfl⟩⟩

/-- The numbers of elements that a partial bijection leaves over on its two sides differ as the
numbers of all elements do. -/
theorem card_none_add_card {α β : Type*} [Finite α] [Finite β] (f : α ≃. β) :
    Nat.card {a // f a = none} + Nat.card β = Nat.card {b // f.symm b = none} + Nat.card α := by
  classical
  let g (a : {a // ¬ f a = none}) : {b // ¬ f.symm b = none} :=
    ⟨(f a.1).get (Option.isSome_iff_ne_none.2 a.2), by
      rw [(PEquiv.mem_iff_mem f).2 (Option.get_mem _)]
      simp⟩
  have hg : ∀ a, (g a).1 ∈ f a.1 := fun a => Option.get_mem _
  have e := Nat.card_eq_of_bijective g ⟨fun a a' h => Subtype.ext
      (f.inj (hg a) (h ▸ hg a')), fun b => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 b.2
    have ha' : b.1 ∈ f a := (PEquiv.mem_iff_mem f).1 ha
    exact ⟨⟨a, fun h => by rw [h] at ha'; cases ha'⟩,
      Subtype.ext (Option.mem_unique (hg _) ha')⟩⟩
  have h₁ := Nat.card_congr (Equiv.sumCompl fun a => f a = none)
  have h₂ := Nat.card_congr (Equiv.sumCompl fun b => f.symm b = none)
  rw [Nat.card_sum] at h₁ h₂
  omega

variable {D D' : LinkDiagram} {K K' : Link} {V : D.Drawing K} {V' : D'.Drawing K'}
  {U : Set (ℝ × ℝ)} {m : ReidemeisterMove D D'}

/-- Slots on one circle of a resolution are joined by edges and by arcs of the resolution. -/
theorem stateSetoid_of_circleThrough_eq {D : UnorientedDiagram} {B : Finset (Fin D.numCrossings)}
    {x y : Fin D.numCrossings × Fin 4} (h : D.circleThrough B x = D.circleThrough B y) :
    D.stateSetoid B x y := by
  have e : D.circleSlots B x = D.circleSlots B y := congrArg Subtype.val (Sum.inl_injective h)
  refine (closureUnder_facts D.edge (D.smoothPartner B) x).2 y ?_
  exact (Finset.ext_iff.1 e y).2 (closureUnder_facts D.edge (D.smoothPartner B) y).1.1

/-- Slots that edges and strands at crossings join are on one component of the link. -/
theorem component_eq_of_componentSetoid (V : D.Drawing K) {x y : Fin D.numCrossings × Fin 4}
    (h : D.componentSetoid x y) : component V.strand x = component V.strand y := by
  have key := fun z => (closureUnder_facts D.edge D.opposite z).1.2
  induction h with
  | rel x y h =>
    refine (V.mem_closureUnder_iff x y).1 ?_
    rcases h with rfl | rfl
    exacts [(key x).1, (key x).2]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- A free circle that comes to lie on a strand at one end of an edge does so at the other end. -/
theorem ReidemeisterMove.IsDrawnOver.circleSlot_edge (h : m.IsDrawnOver V V' U)
    (η : Fin K.numComponents ≃ Fin K'.numComponents)
    (hη : ∀ i t, K.shadow i t ∉ U → K'.curve (η i) t = K.curve i t) {k : Fin D.numFreeCircles}
    {y : Fin D'.numCrossings × Fin 4} :
    m.stepRel.circleSlot k (D'.edge y) ↔ m.stepRel.circleSlot k y := by
  rw [(h.circle_facts η hη k).2, (h.circle_facts η hη k).2,
    component_eq_of_componentSetoid V' (.symm _ _ (.rel y _ (.inl rfl)))]

/-- The strands on which free circles have come to lie have crossings of the move only. -/
theorem ReidemeisterMove.IsDrawnOver.mem_innerNew (h : m.IsDrawnOver V V' U)
    (η : Fin K.numComponents ≃ Fin K'.numComponents)
    (hη : ∀ i t, K.shadow i t ∉ U → K'.curve (η i) t = K.curve i t) {k : Fin D.numFreeCircles}
    {y : Fin D'.numCrossings × Fin 4} (hy : m.stepRel.circleSlot k y) : y.1 ∈ m.innerNew := by
  classical
  by_contra hn
  obtain ⟨c, hc, hm⟩ : ∃ c, m.stepRel.crossing c y.1 ∧ m.triangle = ∅ := by
    cases m with
    | one M =>
      obtain ⟨c, hc⟩ := (M.isErasure.2.1 y.1).2 hn
      exact ⟨c, hc.symm, rfl⟩
    | two M =>
      obtain ⟨c, hc⟩ := (M.isErasure.2.1 y.1).2 hn
      exact ⟨c, hc.symm, rfl⟩
    | three M => exact hy.elim
    | mirrorThree M => exact hy.elim
  have hU : V.crossingPoint c ∉ U := fun hU => (h.crossing_facts hc).2.elim
    (fun e => e.2.1 (subset_closure hU)) fun e => Finset.notMem_empty c (hm ▸ e.1)
  have h₁ := h.component_eq_of_notMem η hη (x := (c, y.2)) hU hc
  have h₂ := ((h.circle_facts η hη k).2 y).1 hy
  exact (V.freeCircle k).2 _ (η.injective (h₁.symm.trans h₂))

namespace KhovanovRozansky

/-- The mark of a slot is the place of an edge when the slot is at one of its ends. -/
theorem markAt_eq_inl {y : Fin D.numCrossings × Fin 4} {x : {x // D.isOutgoing x = true}}
    (h : y = x.1 ∨ y = D.edge x.1) : markAt D y = .inl x :=
  ((markAt_eq_markAt_iff y x.1).2 h).trans (dif_pos x.2)

/-- Both ends of an edge have its mark. -/
theorem markAt_apply_edge (x : Fin D.numCrossings × Fin 4) : markAt D (D.edge x) = markAt D x :=
  (markAt_eq_markAt_iff _ _).2 (.inr rfl)

/-- The variable at a slot is that of a mark on the edge of the slot. -/
theorem LinkMarking.toMark_eq_markAt {μ : LinkMarking D} {y : Fin D.numCrossings × Fin 4}
    {u : μ.InternalMark} (h : μ.slotVariable y = X u) : μ.toMark u = markAt D y := by
  have key : ∀ z : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D), X u ∈ μ.edgePoints z →
      ∃ k, u = .inl ⟨z, k⟩ := by
    rintro ⟨z | i, hz⟩ hu
    · simp only [Marking.edgePoints, List.mem_append, List.mem_ofFn] at hu
      rcases hu with (hu | ⟨k, hk⟩) | hu
      · cases hu
      · exact ⟨k, (X_injective hk).symm⟩
      · cases hu
    · exact i.elim0
  unfold Marking.slotVariable at h
  split_ifs at h with hy
  · obtain ⟨k, rfl⟩ := key _ (h ▸ List.head_mem _)
    exact (markAt_eq_inl (.inl rfl)).symm
  · obtain ⟨k, rfl⟩ := key _ (h ▸ List.getLast_mem _)
    exact (markAt_eq_inl (.inr (D.edge_edge y).symm)).symm

/-- A mark lies at a point when it is on the edge or the free circle of this point. -/
theorem LinkMarking.markLiesOn_iff_toMark (μ : LinkMarking D) (u : μ.InternalMark)
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    μ.MarkLiesOn u p ↔ μ.toMark u = Sum.elim (markAt D) .inr p := by
  rcases u with ⟨⟨x | i, h⟩, k⟩ | u
  · rcases p with y | l
    · refine Iff.trans ?_ (Eq.congr_left (markAt_eq_inl (x := ⟨x, h⟩) (.inl rfl)).symm).symm
      exact (or_congr Sum.inl_injective.eq_iff Sum.inl_injective.eq_iff).trans
        (markAt_eq_markAt_iff x y).symm
    · exact iff_of_false id Sum.inl_ne_inr
  · exact i.elim0
  · rcases p with y | l
    · refine iff_of_false id fun e => ?_
      simp only [LinkMarking.toMark, Sum.elim_inl, markAt] at e
      split_ifs at e
    · exact Sum.inr_injective.eq_iff.symm

namespace DiagramMatching

variable {L : DiagramMatching D D'}

/-- If the marks inside lie on sides, one on each, and there are as many as sides, then they are the
marks on the sides. -/
theorem marks_eq_none_iff_of_card {P : List (Fin D.numCrossings × Fin 4)}
    (hin : ∀ u, L.marks u = none → (∃ y ∈ P, L.marking.toMark u = markAt D y) ∧
      ∀ v, L.marking.toMark v = L.marking.toMark u → v = u)
    (hcard : Nat.card {u // L.marks u = none} = P.length) (u : L.marking.InternalMark) :
    L.marks u = none ↔ ∃ y ∈ P, L.marking.toMark u = markAt D y := by
  classical
  refine ⟨fun h => (hin u h).1, fun ⟨y, hy, hu⟩ => ?_⟩
  let f (u : {u // L.marks u = none}) : (P.map (markAt D)).toFinset :=
    ⟨L.marking.toMark u.1, by
      obtain ⟨y, hy, e⟩ := (hin u.1 u.2).1
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, e.symm⟩)⟩
  have hf : Function.Injective f := fun u v h =>
    Subtype.ext ((hin v.1 v.2).2 _ (congrArg Subtype.val h))
  have hle : Nat.card (P.map (markAt D)).toFinset ≤ Nat.card {u // L.marks u = none} := by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  obtain ⟨w, hw⟩ := (hf.bijective_of_nat_card_le hle).2
    ⟨markAt D y, List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, rfl⟩)⟩
  have hw' : L.marking.toMark w.1 = L.marking.toMark u :=
    (congrArg Subtype.val hw).trans hu.symm
  rw [(hin w.1 w.2).2 u hw'.symm]
  exact w.2

/-- A matching is prescribed when its crossings and its marks on free circles follow the
prescription and what is inside is as prescribed. -/
theorem isPrescribed_of_sides {S₀ : Finset (Fin D.numCrossings)}
    {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {P : List (Fin D.numCrossings × Fin 4)} {P' : List (Fin D'.numCrossings × Fin 4)} {k k' : ℕ}
    (hbd : L.HasDistinctBoundary) (hbd' : L.symm.HasDistinctBoundary)
    (hc : ∀ c, L.crossings c = none ↔ c ∈ S₀) (hold : ∀ c c', c' ∈ L.crossings c → old c = c')
    (hpoint : ∀ i u u', L.marking.toMark u = .inr i → u' ∈ L.marks u →
      ∃ z, point i z ∧ L.marking'.toMark u' = Sum.elim (markAt D') .inr z)
    (hin : ∀ u, L.marks u = none → (∃ y ∈ P, L.marking.toMark u = markAt D y) ∧
      ∀ v, L.marking.toMark v = L.marking.toMark u → v = u)
    (hin' : ∀ u, L.marks.symm u = none → (∃ y ∈ P', L.marking'.toMark u = markAt D' y) ∧
      ∀ v, L.marking'.toMark v = L.marking'.toMark u → v = u)
    (hcard : Nat.card {u // L.marks u = none} = P.length)
    (hcard' : Nat.card {u // L.marks.symm u = none} = P'.length)
    (hk : Nat.card {j // L.arcs j = none} = k)
    (hk' : Nat.card {j // L.arcs.symm j = none} = k') :
    L.IsPrescribed S₀ old point (P.map .inl) (P'.map .inl) k k' := by
  have hm := marks_eq_none_iff_of_card hin hcard
  have hm' := marks_eq_none_iff_of_card (L := L.symm) hin' hcard'
  refine ⟨fun c c' => ⟨fun h => ⟨fun hS => ?_, hold c c' h⟩, fun ⟨hS, e⟩ => ?_⟩,
    fun i u u' hu h => ?_, hbd, hbd', fun u => ?_, fun u => ?_, fun z hz u v hu hv => ?_,
    fun z hz u v hu hv => ?_, hk, hk'⟩
  · rw [(hc c).2 hS] at h
    cases h
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (mt (hc c).1 hS)
    exact ((hold c d hd).symm.trans e) ▸ hd
  · obtain ⟨z, hz, e⟩ := hpoint i u u' ((LinkMarking.markLiesOn_iff_toMark _ u (.inr i)).1 hu) h
    exact ⟨z, hz, (LinkMarking.markLiesOn_iff_toMark _ _ _).2 e⟩
  · simp only [List.mem_map, exists_exists_and_eq_and, LinkMarking.markLiesOn_iff_toMark]
    exact hm u
  · simp only [List.mem_map, exists_exists_and_eq_and, LinkMarking.markLiesOn_iff_toMark]
    exact hm' u
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rw [LinkMarking.markLiesOn_iff_toMark] at hu hv
    exact ((hin u ((hm u).2 ⟨y, hy, hu⟩)).2 v (hv.trans hu.symm)).symm
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rw [LinkMarking.markLiesOn_iff_toMark] at hu hv
    exact ((hin' u ((hm' u).2 ⟨y, hy, hu⟩)).2 v (hv.trans hu.symm)).symm

/-- In a third move the crossings inside are the corners, if there are three of them and the marks
of the sides are inside. -/
theorem crossings_eq_none_iff_of_slide (S : m.Slide)
    (hside : ∀ x u, S.triangle.IsSide x → L.marking.slotVariable x = X u → L.marks u = none)
    (hcard : Nat.card {c // L.crossings c = none} = 3) (c : Fin D.numCrossings) :
    L.crossings c = none ↔ c ∈ m.innerOld := by
  have hcorner : ∀ c, S.triangle.IsCorner c → L.crossings c = none := by
    rintro _ ⟨k, rfl⟩
    by_contra h
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨u, u', hu, hs, -⟩ := L.slot_eq _ c' hc' (S.triangle.leave k).2
    rw [hside _ u (S.triangle.isSide_leave k) hs] at hu
    cases hu
  rw [S.mem_innerOld]
  refine ⟨fun h => ?_, hcorner c⟩
  let f (k : Fin 3) : {c // L.crossings c = none} := ⟨(S.triangle.leave k).1, hcorner _ ⟨k, rfl⟩⟩
  have hf : Function.Injective f := fun k l h =>
    S.triangle.corner_injective (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := (hf.bijective_of_nat_card_le (by rw [hcard, Nat.card_fin])).2 ⟨c, h⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- A matching that follows a third move, with a triangle inside on both sides, is made by it. -/
theorem isPrescribed_of_slide (S : m.Slide) (hbd : L.HasDistinctBoundary)
    (hbd' : L.symm.HasDistinctBoundary)
    (hcross : ∀ c c', c' ∈ L.crossings c → m.stepRel.crossing c c')
    (hplace : L.PlacesFollow m.stepRel) (hslot : ∀ k y, ¬ m.stepRel.circleSlot k y)
    (hin : ∀ u, L.marks u = none → (∃ y ∈ m.oldSides, L.marking.toMark u = markAt D y) ∧
      ∀ v, L.marking.toMark v = L.marking.toMark u → v = u)
    (hin' : ∀ u, L.marks.symm u = none → (∃ y ∈ m.newSides, L.marking'.toMark u = markAt D' y) ∧
      ∀ v, L.marking'.toMark v = L.marking'.toMark u → v = u)
    (hlen : m.oldSides.length = 3) (hlen' : m.newSides.length = 3)
    (hcard : Nat.card {c // L.crossings c = none} = 3 ∧ Nat.card {j // L.arcs j = none} = 0 ∧
      Nat.card {u // L.marks u = none} = 3)
    (hcard' : Nat.card {j // L.arcs.symm j = none} = 0 ∧
      Nat.card {u // L.marks.symm u = none} = 3)
    (hslide : ∀ x, S.triangle.IsSide (D.opposite x) →
      (∀ w, L.marking.slotVariable (D.opposite x) = X w → L.marks w = none) →
        ∀ u l, L.marking.slotVariable x = X u →
          L.marking'.slotVariable (Prod.map S.crossing id (D.edge (D.opposite x))) = X l →
            l ∈ L.marks u) :
    L.IsPrescribed m.innerOld m.outerCrossing (fun i z => z = m.circlePoint i)
        (m.oldSides.map .inl) (m.newSides.map .inl) 0 0 ∧
      ∀ x a a' l, a' ∈ L.marks a → L.marking.slotVariable x = X a →
        L.marking'.slotVariable (Prod.map S.crossing id (D.slideMove S.triangle.leave x)) = X l →
          a' = l := by
  have hside : ∀ x u, S.triangle.IsSide x → L.marking.slotVariable x = X u →
      L.marks u = none := fun x u hx hu => by
    rw [marks_eq_none_iff_of_card hin (hcard.2.2.trans hlen.symm),
      LinkMarking.toMark_eq_markAt hu]
    rcases (S.isOldSide_iff x).2 hx with h | h
    exacts [⟨x, h, rfl⟩, ⟨_, h, (markAt_apply_edge x).symm⟩]
  have hc := crossings_eq_none_iff_of_slide S hside hcard.1
  have hold : ∀ c c', c' ∈ L.crossings c → S.crossing c = c' ∧ ¬ S.triangle.IsCorner c :=
    fun c c' h => ⟨((S.stepRel_crossing c c').1 (hcross c c' h)).symm, fun hS => by
      rw [(hc c).2 ((S.mem_innerOld c).2 hS)] at h
      cases h⟩
  refine ⟨isPrescribed_of_sides hbd hbd' hc (fun c c' h => ?_) (fun i u u' hu h => ?_) hin hin'
    (hcard.2.2.trans hlen.symm) (hcard'.2.trans hlen'.symm) hcard.2.1 hcard'.1,
    fun x a a' l ha hx hl => ?_⟩
  · obtain ⟨e, hS⟩ := hold c c' h
    exact (S.outerCrossing_eq c hS).trans e
  · refine ⟨_, rfl, ?_⟩
    rw [S.circlePoint_eq]
    rcases hu' : L.marking'.toMark u' with y | g
    · exact (hslot i y.1 ((hplace u u' h).2.1 i y hu hu')).elim
    · exact congrArg Sum.inr ((S.stepRel_circle i g).1 ((hplace u u' h).1 i g hu hu'))
  · by_cases hS : S.triangle.IsCorner x.1
    · rcases S.triangle.isSide_or_opposite hS with h | h
      · rw [hside x a h hx] at ha
        cases ha
      · rw [S.triangle.move_opposite_side h] at hl
        exact Option.mem_unique ha (hslide x h (fun w => hside _ w h) a l hx hl)
    · rw [S.triangle.move_of_not hS] at hl
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1
        (mt (hc x.1).1 (mt (S.mem_innerOld x.1).1 hS))
      obtain ⟨u, u', hu, hs, hs'⟩ := L.slot_eq _ c' hc' x.2
      obtain rfl := X_injective (hs.symm.trans hx)
      obtain rfl : S.crossing x.1 = c' := (hold x.1 c' hc').1
      obtain rfl := X_injective (hs'.symm.trans hl)
      exact Option.mem_unique ha hu

/-- A free circle on which a loop is put keeps its marks off the loop on the edge that goes on from
there. -/
theorem exists_kinkPoint {M : ReidemeisterOneData D D'}
    (h : (ReidemeisterMove.one M).IsDrawnOver V V' U)
    (η : Fin K.numComponents ≃ Fin K'.numComponents)
    (hη : ∀ i t, K.shadow i t ∉ U → K'.curve (η i) t = K.curve i t) {i : Fin D.numFreeCircles}
    {y : {y // D'.isOutgoing y = true}} (hy : (ReidemeisterMove.one M).stepRel.circleSlot i y.1)
    (hy' : ¬ (ReidemeisterMove.one M).IsNewSide y.1) :
    (.inl y : Mark D') = Sum.elim (markAt D') .inr (kinkPoint M.crossing M.s i) := by
  have hin : ∀ {z}, (ReidemeisterMove.one M).stepRel.circleSlot i z → z.1 = M.crossing :=
    fun hz => Finset.mem_singleton.1 (h.mem_innerNew η hη hz)
  have h₁ : (M.crossing, y.1.2) = y.1 := Prod.ext (hin hy).symm rfl
  have hz := (h.circleSlot_edge η hη).2 hy
  obtain ⟨w, hw, -⟩ : D'.OnComponent (kinkPoint M.crossing M.s i) y.1 := hy
  have hw' : w = D'.opposite (M.crossing, M.s) := by
    unfold kinkPoint at hw
    split_ifs at hw
    exact (Sum.inl.inj hw).symm
  have hside : ∀ t, (M.crossing, t) = y.1 ∨ (M.crossing, t) = D'.edge y.1 →
      t ≠ M.s ∧ t ≠ M.s + 1 := by
    have hkink : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
    have hn : y.1 ≠ (M.crossing, M.s) ∧ D'.edge y.1 ≠ (M.crossing, M.s) :=
      ⟨fun e => hy' (.inl (e ▸ List.mem_singleton_self _)),
        fun e => hy' (.inr (e ▸ List.mem_singleton_self _))⟩
    rintro t (e | e)
    · refine ⟨fun h => hn.1 (h ▸ e.symm), fun h => hn.2 ?_⟩
      rw [← e, h, ← hkink, D'.edge_edge]
    · refine ⟨fun h => hn.2 (h ▸ e.symm), fun h => hn.1 ?_⟩
      rw [← D'.edge_edge y.1, ← e, h, ← hkink, D'.edge_edge]
  have h₂ : (M.crossing, (D'.edge y.1).2) = D'.edge y.1 := Prod.ext (hin hz).symm rfl
  have hne : (D'.edge y.1).2 ≠ y.1.2 := fun e => D'.edge_ne y.1 (by rw [← h₂, e, h₁])
  have key : ∀ s t t' : Fin 4, t ≠ s ∧ t ≠ s + 1 → t' ≠ s ∧ t' ≠ s + 1 → t' ≠ t →
      t = s + 2 ∨ t' = s + 2 := by decide
  rw [hw, hw']
  refine (markAt_eq_inl ?_).symm
  rcases key M.s _ _ (hside _ (.inl h₁)) (hside _ (.inr h₂)) hne with e | e
  · exact .inl ((congrArg (Prod.mk M.crossing) e.symm).trans h₁)
  · exact .inr ((congrArg (Prod.mk M.crossing) e.symm).trans h₂)

open UnorientedDiagram in
/-- A free circle on which a bigon is made keeps its marks off the bigon on its circle of the
resolution in which the strands run past each other. -/
theorem markedCircle_eq_freeCircle {M : ReidemeisterTwoData D D'}
    (h : (ReidemeisterMove.two M).IsDrawnOver V V' U)
    (η : Fin K.numComponents ≃ Fin K'.numComponents)
    (hη : ∀ i t, K.shadow i t ∉ U → K'.curve (η i) t = K.curve i t) {i : Fin D.numFreeCircles}
    {y : Fin D'.numCrossings × Fin 4} (hy : (ReidemeisterMove.two M).stepRel.circleSlot i y)
    (hy' : ¬ (ReidemeisterMove.two M).IsNewSide y) :
    markedCircle (D := D'.toUnorientedDiagram) (.inl y) {M.crossingB} =
      markedCircle (M.freeCircle i) {M.crossingB} := by
  have hcomp : ∀ k z, (ReidemeisterMove.two M).stepRel.circleSlot k z ↔
      component V'.strand z = η (V.freeCircle k).1 := fun k => (h.circle_facts η hη k).2
  rw [M.isNewSide_iff] at hy'
  have hold : ∀ c u, ¬ D'.componentSetoid y (M.old c, u) := fun c u hs => by
    refine (M.isErasure.2.1 _).1 ⟨c, rfl⟩ (h.mem_innerNew η hη (k := i) (y := (M.old c, u)) ?_)
    rw [hcomp] at hy ⊢
    exact (component_eq_of_componentSetoid V' hs).symm.trans hy
  have hstate : ∀ c u, ¬ D'.stateSetoid {M.crossingB} y (M.old c, u) := fun c u hs =>
    hold c u (M.componentSetoid_of_stateSetoid (fun c u _ => hold c u) hy' (fun hi => by
      refine (M.isErasure.2.1 _).1 ⟨c, rfl⟩ (Finset.mem_insert.2 ?_)
      rw [Finset.mem_singleton]
      rcases hi with e | e | e | e
      exacts [.inl (congrArg Prod.fst e), .inl (congrArg Prod.fst e), .inr (congrArg Prod.fst e),
        .inr (congrArg Prod.fst e)]) hs)
  obtain ⟨k, hk⟩ := (M.freeCircle_range (markedCircle (.inl y) {M.crossingB})).2 fun c u e =>
    hstate c u (stateSetoid_of_circleThrough_eq e.symm)
  rcases hw : M.freeCircle k with w | l
  · have hw' : ¬ M.IsInner w := fun hi => by
      obtain ⟨⟨-, -, -, hf, -⟩, -, hnew, -⟩ := (ReidemeisterMove.isDrawnOver_iff_footprint _).1 h
      obtain ⟨p, p', -, hp', hU, hpp⟩ := hf k
      refine hU ?_
      rw [show K.shadow p.1 p.2 = K'.shadow p'.1 p'.2 by simp only [Link.shadow, hpp]]
      exact hnew w ((M.isNewSide_iff w).2 hi) p' (hw ▸ hp')
    have hs : D'.componentSetoid y w := M.componentSetoid_of_stateSetoid (fun c u _ => hold c u)
      hy' hw' (stateSetoid_of_circleThrough_eq
        (hk.symm.trans (congrArg (markedCircle · {M.crossingB}) hw)))
    have hk' : (ReidemeisterMove.two M).stepRel.circleSlot k y :=
      ⟨w, hw, (V'.mem_closureUnder_iff w y).2 (component_eq_of_componentSetoid V' hs).symm⟩
    rw [hcomp] at hy hk'
    obtain rfl : k = i := V.freeCircle.injective
      (Subtype.ext (η.injective (hk'.symm.trans hy)))
    exact hk.symm
  · rw [hw] at hk
    exact absurd hk Sum.inr_ne_inl

/-- A matching with as much inside as a Reidemeister move has that follows a move drawn over a set,
with its inner marks on edges over that set, is made by this move. -/
theorem isMove_of_isDrawnOver (h : m.IsDrawnOver V V' U)
    (η : Fin K.numComponents ≃ Fin K'.numComponents)
    (hη : ∀ i t, K.shadow i t ∉ U → K'.curve (η i) t = K.curve i t)
    (hbd : L.HasDistinctBoundary) (hbd' : L.symm.HasDistinctBoundary)
    (hcross : ∀ c c', c' ∈ L.crossings c → m.stepRel.crossing c c')
    (hplace : L.PlacesFollow m.stepRel)
    (hin : ∀ u, L.marks u = none → (∃ x, L.marking.toMark u = markAt D x ∧
      V.crossingPoint x.1 ∈ U ∧ V.EdgeInside x (closure U)) ∧
        ∀ v, L.marking.toMark v = L.marking.toMark u → v = u)
    (hin' : ∀ u, L.marks.symm u = none → (∃ x, L.marking'.toMark u = markAt D' x ∧
      V'.crossingPoint x.1 ∈ U ∧ V'.EdgeInside x (closure U)) ∧
        ∀ v, L.marking'.toMark v = L.marking'.toMark u → v = u)
    (hcard : ∃ c c' : ℕ, (c, c') ∈ ({(3, 3), (0, 1), (0, 2), (1, 0), (2, 0)} : Set (ℕ × ℕ)) ∧
      (Nat.card {x // L.crossings x = none} = c ∧
        Nat.card {j // L.arcs j = none} = (if c = 0 then c' else 0) ∧
        Nat.card {u // L.marks u = none} = c) ∧
      Nat.card {x // L.crossings.symm x = none} = c' ∧
        Nat.card {j // L.arcs.symm j = none} = (if c' = 0 then c else 0) ∧
        Nat.card {u // L.marks.symm u = none} = c')
    (hslide : ∀ (S : m.Slide) (x : Fin D.numCrossings × Fin 4),
      S.triangle.IsSide (D.opposite x) →
      (∀ w, L.marking.slotVariable (D.opposite x) = X w → L.marks w = none) →
        ∀ u l, L.marking.slotVariable x = X u →
          L.marking'.slotVariable (Prod.map S.crossing id (D.edge (D.opposite x))) = X l →
            l ∈ L.marks u) : L.IsMove m := by
  obtain ⟨-, -, -, hold, hnew⟩ := (ReidemeisterMove.isDrawnOver_iff_footprint m).1 h
  have hi : ∀ u, L.marks u = none → (∃ y ∈ m.oldSides, L.marking.toMark u = markAt D y) ∧
      ∀ v, L.marking.toMark v = L.marking.toMark u → v = u := fun u hu => by
    obtain ⟨⟨x, hx, hU, hE⟩, hone⟩ := hin u hu
    refine ⟨?_, hone⟩
    rcases hold x hU hE with h | h
    exacts [⟨x, h, hx⟩, ⟨_, h, hx.trans (markAt_apply_edge x).symm⟩]
  have hi' : ∀ u, L.marks.symm u = none →
      (∃ y ∈ m.newSides, L.marking'.toMark u = markAt D' y) ∧
        ∀ v, L.marking'.toMark v = L.marking'.toMark u → v = u := fun u hu => by
    obtain ⟨⟨x, hx, hU, hE⟩, hone⟩ := hin' u hu
    refine ⟨?_, hone⟩
    rcases hnew x hU hE with h | h
    exacts [⟨x, h, hx⟩, ⟨_, h, hx.trans (markAt_apply_edge x).symm⟩]
  obtain ⟨c, c', hcc, ⟨n₁, a₁, k₁⟩, n₂, a₂, k₂⟩ := hcard
  have hn := card_none_add_card L.crossings
  rw [n₁, n₂, Nat.card_fin, Nat.card_fin] at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hcc
  -- a matched mark is on no new side
  have hoff : Nat.card {u // L.marks.symm u = none} = m.newSides.length →
      ∀ u u' (y : {y // D'.isOutgoing y = true}), u' ∈ L.marks u → L.marking'.toMark u' = .inl y →
        ¬ m.IsNewSide y.1 := fun hlen u u' y hu hy hside => by
    have hy' := hy.trans (markAt_eq_inl (.inl rfl)).symm
    have := (marks_eq_none_iff_of_card (L := L.symm) hi' hlen u').2 (by
      rcases hside with hs | hs
      exacts [⟨_, hs, hy'⟩, ⟨_, hs, hy'.trans (markAt_apply_edge y.1).symm⟩])
    rw [show L.symm.marks u' = some u from (PEquiv.mem_iff_mem L.marks).2 hu] at this
    cases this
  cases m with
  | one M =>
    have := M.numCrossings_eq
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ c' = 1 := by omega
    refine isPrescribed_of_sides (P := []) hbd hbd' (fun c => iff_of_false (fun hc => ?_)
      (Finset.notMem_empty c)) (fun c c' h => (hcross c c' h).symm) (fun i u u' hu hu' => ?_)
      hi hi' k₁ k₂ a₁ a₂
    · exact (Finite.card_eq_zero_iff.1 n₁).false ⟨c, hc⟩
    · refine ⟨_, rfl, ?_⟩
      rcases hy : L.marking'.toMark u' with y | g
      · exact exists_kinkPoint h η hη ((hplace u u' hu').2.1 i y hu hy) (hoff k₂ u u' y hu' hy)
      · exact (congrArg (Sum.elim (markAt D') .inr) ((hplace u u' hu').1 i g hu hy)).symm
  | two M =>
    have := M.numCrossings_eq
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ c' = 2 := by omega
    refine isPrescribed_of_sides (P := []) hbd hbd' (fun c => iff_of_false (fun hc => ?_)
      (Finset.notMem_empty c)) (fun c c' h => (hcross c c' h).symm) (fun i u u' hu hu' => ?_)
      hi hi' k₁ k₂ a₁ a₂
    · exact (Finite.card_eq_zero_iff.1 n₁).false ⟨c, hc⟩
    · rcases hy : L.marking'.toMark u' with y | g
      · exact ⟨.inl y.1, markedCircle_eq_freeCircle h η hη ((hplace u u' hu').2.1 i y hu hy)
          (hoff k₂ u u' y hu' hy), (markAt_eq_inl (.inl rfl)).symm⟩
      · exact ⟨.inr g, congrArg (markedCircle · _) ((hplace u u' hu').1 i g hu hy).symm, rfl⟩
  | three M =>
    have := M.numCrossings_eq
    obtain ⟨rfl, rfl⟩ : c = 3 ∧ c' = 3 := by omega
    obtain ⟨hp, hs⟩ := isPrescribed_of_slide (ReidemeisterMove.slideThree M) hbd hbd' hcross hplace
      (fun _ _ => id) hi hi' rfl rfl ⟨n₁, a₁, k₁⟩ ⟨a₂, k₂⟩ (hslide _)
    refine ⟨hp, fun x a a' l ha hx hl => hs x a a' l ha hx (Eq.trans ?_ hl)⟩
    refine congrArg L.marking'.slotVariable ((congrArg (Prod.map M.slidCrossing id)
      (M.slidePerm_eq_slideMove x)).symm.trans ?_)
    unfold ReidemeisterThreeData.slidePerm slidSlot
    split_ifs <;> rfl
  | mirrorThree M =>
    have : D.numCrossings = D'.numCrossings := M.numCrossings_eq
    obtain ⟨rfl, rfl⟩ : c = 3 ∧ c' = 3 := by omega
    obtain ⟨hp, hs⟩ := isPrescribed_of_slide (ReidemeisterMove.slideMirrorThree M) hbd hbd' hcross
      hplace (fun _ _ => id) hi hi' rfl rfl ⟨n₁, a₁, k₁⟩ ⟨a₂, k₂⟩ (hslide _)
    refine ⟨hp, fun y a a' l ha hx hl => hs _ a a' l ha hx (Eq.trans ?_ hl)⟩
    exact congrArg L.marking'.slotVariable (ReidemeisterMove.rotateSlots_slidSlot M y).symm

end DiagramMatching

end KhovanovRozansky

end Canon.LinkHomology
