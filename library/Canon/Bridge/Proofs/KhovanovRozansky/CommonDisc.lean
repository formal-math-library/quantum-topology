import Canon.Bridge.Proofs.KhovanovRozansky.CobordismClass

/-!
# The least matching with given crossings outside

A matching of two marked link diagrams tells which crossings, marks and arcs they share outside a
disc.  If the second diagram has no arc inside, the matched crossings and circles alone determine a
matching from which no mark can be taken away and whose inside, on the second diagram, is as small
as they allow.  Every map of homology that a chain map on the first matching induces is induced on
this one too, so that two discs with the same crossings inside have one matching in common.

## Main definitions

* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsTight`: no mark can be taken away.
* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsFilled`: inside on the second diagram is
  only what lies on the edges between crossings inside.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsTight.eq_of_isFilled`: the crossings and
  circles determine the matching.
* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.exists_isTight_isFilled`: it carries the maps
  of homology of the first matching.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- The mark is on an edge between two crossings that correspond to none. -/
def IsInnerEdge (κ : Fin D.numCrossings ≃. Fin D'.numCrossings) : Mark D' → Prop :=
  Sum.elim (fun y => κ.symm y.1.1 = none ∧ κ.symm (D'.edge y.1).1 = none) fun _ => False

lemma isInnerEdge_markAt {κ : Fin D.numCrossings ≃. Fin D'.numCrossings}
    (y : Fin D'.numCrossings × Fin 4) :
    IsInnerEdge κ (markAt D' y) ↔ κ.symm y.1 = none ∧ κ.symm (D'.edge y).1 = none := by
  obtain ⟨x, hx⟩ := exists_markAt_eq y
  rw [hx]
  show κ.symm x.1.1 = none ∧ κ.symm (D'.edge x.1).1 = none ↔ _
  rcases (markAt_eq_inl_iff y x).1 hx with h | h
  · rw [h]
  · rw [h, D'.edge_edge]
    exact and_comm

/-- An edge with both ends at crossings that correspond to none is an inner edge. -/
lemma isInnerEdge_of_markAt_eq {κ : Fin D.numCrossings ≃. Fin D'.numCrossings}
    {y z : Fin D'.numCrossings × Fin 4} (hy : κ.symm y.1 = none) (hz : κ.symm z.1 = none)
    (hyz : markAt D' z = markAt D' y)
    (hys : isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl y) = true)
    (hzs : isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl z) = false) :
    IsInnerEdge κ (markAt D' y) := by
  rw [isInnerEdge_markAt]
  refine ⟨hy, ?_⟩
  rcases (markAt_eq_inl_iff z ⟨y, hys⟩).1 (hyz.trans (markAt_of_isOutgoing hys)) with e | e
  · rw [← show y = z from e, hys] at hzs
    cases hzs
  · rw [show y = D'.edge z from e, D'.edge_edge]
    exact hz

namespace LinkMarking

section Several

variable (μ : LinkMarking D)

/-- On a circle with more than one mark an arc joins two of them. -/
lemma exists_arc_of_circleMarks {f : Fin D.numFreeCircles} (hf : 0 < μ.circleMarks f)
    (hne : μ.circleMarks f ≠ 1) :
    ∃ j k l, μ.arcs.get j = (X (.inr ⟨f, k⟩), X (.inr ⟨f, l⟩)) ∧ k ≠ l := by
  obtain ⟨j, hj⟩ := μ.exists_get_eq_arcOfMark (m := .inr ⟨f, ⟨0, hf⟩⟩) trivial
  exact ⟨j, _, _, hj, fun e => hne (Nat.one_mod_eq_zero_iff.1 (by simpa using congrArg Fin.val e))⟩

/-- On an edge with more than one mark an arc joins two of them. -/
lemma exists_arc_of_edgeMarks {x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)} {i : ℕ}
    (hi : i + 1 < μ.edgeMarks x) :
    ∃ j, μ.arcs.get j = (X (.inl ⟨x, ⟨i + 1, hi⟩⟩), X (.inl ⟨x, ⟨i, by omega⟩⟩)) :=
  μ.exists_get_eq_arcOfMark (m := .inl ⟨x, ⟨i + 1, hi⟩⟩) (Nat.succ_ne_zero i)

/-- An edge has one mark just when the marks at its two ends are the same. -/
lemma edgeMarks_eq_one_iff {y : Fin D.numCrossings × Fin 4}
    (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    μ.edgeMarks ⟨.inl y, hy⟩ = 1 ↔ μ.slotVariable (D.edge y) = μ.slotVariable y := by
  have h : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (D.edge y)) = !true :=
    hy ▸ isSource_edge (VirtualTangleDiagram.ofLinkDiagram D) (.inl y)
  rw [μ.slotVariable_of_isSource hy, μ.slotVariable_of_not_isSource (by simp [h]) ⟨.inl y, hy⟩
    (congrArg Sum.inl (D.edge_edge y).symm), X_injective.eq_iff, Sum.inl.injEq, Sigma.mk.injEq,
    heq_eq_eq, Fin.mk.injEq, eq_self_iff_true, true_and]
  have := μ.edgeMarks_pos_of_link ⟨.inl y, hy⟩
  omega

end Several

variable {μ : LinkMarking D} (h : ∀ j m l, μ.arcs.get j = (X m, X l) → l = m)
include h

/-- Where every arc is a loop each edge has one mark. -/
lemma edgeMarks_eq_one_of_loops (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) :
    μ.edgeMarks x = 1 := by
  by_contra hne
  obtain ⟨j, hj⟩ := μ.exists_arc_of_edgeMarks (x := x) (i := 0)
    (by have := μ.edgeMarks_pos_of_link x; omega)
  simpa using h j _ _ hj

/-- Where every arc is a loop each circle has one mark. -/
lemma circleMarks_eq_one_of_loops (hμ : ∀ k, 0 < μ.circleMarks k) (f : Fin D.numFreeCircles) :
    μ.circleMarks f = 1 := by
  by_contra hne
  obtain ⟨j, k, l, hj, hkl⟩ := μ.exists_arc_of_circleMarks (hμ f) hne
  exact hkl (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (h j _ _ hj))).2).symm

/-- Where every arc is a loop a mark is determined by its edge or circle. -/
lemma eq_of_toMark_eq_of_loops (hμ : ∀ k, 0 < μ.circleMarks k) {m l : μ.InternalMark}
    (hml : μ.toMark m = μ.toMark l) : m = l := by
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  · rcases l with ⟨⟨z | i, hz⟩, k'⟩ | ⟨g, k'⟩
    · obtain rfl : y = z := congrArg Subtype.val (Sum.inl.inj hml)
      have h₁ := edgeMarks_eq_one_of_loops h ⟨.inl y, hy⟩
      rw [show k = k' from Fin.ext (by have := k.2; have := k'.2; omega)]
    · exact i.elim0
    · exact absurd hml Sum.inl_ne_inr
  · exact i.elim0
  · rcases l with ⟨⟨z | i, hz⟩, k'⟩ | ⟨g, k'⟩
    · exact absurd hml Sum.inr_ne_inl
    · exact i.elim0
    · obtain rfl : f = g := Sum.inr.inj hml
      have h₁ := circleMarks_eq_one_of_loops h hμ f
      rw [show k = k' from Fin.ext (by have := k.2; have := k'.2; omega)]

end LinkMarking

namespace DiagramMatching

/-- No mark can be taken away: each arc outside is a loop or joins two marks with ends inside, and
each arc inside is a loop or joins two marks that are matched. -/
structure IsTight (L : DiagramMatching D D') : Prop where
  isLeast : L.IsLeast
  inner : ∀ j a b, L.arcs j = none → L.marking.arcs.get j = (X b, X a) →
    a = b ∨ L.marks a ≠ none ∧ L.marks b ≠ none
  inner' : ∀ j a b, L.arcs.symm j = none → L.marking'.arcs.get j = (X b, X a) →
    a = b ∨ L.marks.symm a ≠ none ∧ L.marks.symm b ≠ none

/-- The number of marks on both diagrams. -/
def numMarks (L : DiagramMatching D D') : ℕ :=
  Nat.card L.marking.InternalMark + Nat.card L.marking'.InternalMark

lemma Refinement.numMarks_le {L M : DiagramMatching D D'} (R : L.Refinement M) :
    L.numMarks ≤ M.numMarks := by
  have h : ∀ {E : LinkDiagram} {μ ν : LinkMarking E} (R : μ.Refinement ν),
      Nat.card μ.InternalMark ≤ Nat.card ν.InternalMark := fun R => by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ R.markProjection.mark_injective
  exact Nat.add_le_add (h R.left) (h R.right)

lemma Renamed.numMarks_eq {L M : DiagramMatching D D'} (Q : L.Renamed M) :
    M.numMarks = L.numMarks :=
  congrArg₂ (· + ·) (Nat.card_congr Q.left.mark.symm) (Nat.card_congr Q.right.mark.symm)

lemma numMarks_symm (L : DiagramMatching D D') : L.symm.numMarks = L.numMarks :=
  Nat.add_comm _ _

/-- A mark inside stays inside when the marks get new names. -/
lemma Renamed.marks_eq_none {L M : DiagramMatching D D'} (Q : L.Renamed M)
    {m : L.marking.InternalMark} (hm : L.marks m = none) : M.marks (Q.left.mark m) = none :=
  Option.eq_none_iff_forall_not_mem.2 <| Q.right.mark.forall_congr_right.1 fun x hx =>
    Option.not_mem_none x (hm ▸ (Q.mark_mem m x).1 hx)

/-- An arc inside stays inside when the arcs get new names. -/
lemma Renamed.arcs_eq_none {L M : DiagramMatching D D'} (Q : L.Renamed M)
    {j : Fin L.marking.arcs.length} (hj : L.arcs j = none) : M.arcs (Q.left.arc j) = none :=
  Option.eq_none_iff_forall_not_mem.2 <| Q.right.arc.forall_congr_right.1 fun x hx =>
    Option.not_mem_none x (hj ▸ (Q.arc_mem j x).1 hx)

/-- Marks and arcs inside on the first diagram may be taken away. -/
def AddsInside.insideRefinement {L : DiagramMatching D D'} {μ : LinkMarking D}
    {R : μ.Refinement L.marking} (h : L.AddsInside R) : InsideRefinement (L.coarsen h) L :=
  ⟨R, .refl _, h, ⟨L.circleMarks_pos', fun x _ _ => ⟨x, rfl⟩, fun k _ _ => ⟨k, rfl⟩⟩, rfl,
    fun _ _ => mem_coarsen_marks.symm, fun _ _ => mem_coarsen_arcs.symm⟩

/-- A mark inside at an arc inside is taken away together with this arc, unless the arc closes a
circle. -/
lemma exists_insideRefinement_of_ne_circleRow {L : DiagramMatching D D'}
    {j : Fin L.marking.arcs.length} {a b d : L.marking.InternalMark} (hj : L.arcs j = none)
    (e : L.marking.arcs.get j = (X b, X a)) (hne : a ≠ b) (hd : d = a ∨ d = b)
    (hin : L.marks d = none) (hrow : ∀ k, j ≠ L.marking.circleRow L.circleMarks_pos k) :
    ∃ (M : DiagramMatching D D') (_ : InsideRefinement M L), M.numMarks < L.numMarks := by
  obtain ⟨μ, R, -, hM⟩ := L.marking.exists_merge L.circleMarks_pos e hne hrow hd
  have hA : L.AddsInside R := by
    refine ⟨hM.circleMarks_pos, fun m m' hm => ?_, fun i i' hi => ?_⟩
    · rw [hM.range_mark]
      rintro rfl
      exact Option.not_mem_none m' (hin ▸ hm)
    · rw [hM.range_arc]
      rintro rfl
      exact Option.not_mem_none i' (hj ▸ hi)
  exact ⟨_, hA.insideRefinement, Nat.add_lt_add_right hM.card_lt _⟩

/-- A mark inside at an arc inside is taken away together with this arc, after turning circles. -/
theorem exists_insideRefinement {L : DiagramMatching D D'} {j : Fin L.marking.arcs.length}
    {a b d : L.marking.InternalMark} (hj : L.arcs j = none)
    (e : L.marking.arcs.get j = (X b, X a)) (hne : a ≠ b) (hd : d = a ∨ d = b)
    (hin : L.marks d = none) :
    ∃ (L₁ L₂ : DiagramMatching D D') (_ : L.Renamed L₁) (_ : InsideRefinement L₂ L₁),
      L₂.numMarks < L.numMarks := by
  obtain ⟨M, Q, hrow⟩ : ∃ (M : DiagramMatching D D') (Q : L.Renamed M),
      ∀ k, Q.left.arc j ≠ M.marking.circleRow M.circleMarks_pos k := by
    obtain ⟨ρ, hρ, hrow⟩ := L.marking.exists_arc_ne_circleRow L.circleMarks_pos e hne
    exact ⟨_, L.renamedToRenamed L.circleMarks_pos L.circleMarks_pos' ρ _ hρ
      (L.marking'.follows_rotation 0 L.circleMarks_pos'), hrow⟩
  obtain ⟨N, R, hlt⟩ := exists_insideRefinement_of_ne_circleRow (Q.arcs_eq_none hj)
    (a := Q.left.mark a) (b := Q.left.mark b)
    (by rw [Q.left.get_arc, e, Prod.map_apply, rename_X, rename_X])
    (Q.left.mark.injective.ne hne) (hd.imp (congrArg _) (congrArg _)) (Q.marks_eq_none hin) hrow
  exact ⟨M, N, Q, R, hlt.trans_eq Q.numMarks_eq⟩

/-- The property of matchings `P` outlasts taking marks away, outside or inside, and new names. -/
structure IsInherited (P : DiagramMatching D D' → Prop) : Prop where
  coarser {L M : DiagramMatching D D'} : M.Refinement L → P L → P M
  inside {L M : DiagramMatching D D'} : InsideRefinement M L → P L → P M
  renamed {L M : DiagramMatching D D'} : L.Renamed M → P L → P M

/-- An inherited property of a matching is one of a tight matching too. -/
theorem IsInherited.exists_isTight {P : DiagramMatching D D' → Prop} (hP : IsInherited P)
    {L : DiagramMatching D D'} (hL : P L) : ∃ L₀ : DiagramMatching D D', L₀.IsTight ∧ P L₀ := by
  induction h : L.numMarks using Nat.strong_induction_on generalizing L with
  | _ N ih =>
    obtain ⟨L₀, hleast, h₀, hle⟩ := L.exists_isLeast (fun M => P M ∧ M.numMarks ≤ N)
      (fun _ _ R h => ⟨hP.coarser R h.1, R.numMarks_le.trans h.2⟩)
      (fun _ _ Q h => ⟨hP.renamed Q h.1, Q.numMarks_eq.trans_le h.2⟩) ⟨hL, h.le⟩
    by_cases htight : L₀.IsTight
    · exact ⟨L₀, htight, h₀⟩
    suffices key : ∃ L₂ : DiagramMatching D D', L₂.numMarks < L₀.numMarks ∧ P L₂ by
      obtain ⟨L₂, hlt, h₂⟩ := key
      exact ih _ (hlt.trans_le hle) h₂ rfl
    by_cases hin : ∀ j a b, L₀.arcs j = none → L₀.marking.arcs.get j = (X b, X a) →
        a = b ∨ L₀.marks a ≠ none ∧ L₀.marks b ≠ none
    · have hin' : ¬∀ j a b, L₀.arcs.symm j = none → L₀.marking'.arcs.get j = (X b, X a) →
          a = b ∨ L₀.marks.symm a ≠ none ∧ L₀.marks.symm b ≠ none :=
        fun h' => htight ⟨hleast, hin, h'⟩
      simp only [not_forall, not_or] at hin'
      obtain ⟨j, a, b, hj, e, hne, hab⟩ := hin'
      obtain ⟨d, hd, hdn⟩ : ∃ d, (d = a ∨ d = b) ∧ L₀.marks.symm d = none := by
        by_cases ha : L₀.marks.symm a = none
        · exact ⟨a, .inl rfl, ha⟩
        · exact ⟨b, .inr rfl, not_not.1 fun hb => hab ⟨ha, hb⟩⟩
      obtain ⟨L₁, L₂, Q, R, hlt⟩ := exists_insideRefinement (L := L₀.symm) hj e hne hd hdn
      refine ⟨L₂.symm, ?_, hP.inside R.symm (hP.renamed Q.symm h₀)⟩
      rwa [numMarks_symm, ← L₀.numMarks_symm]
    · simp only [not_forall, not_or] at hin
      obtain ⟨j, a, b, hj, e, hne, hab⟩ := hin
      obtain ⟨d, hd, hdn⟩ : ∃ d, (d = a ∨ d = b) ∧ L₀.marks d = none := by
        by_cases ha : L₀.marks a = none
        · exact ⟨a, .inl rfl, ha⟩
        · exact ⟨b, .inr rfl, not_not.1 fun hb => hab ⟨ha, hb⟩⟩
      obtain ⟨L₁, L₂, Q, R, hlt⟩ := exists_insideRefinement (L := L₀) hj e hne hd hdn
      exact ⟨L₂, hlt, hP.inside R (hP.renamed Q h₀)⟩

/-- What is inside on the second diagram is determined by the crossings: the marks and arcs on the
edges that join two crossings inside. The crossings correspond by `κ` and the free circles outside
by `C`. -/
structure IsFilled (L : DiagramMatching D D') (κ : Fin D.numCrossings ≃. Fin D'.numCrossings)
    (C : Fin D.numFreeCircles → Fin D'.numFreeCircles → Prop) : Prop where
  crossings_eq : L.crossings = κ
  marks_eq_none_iff : ∀ m', L.marks.symm m' = none ↔ IsInnerEdge κ (L.marking'.toMark m')
  isInnerEdge_of_arc : ∀ j' m l, L.arcs.symm j' = none → L.marking'.arcs.get j' = (X m, X l) →
    IsInnerEdge κ (L.marking'.toMark l)
  circle : ∀ m m' i k, m' ∈ L.marks m → L.marking.toMark m = .inr i →
    L.marking'.toMark m' = .inr k → C i k

variable {κ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {C : Fin D.numFreeCircles → Fin D'.numFreeCircles → Prop}

lemma InsideComparison.isFilled {L M : DiagramMatching D D'} (R : L.InsideComparison M)
    (h : M.IsFilled κ C) : L.IsFilled κ C where
  crossings_eq := R.crossings_eq.symm.trans h.crossings_eq
  marks_eq_none_iff m' := by
    rw [← R.right.toMark_mark, ← h.marks_eq_none_iff]
    exact (R.symm.marks_eq_none (m := m')).symm
  isInnerEdge_of_arc j' m l hj e := by
    rw [← R.right.toMark_mark]
    refine h.isInnerEdge_of_arc (R.innerArc' ⟨j', hj⟩).1 (R.right.mark m) _
      (R.innerArc' ⟨j', hj⟩).2 ((R.get_innerArc' ⟨j', hj⟩).trans ?_)
    rw [e, Prod.map_apply, rename_X, rename_X]
  circle m m' i k hm hi hk :=
    h.circle _ _ i k (R.mark_mem m m' hm) ((R.left.toMark_mark m).trans hi)
      ((R.right.toMark_mark m').trans hk)

lemma InsideRefinement.isFilled {L M : DiagramMatching D D'} (R : InsideRefinement L M)
    (h : M.IsFilled κ C) : L.IsFilled κ C where
  crossings_eq := R.crossings_eq.trans h.crossings_eq
  marks_eq_none_iff m' := by
    rw [← R.right.markProjection.toMark_mark, ← h.marks_eq_none_iff]
    constructor <;> intro hm <;> rw [Option.eq_none_iff_forall_ne_some] at hm ⊢ <;> intro x hx
    · have hx' : R.right.mark m' ∈ M.marks x := (PEquiv.eq_some_iff _).1 hx
      obtain ⟨m, rfl⟩ := R.addsInside.marks _ _ hx'
      exact hm m ((PEquiv.eq_some_iff _).2 ((R.marks_iff m m').1 hx'))
    · exact hm _ ((PEquiv.eq_some_iff _).2 ((R.marks_iff x m').2 ((PEquiv.eq_some_iff _).1 hx)))
  isInnerEdge_of_arc j' m l hj e := by
    obtain ⟨a, b, e', -⟩ := M.marking'.exists_arc_eq (R.right.arc j')
    have hb : R.right.retract b = l := by
      have := (R.right.arc_retract j').2
      rw [e', e, rename_X] at this
      exact X_injective this
    rw [← hb, R.right.toMark_retract]
    refine h.isInnerEdge_of_arc _ a b ?_ e'
    rw [Option.eq_none_iff_forall_ne_some] at hj ⊢
    intro x hx
    have hx' : R.right.arc j' ∈ M.arcs x := (PEquiv.eq_some_iff _).1 hx
    obtain ⟨i, rfl⟩ := R.addsInside.arcs _ _ hx'
    exact hj i ((PEquiv.eq_some_iff _).2 ((R.arcs_iff i j').1 hx'))
  circle m m' i k hm hi hk :=
    h.circle _ _ i k ((R.marks_iff m m').2 hm) ((R.left.markProjection.toMark_mark m).trans hi)
      ((R.right.markProjection.toMark_mark m').trans hk)

/-- On the second diagram of a tight filled matching every arc is a loop. -/
theorem IsTight.arc_loop {L : DiagramMatching D D'} (ht : L.IsTight) (h : L.IsFilled κ C)
    {j : Fin L.marking'.arcs.length} {m l : L.marking'.InternalMark}
    (e : L.marking'.arcs.get j = (X m, X l)) : l = m := by
  by_contra hne
  have hto : L.marking'.toMark m = L.marking'.toMark l := by
    obtain ⟨a, b, e', hab⟩ := L.marking'.exists_arc_eq j
    rw [e] at e'
    rwa [X_injective (congrArg Prod.fst e'), X_injective (congrArg Prod.snd e')]
  by_cases hj : L.arcs.symm j = none
  · exact ((ht.inner' j l m hj e).resolve_left hne).1
      ((h.marks_eq_none_iff l).2 (h.isInnerEdge_of_arc j m l hj e))
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
  obtain ⟨m₀, m', l₀, l', hm, hl, -, e'⟩ := L.arc_eq i j ((PEquiv.eq_some_iff _).1 hi)
  rw [e] at e'
  obtain rfl : m = m' := X_injective (congrArg Prod.fst e')
  obtain rfl : l = l' := X_injective (congrArg Prod.snd e')
  have hin : ¬IsInnerEdge κ (L.marking'.toMark l) := fun hin => by
    rw [← h.marks_eq_none_iff, (PEquiv.eq_some_iff _).2 hl] at hin
    cases hin
  obtain ⟨⟨a, ha, hal⟩, ⟨b, hb, hbm⟩⟩ := (ht.isLeast.symm j l m hj e).resolve_left hne
  have key : ∀ (x : L.marking'.InternalMark) (q : Bool) (a : L.marking'.End),
      ¬IsInnerEdge κ (L.marking'.toMark x) → L.marking'.endVariable (.inr (j, q)) = X x →
      L.symm.IsInnerEnd a → L.marking'.endVariable a = X x →
        ∃ y, κ.symm y.1 = none ∧ L.marking'.toMark x = markAt D' y ∧
          isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl y) = !q := by
    rintro x q (y | ⟨i', q'⟩) hx hjx ha hax
    · refine ⟨y, h.crossings_eq ▸ ha, LinkMarking.toMark_of_slotVariable hax, ?_⟩
      by_contra hq
      have := (L.marking'.existsUnique_end L.circleMarks_pos' x q).unique
        (y₁ := .inl y) (y₂ := .inr (j, q)) ⟨hax, by
          show isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl y) = q
          cases q <;> simpa using hq⟩ ⟨hjx, rfl⟩
      cases this
    · refine absurd ?_ hx
      obtain ⟨u, v, e₁, huv⟩ := L.marking'.exists_arc_eq i'
      have hv := h.isInnerEdge_of_arc i' u v ha e₁
      cases q'
      · obtain rfl : v = x := X_injective ((congrArg Prod.snd e₁).symm.trans hax)
        exact hv
      · obtain rfl : u = x := X_injective ((congrArg Prod.fst e₁).symm.trans hax)
        exact huv ▸ hv
  obtain ⟨y, hy, hly, hys⟩ := key l false a hin (congrArg Prod.snd e) ha hal
  obtain ⟨z, hz, hmz, hzs⟩ := key m true b (hto ▸ hin) (congrArg Prod.fst e) hb hbm
  exact hin (hly ▸ isInnerEdge_of_markAt_eq hy hz (hmz.symm.trans (hto.trans hly)) hys hzs)

section Counts

variable {L : DiagramMatching D D'} (ht : L.IsTight) (h : L.IsFilled κ C)
include ht h

/-- Matched marks on the second diagram are determined by their edge or circle. -/
lemma IsTight.eq_of_toMark_eq {m l : L.marking'.InternalMark}
    (hml : L.marking'.toMark m = L.marking'.toMark l) : m = l :=
  LinkMarking.eq_of_toMark_eq_of_loops (fun _ _ _ => ht.arc_loop h) L.circleMarks_pos' hml

/-- A matched mark is at a slot on both diagrams or has a loop on both. -/
theorem IsTight.slot_or_loop {a : L.marking.InternalMark} {a' : L.marking'.InternalMark}
    (ha : a' ∈ L.marks a) :
    (∃ c c' k, c' ∈ κ c ∧ L.marking.slotVariable (c, k) = X a ∧
      L.marking'.slotVariable (c', k) = X a') ∨
    ∃ j j', j' ∈ L.arcs j ∧ L.marking.arcs.get j = (X a, X a) ∧
      L.marking'.arcs.get j' = (X a', X a') := by
  have hin : ¬IsInnerEdge κ (L.marking'.toMark a') := fun hin => by
    rw [← h.marks_eq_none_iff, (PEquiv.eq_some_iff _).2 ha] at hin
    cases hin
  have harc : ∀ (j' : Fin L.marking'.arcs.length) (q : Bool),
      L.marking'.endVariable (.inr (j', q)) = X a' →
      ∃ j j', j' ∈ L.arcs j ∧ L.marking.arcs.get j = (X a, X a) ∧
        L.marking'.arcs.get j' = (X a', X a') := by
    intro j' q hj
    obtain ⟨u, v, e, -⟩ := L.marking'.exists_arc_eq j'
    obtain rfl := ht.arc_loop h e
    obtain rfl : v = a' := by
      cases q
      · exact X_injective ((congrArg Prod.snd e).symm.trans hj)
      · exact X_injective ((congrArg Prod.fst e).symm.trans hj)
    obtain ⟨j, hj'⟩ := Option.ne_none_iff_exists'.1 fun hn =>
      hin (h.isInnerEdge_of_arc j' v v hn e)
    have hj'' : j' ∈ L.arcs j := (PEquiv.eq_some_iff _).1 hj'
    obtain ⟨m, m', l, l', hm, hl, e₁, e₂⟩ := L.arc_eq j j' hj''
    rw [e] at e₂
    obtain rfl : v = m' := X_injective (congrArg Prod.fst e₂)
    obtain rfl : v = l' := X_injective (congrArg Prod.snd e₂)
    obtain rfl : m = a := PEquiv.inj L.marks hm ha
    obtain rfl : l = m := PEquiv.inj L.marks hl ha
    exact ⟨j, j', hj'', e₁, e⟩
  have hslot : ∀ y : Fin D'.numCrossings × Fin 4, L.marking'.slotVariable y = X a' →
      κ.symm y.1 ≠ none → ∃ c c' k, c' ∈ κ c ∧ L.marking.slotVariable (c, k) = X a ∧
        L.marking'.slotVariable (c', k) = X a' := by
    intro y hy hn
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
    have hc' : y.1 ∈ κ c := (PEquiv.eq_some_iff _).1 hc
    obtain ⟨m, m', hm, e₁, e₂⟩ := L.slot_eq c y.1 (h.crossings_eq ▸ hc') y.2
    obtain rfl : m' = a' := X_injective (e₂.symm.trans hy)
    obtain rfl : m = a := PEquiv.inj L.marks hm ha
    exact ⟨c, y.1, y.2, hc', e₁, e₂⟩
  obtain ⟨(y | ⟨j', q⟩), ⟨hv, hq⟩, -⟩ := L.marking'.existsUnique_end L.circleMarks_pos' a' true
  swap
  · exact .inr (harc j' q hv)
  obtain ⟨(z | ⟨j', q⟩), ⟨hv', hq'⟩, -⟩ := L.marking'.existsUnique_end L.circleMarks_pos' a' false
  swap
  · exact .inr (harc j' q hv')
  refine .inl ?_
  by_cases hy : κ.symm y.1 = none
  · refine hslot z hv' fun hz => hin ?_
    rw [LinkMarking.toMark_of_slotVariable hv]
    exact isInnerEdge_of_markAt_eq hy hz ((LinkMarking.toMark_of_slotVariable hv').symm.trans
      (LinkMarking.toMark_of_slotVariable hv)) hq hq'
  · exact hslot y hv hy

/-- An arc of the first diagram is a loop, or it is inside and joins two slots. -/
theorem IsTight.loop_or_slots {j : Fin L.marking.arcs.length} {m l : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X m, X l)) :
    l = m ∨ L.arcs j = none ∧ (∃ y, L.marking.slotVariable y = X m) ∧
      ∃ y, L.marking.slotVariable y = X l := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  have hj : L.arcs j = none := by
    by_contra hj
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨u, u', v, v', hu, hv, e₁, e₂⟩ := L.arc_eq j j' hj'
    obtain rfl := ht.arc_loop h e₂
    obtain ⟨hmu, hlv⟩ := Prod.mk.inj (e.symm.trans e₁)
    exact hne ((X_injective hlv).trans ((PEquiv.inj L.marks hv hu).trans (X_injective hmu).symm))
  have key : ∀ x (q : Bool), L.marks x ≠ none → L.marking.endVariable (.inr (j, q)) = X x →
      ∃ y, L.marking.slotVariable y = X x := by
    intro x q hx hv
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hx
    rcases ht.slot_or_loop h hx' with ⟨c, -, k, -, hc, -⟩ | ⟨i, -, -, hi, -⟩
    · exact ⟨_, hc⟩
    · have : (.inr (i, q) : L.marking.End) = .inr (j, q) :=
        (L.marking.existsUnique_end L.circleMarks_pos x q).unique
          ⟨by cases q; exacts [congrArg Prod.snd hi, congrArg Prod.fst hi], rfl⟩ ⟨hv, rfl⟩
      obtain rfl : i = j := congrArg Prod.fst (Sum.inr.inj this)
      obtain ⟨hm, hl⟩ := Prod.mk.inj (e.symm.trans hi)
      exact absurd ((X_injective hl).trans (X_injective hm).symm) hne
  obtain ⟨hl, hm⟩ := (ht.inner j l m hj e).resolve_left hne
  exact ⟨hj, key m true hm (congrArg Prod.fst e), key l false hl (congrArg Prod.snd e)⟩

/-- Each circle of the first diagram has one mark. -/
theorem IsTight.circleMarks_eq_one (f : Fin D.numFreeCircles) : L.marking.circleMarks f = 1 := by
  by_contra hne
  obtain ⟨j, k, l, hj, hkl⟩ := L.marking.exists_arc_of_circleMarks (L.circleMarks_pos f) hne
  rcases ht.loop_or_slots h hj with e | ⟨-, ⟨y, hy⟩, -⟩
  · exact hkl (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2).symm
  · obtain ⟨x, i, hi⟩ := L.marking.exists_slotVariable_eq y
    exact Sum.inl_ne_inr (X_injective (hi.symm.trans hy))

/-- Each edge of the first diagram has one or two marks. -/
theorem IsTight.edgeMarks_le_two (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) :
    L.marking.edgeMarks x ≤ 2 := by
  by_contra hlt
  obtain ⟨j, hj⟩ := L.marking.exists_arc_of_edgeMarks (x := x) (i := 0) (by omega)
  rcases ht.loop_or_slots h hj with e | ⟨-, ⟨y, hy⟩, -⟩
  · simp at e
  by_cases hs : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true
  · rw [L.marking.slotVariable_of_isSource hs] at hy
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj (X_injective hy))
    simpa using congrArg Fin.val (eq_of_heq h₂)
  · obtain ⟨hs', -⟩ := L.marking.exists_slotVariable_of_not_isSource hs
    rw [L.marking.slotVariable_of_not_isSource hs ⟨_, hs'⟩ rfl] at hy
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj (X_injective hy))
    have := congrArg Fin.val (eq_of_heq h₂)
    simp only at this
    omega

/-- On a circle of the first diagram there is only one mark. -/
lemma IsTight.eq_of_toMark_eq_inr {m l : L.marking.InternalMark} {f : Fin D.numFreeCircles}
    (hm : L.marking.toMark m = .inr f) (hl : L.marking.toMark l = .inr f) : m = l := by
  have h₁ := ht.circleMarks_eq_one h f
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨g, k⟩
  · cases hm
  · exact i.elim0
  · obtain rfl : g = f := Sum.inr.inj hm
    rcases l with ⟨⟨z | i, hz⟩, k'⟩ | ⟨g', k'⟩
    · cases hl
    · exact i.elim0
    · obtain rfl : g' = g := Sum.inr.inj hl
      rw [show k = k' from Fin.ext (by have := k.2; have := k'.2; omega)]

/-- An edge of the first diagram has one mark just when its ends are those of one edge of the
second. -/
theorem IsTight.edgeMarks_eq_one_iff (hκ : ∀ c, κ c ≠ none) (y : Fin D.numCrossings × Fin 4)
    (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    L.marking.edgeMarks ⟨.inl y, hy⟩ = 1 ↔ ∀ c' d', c' ∈ κ y.1 → d' ∈ κ (D.edge y).1 →
      markAt D' (c', y.2) = markAt D' (d', (D.edge y).2) := by
  obtain ⟨c', hc⟩ := Option.ne_none_iff_exists'.1 (hκ y.1)
  obtain ⟨d', hd⟩ := Option.ne_none_iff_exists'.1 (hκ (D.edge y).1)
  obtain ⟨a, a', ha, e₁, e₂⟩ := L.slot_eq y.1 c' (h.crossings_eq ▸ hc) y.2
  obtain ⟨b, b', hb, e₃, e₄⟩ := L.slot_eq (D.edge y).1 d' (h.crossings_eq ▸ hd) (D.edge y).2
  rw [L.marking.edgeMarks_eq_one_iff hy, eq_comm, show L.marking.slotVariable y = X a from e₁,
    show L.marking.slotVariable (D.edge y) = X b from e₃, X_injective.eq_iff]
  constructor
  · rintro rfl c'' d'' hc' hd'
    obtain rfl : c' = c'' := Option.some.inj (hc.symm.trans hc')
    obtain rfl : d' = d'' := Option.some.inj (hd.symm.trans hd')
    obtain rfl : a' = b' := Option.some.inj (ha.symm.trans hb)
    exact (LinkMarking.toMark_of_slotVariable e₂).symm.trans
      (LinkMarking.toMark_of_slotVariable e₄)
  · intro hcd
    obtain rfl := ht.eq_of_toMark_eq h ((LinkMarking.toMark_of_slotVariable e₂).trans
      ((hcd c' d' hc hd).trans (LinkMarking.toMark_of_slotVariable e₄).symm))
    exact PEquiv.inj L.marks ha hb

end Counts

/-- Tight filled matchings with one pair of markings have the same outside. -/
private lemma le_of_isTight {μ : LinkMarking D} {μ' : LinkMarking D'} {p p' q q'}
    {σ σ₂ : Fin D.numCrossings ≃. Fin D'.numCrossings}
    {τ τ₂ : μ.InternalMark ≃. μ'.InternalMark} {α α₂ : Fin μ.arcs.length ≃. Fin μ'.arcs.length}
    {a₁ a₂ a₃ b₁ b₂ b₃} (hC : ∀ i j k, C i k → C j k → i = j)
    (ht : IsTight (D := D) (D' := D') ⟨μ, μ', p, p', σ, τ, α, a₁, a₂, a₃⟩)
    (h : IsFilled (D := D) (D' := D') ⟨μ, μ', p, p', σ, τ, α, a₁, a₂, a₃⟩ κ C)
    (ht' : IsTight (D := D) (D' := D') ⟨μ, μ', q, q', σ₂, τ₂, α₂, b₁, b₂, b₃⟩)
    (h' : IsFilled (D := D) (D' := D') ⟨μ, μ', q, q', σ₂, τ₂, α₂, b₁, b₂, b₃⟩ κ C) :
    τ ≤ τ₂ ∧ α ≤ α₂ := by
  let M : DiagramMatching D D' := ⟨μ, μ', q, q', σ₂, τ₂, α₂, b₁, b₂, b₃⟩
  have hτ : τ ≤ τ₂ := by
    intro m m' hm
    rcases ht.slot_or_loop h hm with ⟨c, c', k, hc, e, e'⟩ | ⟨j, j', hj, e, e'⟩
    · obtain ⟨u, u', hu, f, f'⟩ := M.slot_eq c c' (h'.crossings_eq ▸ hc) k
      obtain rfl : u = m := X_injective (f.symm.trans e)
      obtain rfl : u' = m' := X_injective (f'.symm.trans e')
      exact hu
    · obtain ⟨i, hi⟩ := LinkMarking.exists_toMark_eq_inr_of_loop e
      obtain ⟨k, hk⟩ := LinkMarking.exists_toMark_eq_inr_of_loop e'
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun hn => by
        have hin := (h'.marks_eq_none_iff m').1 hn
        rw [show M.marking'.toMark m' = .inr k from hk] at hin
        exact hin
      have hu' : m' ∈ τ₂ u := (PEquiv.eq_some_iff _).1 hu
      rcases ht'.slot_or_loop h' hu' with ⟨c, c', k', hc, f, f'⟩ | ⟨j₂, j₂', hj₂, f, f'⟩
      · obtain ⟨x, hx⟩ := exists_markAt_eq (D := D') (c', k')
        have := hx.symm.trans ((LinkMarking.toMark_of_slotVariable f').symm.trans hk)
        cases this
      · obtain ⟨i₂, hi₂⟩ := LinkMarking.exists_toMark_eq_inr_of_loop f
        obtain rfl := hC i i₂ k (h.circle m m' i k hm hi hk) (h'.circle u m' i₂ k hu' hi₂ hk)
        obtain rfl : u = m := ht.eq_of_toMark_eq_inr h hi₂ hi
        exact hu'
  refine ⟨hτ, fun j j' hj => ?_⟩
  obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := a₃ j j' hj
  obtain rfl := ht.arc_loop h e'
  obtain rfl : m = l := PEquiv.inj τ hm hl
  obtain ⟨k, hk⟩ := LinkMarking.exists_toMark_eq_inr_of_loop e'
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun hn => by
    have hin := h'.isInnerEdge_of_arc j' l' l' hn e'
    rw [show M.marking'.toMark l' = .inr k from hk] at hin
    exact hin
  have hi' : j' ∈ α₂ i := (PEquiv.eq_some_iff _).1 hi
  obtain ⟨u, u', v, v', hu, hv, f, f'⟩ := b₃ i j' hi'
  rw [e'] at f'
  obtain rfl : l' = u' := X_injective (congrArg Prod.fst f')
  obtain rfl : l' = v' := X_injective (congrArg Prod.snd f')
  obtain rfl : u = m := PEquiv.inj τ₂ hu (hτ m l' hm)
  obtain rfl : v = u := PEquiv.inj τ₂ hv hu
  obtain rfl : i = j := μ.nodup_arcs.injective_get (f.trans e.symm)
  exact hi'

/-- **There is only one tight filled matching.** -/
theorem IsTight.eq_of_isFilled {L M : DiagramMatching D D'} (hκ : ∀ c, κ c ≠ none)
    (hC : ∀ i j k, C i k → C j k → i = j) (ht : L.IsTight) (h : L.IsFilled κ C)
    (ht' : M.IsTight) (h' : M.IsFilled κ C) : L = M := by
  have hmark : ∀ {E : LinkDiagram} {μ ν : LinkMarking E}, μ.edgeMarks = ν.edgeMarks →
      μ.circleMarks = ν.circleMarks → μ = ν := by
    rintro E ⟨a, b, c⟩ ⟨a', b', c'⟩ (rfl : a = a') (rfl : b = b')
    rfl
  have e : L.marking = M.marking := by
    refine hmark (funext fun x => ?_) (funext fun f =>
      (ht.circleMarks_eq_one h f).trans (ht'.circleMarks_eq_one h' f).symm)
    have hiff : L.marking.edgeMarks x = 1 ↔ M.marking.edgeMarks x = 1 := by
      obtain ⟨y | i, hy⟩ := x
      · exact (ht.edgeMarks_eq_one_iff h hκ y hy).trans
          (ht'.edgeMarks_eq_one_iff h' hκ y hy).symm
      · exact i.elim0
    have h₁ := ht.edgeMarks_le_two h x
    have h₂ := ht'.edgeMarks_le_two h' x
    have h₃ := L.marking.edgeMarks_pos_of_link x
    have h₄ := M.marking.edgeMarks_pos_of_link x
    omega
  have e' : L.marking' = M.marking' := hmark
    (funext fun x => (LinkMarking.edgeMarks_eq_one_of_loops (fun _ _ _ => ht.arc_loop h) x).trans
      (LinkMarking.edgeMarks_eq_one_of_loops (fun _ _ _ => ht'.arc_loop h') x).symm)
    (funext fun f => (LinkMarking.circleMarks_eq_one_of_loops (fun _ _ _ => ht.arc_loop h)
      L.circleMarks_pos' f).trans (LinkMarking.circleMarks_eq_one_of_loops
        (fun _ _ _ => ht'.arc_loop h') M.circleMarks_pos' f).symm)
  obtain ⟨μ, μ', p, p', σ, τ, α, a₁, a₂, a₃⟩ := L
  obtain ⟨ν, ν', q, q', σ₂, τ₂, α₂, b₁, b₂, b₃⟩ := M
  obtain rfl : μ = ν := e
  obtain rfl : μ' = ν' := e'
  obtain rfl : σ = σ₂ := h.crossings_eq.trans h'.crossings_eq.symm
  have h₁ := le_of_isTight hC ht h ht' h'
  have h₂ := le_of_isTight hC ht' h' ht h
  obtain rfl : τ = τ₂ := le_antisymm h₁.1 h₂.1
  obtain rfl : α = α₂ := le_antisymm h₁.2 h₂.2
  rfl

/-- What a chain map on the first matching induces, one on the second induces. -/
def Transfers (n : ℕ) (p : ZMod 2) (L M : DiagramMatching D D') : Prop :=
  ∀ {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {φ : GradedMap n D D'}, L.IsChainMap n p 0 f →
    L.Induces n 0 f φ → ∃ g, M.IsChainMap n p 0 g ∧ M.Induces n 0 g φ

section Transfers

variable {n : ℕ} {p : ZMod 2} {L M N : DiagramMatching D D'}

lemma Transfers.trans (h : Transfers n p L M) (h' : Transfers n p M N) : Transfers n p L N :=
  fun hf hφ => have ⟨_, hg, hgφ⟩ := h hf hφ; h' hg hgφ

lemma Refinement.transfers (R : L.Refinement M) : Transfers n p M L := fun hf hφ =>
  ⟨_, R.isChainMap_down hf, R.induces_down hf.1 hφ⟩

lemma Renamed.transfers (R : L.Renamed M) (hp : resolutionParity D + p = resolutionParity D') :
    Transfers n p L M := fun {_ φ} hf hφ =>
  have ⟨g, hg, hi, _⟩ := R.exists_push hf hp
  ⟨g, hg, hi φ hφ⟩

lemma InsideRefinement.transfers (R : InsideRefinement L M)
    (hp : resolutionParity D + p = resolutionParity D') : Transfers n p M L := fun {_ φ} hf hφ =>
  have ⟨_, hI, _⟩ := exists_isInclusion n R.addsInside
  have ⟨_, hI', _⟩ := exists_isInclusion n R.addsInside'
  have h := R.isCarriage hI hI'
  ⟨_, h.isChainMap hf, h.induces hf hp φ hφ⟩

end Transfers

/-- **What chain maps induce is induced on a tight filled matching**, if no arc of the second
diagram is inside. -/
theorem exists_isTight_isFilled {n : ℕ} {p : ZMod 2} {L : DiagramMatching D D'}
    (harc : ∀ j', L.arcs.symm j' ≠ none)
    (hC : ∀ m m' i k, m' ∈ L.marks m → L.marking.toMark m = .inr i →
      L.marking'.toMark m' = .inr k → C i k)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ W : DiagramMatching D D', W.IsTight ∧ W.IsFilled L.crossings C ∧ Transfers n p L W ∧
      Transfers n p L.symm W.symm := by
  let τ : L.marking.InternalMark ≃. L.marking'.InternalMark := pequivOfRelation
    (fun m m' => m' ∈ L.marks m ∧ ¬IsInnerEdge L.crossings (L.marking'.toMark m'))
    (fun h h' => Option.some.inj (h.1.symm.trans h'.1)) (fun h h' => PEquiv.inj L.marks h.1 h'.1)
  have hτ : ∀ {m m'}, m' ∈ τ m ↔
      m' ∈ L.marks m ∧ ¬IsInnerEdge L.crossings (L.marking'.toMark m') := mem_pequivOfRelation _ _
  let α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length := pequivOfRelation
    (fun j j' => j' ∈ L.arcs j ∧ ∀ m l, L.marking'.arcs.get j' = (X m, X l) →
      ¬IsInnerEdge L.crossings (L.marking'.toMark l))
    (fun h h' => Option.some.inj (h.1.symm.trans h'.1)) (fun h h' => PEquiv.inj L.arcs h.1 h'.1)
  have hα : ∀ {j j'}, j' ∈ α j ↔ j' ∈ L.arcs j ∧ ∀ m l, L.marking'.arcs.get j' = (X m, X l) →
      ¬IsInnerEdge L.crossings (L.marking'.toMark l) := mem_pequivOfRelation _ _
  have hslot : ∀ c c', c' ∈ L.crossings c → ∀ k : Fin 4, ∃ m m', m' ∈ τ m ∧
      L.marking.slotVariable (c, k) = X m ∧ L.marking'.slotVariable (c', k) = X m' := by
    intro c c' hc k
    obtain ⟨m, m', hm, e, e'⟩ := L.slot_eq c c' hc k
    refine ⟨m, m', hτ.2 ⟨hm, fun hin => ?_⟩, e, e'⟩
    have hin' := (isInnerEdge_markAt (κ := L.crossings) (c', k)).1
      (LinkMarking.toMark_of_slotVariable e' ▸ hin)
    rw [(PEquiv.eq_some_iff _).2 hc] at hin'
    cases hin'.1
  have harc' : ∀ j j', j' ∈ α j → ∃ m m' l l', m' ∈ τ m ∧ l' ∈ τ l ∧
      L.marking.arcs.get j = (X m, X l) ∧ L.marking'.arcs.get j' = (X m', X l') := by
    intro j j' hj
    obtain ⟨hj₁, hj₂⟩ := hα.1 hj
    obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := L.arc_eq j j' hj₁
    obtain ⟨a, b, e₁, hab⟩ := L.marking'.exists_arc_eq j'
    rw [e'] at e₁
    obtain rfl : m' = a := X_injective (congrArg Prod.fst e₁)
    obtain rfl : l' = b := X_injective (congrArg Prod.snd e₁)
    have hin := hj₂ m' l' e'
    exact ⟨m, m', l, l', hτ.2 ⟨hm, hab ▸ hin⟩, hτ.2 ⟨hl, hin⟩, e, e'⟩
  let L₁ := L.restrict L.crossings τ α le_rfl hslot harc'
  have h₁ : L₁.IsFilled L.crossings C := by
    refine ⟨rfl, fun m' => ⟨fun hm => ?_, fun hm => ?_⟩, fun j' m l hj e => ?_,
      fun m m' i k hm => hC m m' i k (hτ.1 hm).1⟩
    · by_contra hin
      suffices h : L.marks.symm m' ≠ none by
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
        have : x ∈ L₁.marks.symm m' :=
          (PEquiv.mem_iff_mem _).2 (hτ.2 ⟨(PEquiv.eq_some_iff _).1 hx, hin⟩)
        rw [hm] at this
        cases this
      intro hn
      have key : ∀ q, ∃ y, L.crossings.symm y.1 = none ∧ L.marking'.toMark m' = markAt D' y ∧
          isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl y) = q := by
        intro q
        obtain ⟨(y | ⟨j', q'⟩), ⟨hv, hq⟩, -⟩ :=
          L.marking'.existsUnique_end L.circleMarks_pos' m' q
        · refine ⟨y, ?_, LinkMarking.toMark_of_slotVariable hv, hq⟩
          by_contra hy
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hy
          obtain ⟨u, u', hu, -, e'⟩ := L.slot_eq c y.1 ((PEquiv.eq_some_iff _).1 hc) y.2
          obtain rfl : u' = m' := X_injective (e'.symm.trans hv)
          rw [(PEquiv.eq_some_iff _).2 hu] at hn
          cases hn
        · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (harc j')
          obtain ⟨u, u', v, v', hu, hv', -, e'⟩ := L.arc_eq j j' ((PEquiv.eq_some_iff _).1 hj)
          cases q'
          · obtain rfl : v' = m' := X_injective ((congrArg Prod.snd e').symm.trans hv)
            rw [(PEquiv.eq_some_iff _).2 hv'] at hn
            cases hn
          · obtain rfl : u' = m' := X_injective ((congrArg Prod.fst e').symm.trans hv)
            rw [(PEquiv.eq_some_iff _).2 hu] at hn
            cases hn
      obtain ⟨y, hy, hmy, hys⟩ := key true
      obtain ⟨z, hz, hmz, hzs⟩ := key false
      exact hin (hmy ▸ isInnerEdge_of_markAt_eq hy hz (hmz.symm.trans hmy) hys hzs)
    · rw [Option.eq_none_iff_forall_ne_some]
      intro x hx
      exact (hτ.1 ((PEquiv.eq_some_iff _).1 hx)).2 hm
    · by_contra hin
      obtain ⟨j, hj'⟩ := Option.ne_none_iff_exists'.1 (harc j')
      have : j ∈ L₁.arcs.symm j' := (PEquiv.mem_iff_mem _).2 (hα.2
        ⟨(PEquiv.eq_some_iff _).1 hj', fun u v e' => by
          rw [show L.marking'.arcs.get j' = (X m, X l) from e] at e'
          obtain rfl : l = v := X_injective (congrArg Prod.snd e')
          exact hin⟩)
      rw [hj] at this
      cases this
  have hm : τ ≤ L.marks := fun m m' h => (hτ.1 h).1
  have ha : α ≤ L.arcs := fun j j' h => (hα.1 h).1
  have hp' : resolutionParity D' + p = resolutionParity D := by
    rw [← hp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hm' : τ.symm ≤ L.symm.marks := fun m' m h =>
    (PEquiv.mem_iff_mem L.marks).2 (hm m m' ((PEquiv.mem_iff_mem τ).1 h))
  have ha' : α.symm ≤ L.symm.arcs := fun j' j h =>
    (PEquiv.mem_iff_mem L.arcs).2 (ha j j' ((PEquiv.mem_iff_mem α).1 h))
  have hP : IsInherited fun N => N.IsFilled L.crossings C ∧ Transfers n p L N ∧
      Transfers n p L.symm N.symm :=
    ⟨fun R ⟨h, h₁, h₂⟩ => ⟨R.insideComparison.isFilled h, h₁.trans R.transfers,
      h₂.trans R.symm.transfers⟩,
    fun R ⟨h, h₁, h₂⟩ => ⟨R.isFilled h, h₁.trans (R.transfers hp), h₂.trans (R.symm.transfers hp')⟩,
    fun Q ⟨h, h₁, h₂⟩ => ⟨Q.insideComparison.isFilled h, h₁.trans (Q.transfers hp),
      h₂.trans (Q.symm.transfers hp')⟩⟩
  exact hP.exists_isTight (L := L₁)
    ⟨h₁, fun {f _} hf hφ => ⟨f, hf.restrict hm ha, hφ⟩, fun {f _} hf hφ =>
      ⟨f, hf.restrict (L := L.symm) (σ := L.crossings.symm) (hσ := le_rfl)
        (hslot := L₁.symm.slot_eq) (harc := L₁.symm.arc_eq) hm' ha', hφ⟩⟩

section Source

variable {L : DiagramMatching D D'}

/-- An end inside on the second diagram of a tight filled matching is a slot. -/
lemma IsTight.exists_slot (ht : L.IsTight) (h : L.IsFilled κ C) {m' : L.marking'.InternalMark}
    {q : Bool} (hq : L.symm.IsInnerAt m' q) :
    ∃ y, κ.symm y.1 = none ∧ L.marking'.slotVariable y = X m' ∧
      isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl y) = q := by
  obtain ⟨y | ⟨j, b⟩, he, hv, hi⟩ := hq
  · exact ⟨y, h.crossings_eq ▸ he, hv, hi⟩
  · exfalso
    obtain ⟨m, l, e, -⟩ := L.marking'.exists_arc_eq j
    obtain rfl := ht.arc_loop h e
    obtain ⟨k, hk⟩ := LinkMarking.exists_toMark_eq_inr_of_loop e
    have hin := h.isInnerEdge_of_arc j l l he e
    rw [hk] at hin
    exact hin

/-- A matched mark of a tight filled matching has at most one end inside. -/
lemma IsTight.not_isInnerAt (ht : L.IsTight) (h : L.IsFilled κ C) {m : L.marking.InternalMark}
    (hm : L.marks m ≠ none) : ¬ (L.IsInnerAt m true ∧ L.IsInnerAt m false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 hm
  obtain ⟨y, hy, hv, hys⟩ := ht.exists_slot h ((L.isInnerAt_iff hm' true).2 h₁)
  obtain ⟨z, hz, hw, hzs⟩ := ht.exists_slot h ((L.isInnerAt_iff hm' false).2 h₂)
  have hn := (h.marks_eq_none_iff m').2 (LinkMarking.toMark_of_slotVariable hv ▸
    isInnerEdge_of_markAt_eq hy hz ((LinkMarking.toMark_of_slotVariable hw).symm.trans
      (LinkMarking.toMark_of_slotVariable hv)) hys hzs)
  rw [(PEquiv.eq_some_iff _).2 hm'] at hn
  cases hn

/-- The boundary of a tight filled matching has different marks. -/
theorem IsTight.hasDistinctBoundary (ht : L.IsTight) (h : L.IsFilled κ C) :
    L.HasDistinctBoundary := by
  intro e e' m m' hm he he'
  have hin : ∀ e : {y : Fin D.numCrossings × Fin 4 // L.crossings y.1 = none} ⊕
      {j : Fin L.marking.arcs.length // L.arcs j = none} × Bool,
      L.IsInnerEnd (e.map Subtype.val (Prod.map Subtype.val id)) := by
    rintro (y | ⟨j, q⟩)
    exacts [y.2, j.2]
  rw [L.innerEnd_eq_endVariable] at he he'
  have hinj : Function.Injective (Sum.map (Subtype.val (p := fun y : Fin D.numCrossings × Fin 4 =>
      L.crossings y.1 = none)) (Prod.map (Subtype.val (p := fun j => L.arcs j = none))
        (id : Bool → Bool))) :=
    Subtype.val_injective.sumMap (Subtype.val_injective.prodMap Function.injective_id)
  by_cases hq : L.marking.isIncoming (e.map Subtype.val (Prod.map Subtype.val id)) =
      L.marking.isIncoming (e'.map Subtype.val (Prod.map Subtype.val id))
  · exact hinj ((L.marking.existsUnique_end L.circleMarks_pos m _).unique ⟨he, hq⟩ ⟨he', rfl⟩)
  · refine absurd ?_ (ht.not_isInnerAt h (m := m) (by rw [hm]; simp))
    have h₁ : L.IsInnerAt m _ := ⟨_, hin e, he, rfl⟩
    have h₂ : L.IsInnerAt m _ := ⟨_, hin e', he', rfl⟩
    revert h₁ h₂ hq
    generalize L.marking.isIncoming (e.map Subtype.val (Prod.map Subtype.val id)) = q
    generalize L.marking.isIncoming (e'.map Subtype.val (Prod.map Subtype.val id)) = q'
    cases q <;> cases q' <;> simp +contextual

/-- The ends of an arc inside. -/
lemma isInnerAt_ends {j : Fin L.marking.arcs.length} (hj : L.arcs j = none)
    {a b : L.marking.InternalMark} (e : L.marking.arcs.get j = (X b, X a)) :
    L.IsInnerAt b true ∧ L.IsInnerAt a false :=
  ⟨⟨.inr (j, true), hj, congrArg Prod.fst e, rfl⟩, ⟨.inr (j, false), hj, congrArg Prod.snd e, rfl⟩⟩

/-- An arc inside on the first diagram of a tight filled matching is a loop at a mark inside, or
joins two matched marks. -/
theorem IsTight.loop_or_strand (ht : L.IsTight) (h : L.IsFilled κ C)
    {j : Fin L.marking.arcs.length} (hj : L.arcs j = none) {a b : L.marking.InternalMark}
    (e : L.marking.arcs.get j = (X b, X a)) :
    a = b ∧ L.marks a = none ∨ a ≠ b ∧ L.marks a ≠ none ∧ L.marks b ≠ none := by
  by_cases hab : a = b
  · subst hab
    refine .inl ⟨rfl, ?_⟩
    by_contra hn
    exact ht.not_isInnerAt h hn (isInnerAt_ends hj e)
  · exact .inr ⟨hab, (ht.inner j a b hj e).resolve_left hab⟩

/-- Where all crossings of the first diagram are matched, a mark inside is the one mark of a loop
inside. -/
theorem IsTight.exists_loop (ht : L.IsTight) (h : L.IsFilled κ C) (hκ : ∀ c, κ c ≠ none)
    {m : L.marking.InternalMark} (hm : L.marks m = none) :
    ∃ j, L.arcs j = none ∧ L.marking.arcs.get j = (X m, X m) := by
  obtain ⟨e, ⟨he, hq⟩, -⟩ := L.marking.existsUnique_end L.circleMarks_pos m true
  have hin : L.IsInnerEnd e := by
    by_contra hn
    obtain ⟨-, m', hm', -⟩ := L.exists_end_of_not_isInnerEnd hn he
    rw [hm'] at hm
    cases hm
  rcases e with y | ⟨j, b⟩
  · exact absurd (h.crossings_eq ▸ hin) (hκ y.1)
  · obtain rfl : b = true := hq
    obtain ⟨b, a, e, -⟩ := L.marking.exists_arc_eq j
    obtain rfl : b = m := X_injective ((congrArg Prod.fst e).symm.trans he)
    rcases ht.loop_or_strand h hin e with ⟨rfl, -⟩ | ⟨-, -, hb⟩
    · exact ⟨j, hin, e⟩
    · exact absurd hm hb

/-- Each strand inside a tight filled matching contains an arc inside another matching with the same
crossings, if this has neither marks inside on the first diagram nor arcs inside on the second. -/
theorem IsTight.exists_injection (ht : L.IsTight) (h : L.IsFilled κ C) (hκ : ∀ c, κ c ≠ none)
    {M : DiagramMatching D D'} (hM : M.crossings = κ) (harc : ∀ j', M.arcs.symm j' ≠ none) :
    ∃ φ : {j : Fin L.marking.arcs.length // L.arcs j = none ∧
        (L.marking.arcs.get j).1 ≠ (L.marking.arcs.get j).2} →
      {i : Fin M.marking.arcs.length // M.arcs i = none}, Function.Injective φ := by
  have key : ∀ j : {j : Fin L.marking.arcs.length // L.arcs j = none ∧
      (L.marking.arcs.get j).1 ≠ (L.marking.arcs.get j).2},
      ∃ i : {i : Fin M.marking.arcs.length // M.arcs i = none}, ∃ a a' y b b', a' ∈ L.marks a ∧
        (L.marking.arcs.get j.1).2 = X a ∧ L.marking'.slotVariable y = X a' ∧
        isSource (VirtualTangleDiagram.ofLinkDiagram D') (.inl y) = false ∧ b' ∈ M.marks b ∧
        M.marking'.slotVariable y = X b' ∧ (M.marking.arcs.get i.1).2 = X b := by
    rintro ⟨j, hj, hne⟩
    obtain ⟨b₀, a, e, -⟩ := L.marking.exists_arc_eq j
    obtain ⟨-, ha, -⟩ := (ht.loop_or_strand h hj e).resolve_left fun hab => hne (by rw [e, hab.1])
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨y, hy, hv, hys⟩ :=
      ht.exists_slot h ((L.isInnerAt_iff ha' false).2 (isInnerAt_ends hj e).2)
    obtain ⟨x, k, hb'⟩ := M.marking'.exists_slotVariable_eq y
    set b' : M.marking'.InternalMark := .inl ⟨x, k⟩
    have hin : M.symm.IsInnerAt b' false :=
      ⟨.inl y, show M.crossings.symm y.1 = none from hM ▸ hy, hb', hys⟩
    obtain ⟨b, hb⟩ : ∃ b, b' ∈ M.marks b := by
      obtain ⟨e', ⟨he', hq⟩, -⟩ := M.marking'.existsUnique_end M.circleMarks_pos' b' true
      by_contra hn
      have hin' : M.symm.IsInnerEnd e' := by
        by_contra hn'
        obtain ⟨-, b, hb, -⟩ := M.symm.exists_end_of_not_isInnerEnd hn' he'
        exact hn ⟨b, (PEquiv.mem_iff_mem M.marks).1 hb⟩
      rcases e' with z | ⟨j', q⟩
      · have hz : κ.symm z.1 = none := hM ▸ hin'
        have hn' := (h.marks_eq_none_iff a').2 <| by
          rw [LinkMarking.toMark_of_slotVariable hv, ← LinkMarking.toMark_of_slotVariable hb',
            LinkMarking.toMark_of_slotVariable he']
          exact isInnerEdge_of_markAt_eq hz hy ((LinkMarking.toMark_of_slotVariable hb').symm.trans
            (LinkMarking.toMark_of_slotVariable he')) hq hys
        rw [(PEquiv.eq_some_iff _).2 ha'] at hn'
        cases hn'
      · exact harc j' hin'
    obtain ⟨z | ⟨i, q⟩, hi, hvi, hqi⟩ := (M.isInnerAt_iff hb false).1 hin
    · exact absurd (hM ▸ hi) (hκ z.1)
    · obtain rfl : q = false := hqi
      exact ⟨⟨i, hi⟩, a, a', y, b, b', ha', congrArg Prod.snd e, hv, hys, hb, hb', hvi⟩
  choose φ hφ using key
  refine ⟨φ, fun j₁ j₂ hj => ?_⟩
  obtain ⟨a₁, a₁', y₁, b₁, b₁', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hφ j₁
  obtain ⟨a₂, a₂', y₂, b₂, b₂', k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := hφ j₂
  obtain rfl : b₁ = b₂ := X_injective (h₇.symm.trans (hj ▸ k₇))
  obtain rfl : b₁' = b₂' := Option.some.inj (h₅.symm.trans k₅)
  obtain rfl : y₁ = y₂ := Sum.inl_injective
    ((M.marking'.existsUnique_end M.circleMarks_pos' b₁' false).unique ⟨h₆, h₄⟩ ⟨k₆, k₄⟩)
  obtain rfl : a₁' = a₂' := X_injective (h₃.symm.trans k₃)
  obtain rfl : a₁ = a₂ := PEquiv.inj L.marks h₁ k₁
  exact Subtype.ext (L.marking.arc_ext (h₂.trans k₂.symm))

end Source

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
