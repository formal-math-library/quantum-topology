import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.ShorterRun

/-!
# The edges of the diagram of a moved run

The code of a Gauss diagram joins the slots of visits that follow one another in its word. When a
run is taken off a diagram and laid over other edges, the old crossings off the run keep their
slots, the edges that the run passes now lead through the new crossings, and the strands that
passed under the run go on as if it had not been there.

The lower strand at a new crossing comes from the slot beside which the run passes, or leads to it.

## Main definitions and results

* `RefinedNotions.PassMove.slotAt`: a slot of a crossing that is given by its name.
* `RefinedNotions.PassMove.IsOfWord.edgeFun_slotAt`: visits that follow one another are joined.
* `RefinedNotions.PassMove.oldAt`, `RefinedNotions.PassMove.newAt`: the slots of the old diagram in the
  new one, and those of the new crossings.
* `RefinedNotions.PassMove.edgeFun_oldAt`, `RefinedNotions.PassMove.edgeFun_oldAt_of_mem`,
  `RefinedNotions.PassMove.edgeFun_newAt_one`, `RefinedNotions.PassMove.edgeFun_newAt_two`,
  `RefinedNotions.PassMove.edgeFun_newAt_three`, `RefinedNotions.PassMove.edgeFun_newAt_last`: the edges.
-/

open Canon

namespace RefinedNotions.PassMove

/-- Three visits follow one another when the first two and the last two do. -/
theorem infix_three {α : Type*} {l : List α} (hl : l.Nodup) {a b c : α} (h : [a, b] <:+: l)
    (h' : [b, c] <:+: l) : [a, b, c] <:+: l := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', e⟩ := h'
  have e' : (p ++ [a]) ++ b :: q = p' ++ b :: c :: q' := by simpa using e.symm
  have hl' : ((p ++ [a]) ++ b :: q).Nodup := by simpa using hl
  rw [List.nodup_append, List.nodup_cons] at hl'
  obtain ⟨-, -, rfl⟩ := (List.append_cons_inj_of_notMem
    (fun hb => hl'.2.2 b hb b (by simp) rfl) hl'.2.1.1).1 e'
  exact ⟨p, q', by simp⟩

variable {D : LinkDiagram} {run : List (Fin D.numCrossings)}
  {rest : List (Fin D.numCrossings × Bool)} {F : List (Fin D.numCrossings × Fin 4)}
  {G : GaussDiagram} {e : Fin G.numArrows → Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4}
  {x z : Fin D.numCrossings × Fin 4}

/-- Opposite slots belong to the same visit. -/
theorem visitOfSlot_opposite (x : Fin D.numCrossings × Fin 4) :
    D.visitOfSlot (D.opposite x) = D.visitOfSlot x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> rfl

/-- Two slots are joined by an edge, or by a strand that passes under the run on its way. -/
def IsJoined (D : LinkDiagram) (run : List (Fin D.numCrossings))
    (x z : Fin D.numCrossings × Fin 4) : Prop :=
  D.edge x = z ∨ ∃ c ∈ run, D.visitOfSlot (D.edge x) = (c, false) ∧
    D.opposite (D.edge x) = D.edge z

/-- Joined slots may be exchanged. -/
theorem IsJoined.symm (h : IsJoined D run x z) : IsJoined D run z x := by
  rcases h with rfl | ⟨c, hc, hx, hxz⟩
  · exact .inl (D.edge_edge x)
  · exact .inr ⟨c, hc, by rw [← hxz, visitOfSlot_opposite, hx], by
      rw [← hxz, D.opposite_involutive]⟩

/-- The strand leaves one of two joined slots and enters at the other one. -/
theorem IsJoined.isOutgoing (h : IsJoined D run x z) : D.isOutgoing z = !D.isOutgoing x := by
  rcases h with rfl | ⟨c, hc, hx, hxz⟩
  · exact D.isOutgoing_edge x
  · rw [← Bool.not_inj_iff, ← D.isOutgoing_edge, ← hxz, D.isOutgoing_opposite, D.isOutgoing_edge]

/-- The visits near a crossing that the strand leaves by a given slot. -/
theorem visitsNear_of_isOutgoing (ho : D.isOutgoing x = true) (hx : x.1 ∉ run) :
    ∃ p, visitsNear D run F (D.visitOfSlot x) =
      p ++ ((.inl x.1, (D.visitOfSlot x).2) :: lowerVisit D F x) :=
  ⟨lowerVisit D F (x.1, D.inSlot x.1 (D.visitOfSlot x).2), by
    rw [visitsNear, D.outSlot_visitOfSlot ho, if_neg (by exact hx)]
    simp [LinkDiagram.visitOfSlot]⟩

/-- The visits near a crossing that the strand enters by a given slot. -/
theorem visitsNear_of_not_isOutgoing (ho : D.isOutgoing x = false) (hx : x.1 ∉ run) :
    ∃ p, visitsNear D run F (D.visitOfSlot x) =
      lowerVisit D F x ++ (.inl x.1, (D.visitOfSlot x).2) :: p :=
  ⟨lowerVisit D F (x.1, D.outSlot x.1 (D.visitOfSlot x).2), by
    rw [visitsNear, D.inSlot_visitOfSlot ho, if_neg (by exact hx)]
    simp [LinkDiagram.visitOfSlot]⟩

/-- When the run is taken off, the strand goes on from one slot to the other, and passes under the
new run where this lies next to one of the slots. -/
theorem IsRun.infix_of_isJoined (h : IsRun D run rest) (hF : ∀ x ∈ F, x.1 ∉ run)
    (ho : D.isOutgoing x = true) (hx : x.1 ∉ run) (hz : z.1 ∉ run) (hxz : IsJoined D run x z) :
    (.inl x.1, (D.visitOfSlot x).2) :: (lowerVisit D F x ++ (lowerVisit D F z ++
      [(.inl z.1, (D.visitOfSlot z).2)])) <:+: sweptWord D run rest F := by
  obtain ⟨l, hl, hl'⟩ : ∃ l : List (Fin D.numCrossings × Bool),
      l.flatMap (visitsNear D run F) = visitsNear D run F (D.visitOfSlot x) ++
        visitsNear D run F (D.visitOfSlot z) ∧ l <:+: rest := by
    rcases hxz with rfl | ⟨c, hc, hxc, hxz⟩
    · exact ⟨[D.visitOfSlot x, D.visitOfSlot (D.edge x)], by simp,
        h.infix_rest (h.visitOfSlot_mem hx) (h.visitOfSlot_mem hz) (next_visitOfSlot ho)⟩
    · have ho' : D.isOutgoing (D.opposite (D.edge x)) = true := by
        rw [D.isOutgoing_opposite, D.isOutgoing_edge, ho]
        rfl
      have hcr : (c, false) ∈ rest := by
        have := h.mem (c, false)
        rw [List.mem_append, List.mem_map] at this
        exact this.resolve_left fun ⟨_, _, e⟩ => Bool.false_ne_true (congrArg Prod.snd e).symm
      have hcF : ∀ s, (c, s) ∉ F := fun s hs => hF _ hs hc
      refine ⟨[D.visitOfSlot x, (c, false), D.visitOfSlot z], ?_, infix_three
        h.nodup.of_append_right (h.infix_rest (h.visitOfSlot_mem hx) hcr ?_)
        (h.infix_rest hcr (h.visitOfSlot_mem hz) ?_)⟩
      · simp [visitsNear, lowerVisit, hcF, hc]
      · rw [next_visitOfSlot ho, hxc]
      · rw [← hxc, ← visitOfSlot_opposite, next_visitOfSlot ho', hxz, D.edge_edge]
  refine .trans ?_ (infix_sweptWord (run := run) F hl')
  obtain ⟨p, hp⟩ := visitsNear_of_isOutgoing (F := F) ho hx
  obtain ⟨q, hq⟩ := visitsNear_of_not_isOutgoing (F := F) (x := z)
    (by rw [hxz.isOutgoing, ho]; rfl) hz
  rw [hl, hp, hq]
  exact ⟨p, q, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

/-- The slot by which a visit leaves its crossing, for named crossings with given signs. -/
def outAt {ι : Type*} (s : ι → Bool) (v : ι × Bool) : ι × Fin 4 :=
  (v.1, if v.2 then (if s v.1 then 1 else 3) else 2)

/-- The slot by which a visit enters its crossing, for named crossings with given signs. -/
def inAt {ι : Type*} (s : ι → Bool) (v : ι × Bool) : ι × Fin 4 :=
  (v.1, if v.2 then (if s v.1 then 3 else 1) else 0)

/-- The crossing of a diagram with a name. -/
noncomputable def slotAt {ι : Type*} {n : ℕ} [NeZero n] (e : Fin n → ι) (x : ι × Fin 4) :
    Fin n × Fin 4 := (Function.invFun e x.1, x.2)

/-- Visits that follow one another are joined by an edge. -/
theorem IsOfWord.edgeFun_slotAt {ι : Type*} [DecidableEq ι] {G : GaussDiagram} [NeZero G.numArrows]
    {l : List (ι × Bool)} {s : ι → Bool} {e : Fin G.numArrows → ι} (hG : IsOfWord G l s e)
    {v w : ι × Bool} (hv : v ∈ l) (hvw : l.formPerm v = w) :
    G.edgeFun (slotAt e (outAt s v)) = slotAt e (inAt s w) := by
  have key : ∀ a, Function.invFun e (e a) = a := Function.leftInverse_invFun hG.injective
  obtain ⟨a, ha⟩ := hG.exists_eq hv
  obtain ⟨b, hb⟩ := hG.exists_eq (hvw ▸ List.formPerm_apply_mem_of_mem hv)
  have h1 : slotAt e (outAt s v) = G.outEnd (a, v.2) := by
    rw [ha]
    simp [slotAt, outAt, key, GaussDiagram.outEnd, hG.isPositive_eq]
  have h2 : slotAt e (inAt s w) = G.inEnd (b, w.2) := by
    rw [hb]
    simp [slotAt, inAt, key, GaussDiagram.inEnd, hG.isPositive_eq]
  rw [h1, h2, G.edgeFun_outEnd]
  congr 1
  exact hG.injective_map ((hG.next_eq _).trans (by rw [← ha, ← hb, hvw]))

/-- A slot of the old diagram in the new one. -/
def oldAt (x : Fin D.numCrossings × Fin 4) :
    (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Fin 4 := (.inl x.1, x.2)

/-- The slot at which the new crossing beside a slot of the old diagram is joined to it. -/
def newAt (x : Fin D.numCrossings × Fin 4) :
    (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Fin 4 :=
  (.inr x, if D.isOutgoing x then 0 else 2)

/-- An old slot at which a strand leaves its crossing. -/
theorem oldAt_eq_outAt (ho : D.isOutgoing x = true) :
    oldAt x = outAt (sweptSign D) (.inl x.1, (D.visitOfSlot x).2) := by
  have := congrArg Prod.snd (D.outSlot_visitOfSlot ho)
  exact Prod.ext rfl this.symm

/-- An old slot at which a strand enters its crossing. -/
theorem oldAt_eq_inAt (ho : D.isOutgoing x = false) :
    oldAt x = inAt (sweptSign D) (.inl x.1, (D.visitOfSlot x).2) := by
  have := congrArg Prod.snd (D.inSlot_visitOfSlot ho)
  exact Prod.ext rfl this.symm

section Edges

variable [NeZero G.numArrows]

/-- Neighbours in the word are joined by an edge. -/
theorem IsOfWord.edgeFun_of_infix {ι : Type*} [DecidableEq ι] {l : List (ι × Bool)} {s : ι → Bool}
    {e : Fin G.numArrows → ι} (hG : IsOfWord G l s e) {v w : ι × Bool} (h : [v, w] <:+: l) :
    G.edgeFun (slotAt e (outAt s v)) = slotAt e (inAt s w) ∧
      G.edgeFun (slotAt e (inAt s w)) = slotAt e (outAt s v) := by
  have := hG.edgeFun_slotAt (h.subset (by simp)) (formPerm_eq_of_infix hG.nodup h)
  exact ⟨this, by rw [← this, G.edgeFun_edgeFun]⟩

variable (h : IsRun D run rest) (hF : ∀ x ∈ F, x.1 ∉ run)
  (hG : IsOfWord G (sweptWord D run rest F) (sweptSign D) e)
include h hF hG

/-- Old slots away from the new run are joined as before. -/
theorem edgeFun_oldAt (hx : x.1 ∉ run) (hz : z.1 ∉ run) (hxz : IsJoined D run x z) (hxF : x ∉ F)
    (hzF : z ∉ F) : G.edgeFun (slotAt e (oldAt x)) = slotAt e (oldAt z) := by
  have key : ∀ {x z}, x.1 ∉ run → z.1 ∉ run → IsJoined D run x z → x ∉ F → z ∉ F →
      D.isOutgoing x = true → G.edgeFun (slotAt e (oldAt x)) = slotAt e (oldAt z) ∧
        G.edgeFun (slotAt e (oldAt z)) = slotAt e (oldAt x) := fun hx hz hxz hxF hzF ho => by
    have hi := h.infix_of_isJoined hF ho hx hz hxz
    rw [lowerVisit, lowerVisit, if_neg hxF, if_neg hzF] at hi
    rw [oldAt_eq_outAt ho, oldAt_eq_inAt (by rw [hxz.isOutgoing, ho]; rfl)]
    exact hG.edgeFun_of_infix hi
  cases ho : D.isOutgoing x
  · exact (key hz hx hxz.symm hzF hxF (by rw [hxz.isOutgoing, ho]; rfl)).2
  · exact (key hx hz hxz hxF hzF ho).1

/-- An old slot beside the new run is joined to the new crossing. -/
theorem edgeFun_oldAt_of_mem (hx : x ∈ F) :
    G.edgeFun (slotAt e (oldAt x)) = slotAt e (newAt x) := by
  have hi : visitsNear D run F (D.visitOfSlot x) <:+: sweptWord D run rest F := by
    obtain ⟨p, q, hpq⟩ := List.append_of_mem (h.visitOfSlot_mem (hF x hx))
    simpa using infix_sweptWord (run := run) F (l := [D.visitOfSlot x]) ⟨p, q, by simp [hpq]⟩
  cases ho : D.isOutgoing x
  · obtain ⟨p, hp⟩ := visitsNear_of_not_isOutgoing (F := F) ho (hF x hx)
    rw [hp, lowerVisit, if_pos hx] at hi
    have := (hG.edgeFun_of_infix (v := (.inr x, false)) (w := (.inl x.1, (D.visitOfSlot x).2))
      (.trans ⟨[], p, by simp⟩ hi)).2
    rw [oldAt_eq_inAt ho, this]
    simp [outAt, newAt, ho]
  · obtain ⟨p, hp⟩ := visitsNear_of_isOutgoing (F := F) ho (hF x hx)
    rw [hp, lowerVisit, if_pos hx] at hi
    have := (hG.edgeFun_of_infix (v := (.inl x.1, (D.visitOfSlot x).2)) (w := (.inr x, false))
      (.trans ⟨p, [], by simp⟩ hi)).1
    rw [oldAt_eq_outAt ho, this]
    simp [inAt, newAt, ho]

/-- Behind the new crossing the strand goes on as before. -/
theorem edgeFun_newAt_two (hx : x ∈ F) (hz : z.1 ∉ run) (hxz : IsJoined D run x z) (hzF : z ∉ F) :
    G.edgeFun (slotAt e ((newAt x).1, (newAt x).2 + 2)) = slotAt e (oldAt z) := by
  cases ho : D.isOutgoing x
  · have ho' : D.isOutgoing z = true := by rw [hxz.isOutgoing, ho]; rfl
    have hi := h.infix_of_isJoined hF ho' hz (hF x hx) hxz.symm
    rw [lowerVisit, lowerVisit, if_neg hzF, if_pos hx] at hi
    have := (hG.edgeFun_of_infix (v := (.inl z.1, (D.visitOfSlot z).2)) (w := (.inr x, false))
      (.trans ⟨[], [_], by simp; rfl⟩ hi)).2
    rw [oldAt_eq_outAt ho', ← this]
    simp [inAt, newAt, ho]
  · have ho' : D.isOutgoing z = false := by rw [hxz.isOutgoing, ho]; rfl
    have hi := h.infix_of_isJoined hF ho (hF x hx) hz hxz
    rw [lowerVisit, lowerVisit, if_neg hzF, if_pos hx] at hi
    have := (hG.edgeFun_of_infix (v := (.inr x, false)) (w := (.inl z.1, (D.visitOfSlot z).2))
      (.trans ⟨[_], [], by simp; rfl⟩ hi)).1
    rw [oldAt_eq_inAt ho', ← this]
    simp [outAt, newAt, ho]

omit h in
/-- The new run goes from one new crossing to the next. -/
theorem edgeFun_newAt_one (hxz : [x, z] <:+: F) :
    G.edgeFun (slotAt e ((newAt x).1, (newAt x).2 + 1)) =
      slotAt e ((newAt z).1, (newAt z).2 + 3) := by
  obtain ⟨p, q, rfl⟩ := hxz
  have := (hG.edgeFun_of_infix (v := (.inr x, true)) (w := (.inr z, true))
    ⟨p.map fun x => (.inr x, true), _, by simp [sweptWord]; rfl⟩).1
  convert this using 2
  · cases ho : D.isOutgoing x <;> simp [outAt, newAt, sweptSign, ho]
  · cases ho : D.isOutgoing z <;> simp [inAt, newAt, sweptSign, ho]

/-- The new run begins where the old one did. -/
theorem edgeFun_newAt_three (hx : F.head? = some x) {c : Fin D.numCrossings}
    (hc : run.head? = some c) (hz : (D.edge (upperIn D c)).1 ∉ run)
    (hzF : D.edge (upperIn D c) ∉ F) :
    G.edgeFun (slotAt e ((newAt x).1, (newAt x).2 + 3)) =
      slotAt e (oldAt (D.edge (upperIn D c))) := by
  obtain ⟨F, rfl⟩ := List.head?_eq_some_iff.1 hx
  have ho : D.isOutgoing (D.edge (upperIn D c)) = true := by
    rw [D.isOutgoing_edge, D.isOutgoing_inSlot]
    rfl
  obtain ⟨p, rfl⟩ := h.exists_concat (h.visitOfSlot_mem hz) hc (by
    rw [next_visitOfSlot ho, D.edge_edge, D.visitOfSlot_inSlot])
  obtain ⟨r, hr⟩ := visitsNear_of_isOutgoing (F := x :: F) ho hz
  rw [lowerVisit, if_neg hzF] at hr
  have hw : sweptWord D run (p ++ [D.visitOfSlot (D.edge (upperIn D c))]) (x :: F) =
      (.inr x, true) :: (F.map (fun x => (.inr x, true)) ++
        (p.flatMap (visitsNear D run (x :: F)) ++ r) ++
          [(.inl (D.edge (upperIn D c)).1, (D.visitOfSlot (D.edge (upperIn D c))).2)]) := by
    have : visitsNear D run (x :: F) = fun v => lowerVisit D (x :: F) (v.1, D.inSlot v.1 v.2) ++
      (if v.1 ∈ run then [] else [(.inl v.1, v.2)]) ++
        lowerVisit D (x :: F) (v.1, D.outSlot v.1 v.2) := rfl
    rw [sweptWord, ← this, List.flatMap_append, List.flatMap_singleton, hr]
    simp
  have := hG.edgeFun_slotAt (v := (.inl (D.edge (upperIn D c)).1,
    (D.visitOfSlot (D.edge (upperIn D c))).2)) (w := (.inr x, true)) (by simp [hw])
    (hw ▸ formPerm_concat _ _ _)
  rw [oldAt_eq_outAt ho, ← G.edgeFun_edgeFun (slotAt e (outAt _ _)), this]
  congr 2
  cases ho : D.isOutgoing x <;> simp [inAt, newAt, sweptSign, ho]

/-- The new run ends where the old one did. -/
theorem edgeFun_newAt_last (hx : F.getLast? = some x) {c : Fin D.numCrossings}
    (hc : run.getLast? = some c) (hz : (D.edge (upperOut D c)).1 ∉ run)
    (hzF : D.edge (upperOut D c) ∉ F) :
    G.edgeFun (slotAt e ((newAt x).1, (newAt x).2 + 1)) =
      slotAt e (oldAt (D.edge (upperOut D c))) := by
  obtain ⟨F, rfl⟩ := List.getLast?_eq_some_iff.1 hx
  have ho : D.isOutgoing (D.edge (upperOut D c)) = false := by
    rw [D.isOutgoing_edge, D.isOutgoing_outSlot]
    rfl
  have hn := next_visitOfSlot (D.isOutgoing_outSlot c true)
  rw [D.visitOfSlot_outSlot] at hn
  obtain ⟨p, rfl⟩ := h.exists_cons (List.ne_nil_of_mem (h.visitOfSlot_mem hz)) hc hn
  obtain ⟨r, hr⟩ := visitsNear_of_not_isOutgoing (F := F ++ [x]) ho hz
  rw [lowerVisit, if_neg hzF] at hr
  have := (hG.edgeFun_of_infix (v := (.inr x, true)) (w := (.inl (D.edge (upperOut D c)).1,
    (D.visitOfSlot (D.edge (upperOut D c))).2)) ?_).1
  · rw [oldAt_eq_inAt ho, ← this]
    congr 2
    cases ho : D.isOutgoing x <;> simp [outAt, newAt, sweptSign, ho]
  · refine ⟨F.map (fun x => (.inr x, true)), r ++ p.flatMap (visitsNear D run (F ++ [x])), ?_⟩
    change _ = (F ++ [x]).map _ ++
      (D.visitOfSlot (D.edge (upperOut D c)) :: p).flatMap (visitsNear D run (F ++ [x]))
    rw [List.flatMap_cons, hr]
    simp

end Edges

end RefinedNotions.PassMove
