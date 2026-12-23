/-
The arcs of a knot diagram in which a half twist has been pushed through a part.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.SweptEdges
import Canon.JonesUnknot.Proofs.Halves.Flype.TwistedEdge

/-!
# The edges of a twisted diagram

A crossing is taken out of a knot diagram, a part of the diagram is turned over, and the strands
that leave it at two slots cross beside it.  This file reads the edges of the new diagram off its
word.  The edges between crossings that stay are as before, up to the numbers of the slots in the
part that is turned over.

## Main definitions

* `RefinedNotions.HalfTwist.IsJoined`: slots of the old diagram that one strand joins.
* `RefinedNotions.HalfTwist.turnedAt`: the slots of the old diagram in the new one.
* `RefinedNotions.HalfTwist.joinedAt`: the slots of the new crossing.

## Main results

* `RefinedNotions.HalfTwist.edgeFun_turnedAt`, `RefinedNotions.HalfTwist.edgeFun_joinedAt`: the edges.
-/

open Canon RefinedNotions.PassMove

namespace RefinedNotions.HalfTwist

variable {D : LinkDiagram} {o : Bool} {w : List (Fin D.numCrossings × Bool)}
  {d : Fin D.numCrossings} {S : Finset (Fin D.numCrossings)} {L : List (Fin D.numCrossings × Fin 4)}
  {x y z : Fin D.numCrossings × Fin 4}

/-- Two slots are joined by an edge, or by a strand through the crossing `d`. -/
def IsJoined (D : LinkDiagram) (d : Fin D.numCrossings) (x z : Fin D.numCrossings × Fin 4) : Prop :=
  D.edge x = z ∨ (D.edge x).1 = d ∧ D.opposite (D.edge x) = D.edge z

/-- Joined slots may be exchanged. -/
theorem IsJoined.symm (h : IsJoined D d x z) : IsJoined D d z x := by
  rcases h with rfl | ⟨hd, hxz⟩
  · exact .inl (D.edge_edge x)
  · exact .inr ⟨by rw [← hxz]; exact hd, by rw [← hxz, D.opposite_involutive]⟩

/-- The strand leaves one of two joined slots and enters at the other one. -/
theorem IsJoined.isOutgoing (h : IsJoined D d x z) : D.isOutgoing z = !D.isOutgoing x := by
  rcases h with rfl | ⟨-, hxz⟩
  · exact D.isOutgoing_edge x
  · rw [← Bool.not_inj_iff, ← D.isOutgoing_edge, ← hxz, D.isOutgoing_opposite, D.isOutgoing_edge]

/-- The visit of a strand at a crossing that stays. -/
def newVisit (D : LinkDiagram) (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Name D × Bool :=
  (.inl x.1, (D.visitOfSlot x).2 ^^ decide (x.1 ∈ S))

/-- The visits near a crossing that the strand leaves by a given slot. -/
theorem nearVisits_of_isOutgoing (ho : D.isOutgoing x = true) (hx : x.1 ≠ d) :
    ∃ p, nearVisits D o d S L (D.visitOfSlot x) = p ++ newVisit D S x :: twistVisits o L x :=
  ⟨(twistVisits o L (x.1, D.inSlot x.1 (D.visitOfSlot x).2)).reverse, by
    rw [nearVisits, D.outSlot_visitOfSlot ho, if_neg (by exact hx), List.append_assoc]
    rfl⟩

/-- The visits near a crossing that the strand enters by a given slot. -/
theorem nearVisits_of_not_isOutgoing (ho : D.isOutgoing x = false) (hx : x.1 ≠ d) :
    ∃ p, nearVisits D o d S L (D.visitOfSlot x) =
      (twistVisits o L x).reverse ++ newVisit D S x :: p :=
  ⟨twistVisits o L (x.1, D.outSlot x.1 (D.visitOfSlot x).2), by
    rw [nearVisits, D.inSlot_visitOfSlot ho, if_neg (by exact hx), List.append_assoc]
    rfl⟩

/-- A visit and the next one, or the next two if the next one is at another crossing. -/
theorem exists_isRotated (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {v : Fin D.numCrossings × Bool} :
    (∃ t, w ~r v :: D.gaussDiagram.next v :: t) ∧ ((D.gaussDiagram.next v).1 ≠ v.1 → ∃ t,
      w ~r v :: D.gaussDiagram.next v :: D.gaussDiagram.next (D.gaussDiagram.next v) :: t) := by
  have hmem : ∀ v, v ∈ w := fun v => (hw.mem_iff v).2 ⟨v.1, rfl⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (hmem v)
  have h1 : w ~r v :: (B ++ A) := by
    rw [hAB]
    exact List.isRotated_append
  have h3 := hw.of_isRotated h1
  obtain ⟨u, t, ht⟩ : ∃ u t, B ++ A = u :: t := by
    refine List.exists_cons_of_ne_nil fun h => ?_
    have h2 := h1.mem_iff.1 (hmem (v.1, !v.2))
    rw [h, List.mem_singleton] at h2
    exact Bool.not_ne_self v.2 (congrArg Prod.snd h2)
  rw [ht] at h1 h3
  have h4 : D.gaussDiagram.next v = u :=
    (h3.next_eq v).trans (List.formPerm_apply_head v u t h3.nodup)
  subst h4
  refine ⟨⟨t, h1⟩, fun hne => ?_⟩
  cases t with
  | nil =>
    rcases List.mem_pair.1 (h1.mem_iff.1 (hmem (v.1, !v.2))) with h2 | h2
    · exact absurd (congrArg Prod.snd h2) (Bool.not_ne_self v.2)
    · exact absurd (congrArg Prod.fst h2).symm hne
  | cons u t =>
    have h2 : D.gaussDiagram.next (D.gaussDiagram.next v) = u :=
      (h3.next_eq _).trans (formPerm_eq_of_infix h3.nodup ⟨[v], t, rfl⟩)
    exact ⟨t, h2 ▸ h1⟩

/-- The strand goes on from a slot to the joined one, and crosses the other strands of the row where
it belongs to the row. -/
theorem exists_infix_of_isJoined (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    (hL : ∀ y ∈ L, y.1 ≠ d) (ho : D.isOutgoing x = true) (hx : x.1 ≠ d) (hz : z.1 ≠ d)
    (h : IsJoined D d x z) : ∃ w', w ~r w' ∧ newVisit D S x :: (twistVisits o L x ++
      ((twistVisits o L z).reverse ++ [newVisit D S z])) <:+: twistedWord D o w' d S L := by
  obtain ⟨l, hl, t, ht⟩ : ∃ l : List (Fin D.numCrossings × Bool),
      l.flatMap (nearVisits D o d S L) = nearVisits D o d S L (D.visitOfSlot x) ++
        nearVisits D o d S L (D.visitOfSlot z) ∧ ∃ t, w ~r l ++ t := by
    have e₁ := next_visitOfSlot ho
    rcases h with rfl | ⟨hd, hxz⟩
    · obtain ⟨t, ht⟩ := (exists_isRotated hw (v := D.visitOfSlot x)).1
      rw [e₁] at ht
      exact ⟨[D.visitOfSlot x, D.visitOfSlot (D.edge x)], by simp, t, ht⟩
    · have e₂ := next_visitOfSlot (x := D.opposite (D.edge x)) (by
        rw [D.isOutgoing_opposite, D.isOutgoing_edge, ho]
        rfl)
      rw [visitOfSlot_opposite, hxz, D.edge_edge, ← e₁] at e₂
      obtain ⟨t, ht⟩ := (exists_isRotated hw (v := D.visitOfSlot x)).2 (by
        rw [e₁]
        exact fun h => hx (h.symm.trans hd))
      rw [e₂, e₁] at ht
      refine ⟨[D.visitOfSlot x, D.visitOfSlot (D.edge x), D.visitOfSlot z], ?_, t, ht⟩
      have hn : ∀ s, ((D.visitOfSlot (D.edge x)).1, s) ∉ L := fun s hs => hL _ hs hd
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show nearVisits D o d S L (D.visitOfSlot (D.edge x)) = [] by
        rw [nearVisits, twistVisits_of_notMem (hn _), twistVisits_of_notMem (hn _),
          if_pos (by exact hd)]
        rfl]
      rfl
  refine ⟨_, ht, .trans ?_ (infix_nearVisits (List.prefix_append l t).isInfix)⟩
  obtain ⟨p, hp⟩ := nearVisits_of_isOutgoing (o := o) (S := S) (L := L) ho hx
  obtain ⟨q, hq⟩ := nearVisits_of_not_isOutgoing (o := o) (S := S) (L := L) (x := z)
    (by rw [h.isOutgoing, ho]; rfl) hz
  rw [hl, hp, hq]
  exact ⟨p, q, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

/-- A slot of a crossing that stays, by the name of the crossing.  In the part that is turned over
the slots are numbered the other way round. -/
def turnedAt (D : LinkDiagram) (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Name D × Fin 4 :=
  (.inl x.1, if x.1 ∈ S then (if D.isPositive x.1 then 3 else 1) - x.2 else x.2)

/-- A slot at which a strand leaves its crossing. -/
theorem turnedAt_eq_outAt (ho : D.isOutgoing x = true) :
    turnedAt D S x = outAt (twistSign D o) (newVisit D S x) := by
  have key : ∀ (P s : Bool) (i : Fin 4), (![false, P, true, !P] : Fin 4 → Bool) i = true →
      (if s = true then (if P = true then 3 else 1) - i else i) =
        if ((![false, true, false, true] : Fin 4 → Bool) i ^^ s) = true then
          (if P = true then 1 else 3 : Fin 4) else 2 := by decide
  have h := key (D.isPositive x.1) (decide (x.1 ∈ S)) x.2 ho
  simp only [decide_eq_true_eq] at h
  exact Prod.ext rfl h

/-- A slot at which a strand enters its crossing. -/
theorem turnedAt_eq_inAt (ho : D.isOutgoing x = false) :
    turnedAt D S x = inAt (twistSign D o) (newVisit D S x) := by
  have key : ∀ (P s : Bool) (i : Fin 4), (![false, P, true, !P] : Fin 4 → Bool) i = false →
      (if s = true then (if P = true then 3 else 1) - i else i) =
        if ((![false, true, false, true] : Fin 4 → Bool) i ^^ s) = true then
          (if P = true then 3 else 1 : Fin 4) else 0 := by decide
  have h := key (D.isPositive x.1) (decide (x.1 ∈ S)) x.2 ho
  simp only [decide_eq_true_eq] at h
  exact Prod.ext rfl h

/-- The slot of the new crossing that is joined to a slot of the row; `c` is the visit there. -/
def joinedAt (D : LinkDiagram) (o : Bool) (x : Fin D.numCrossings × Fin 4) (c : Name D × Bool) :
    Name D × Fin 4 :=
  if D.isOutgoing x = true then inAt (twistSign D o) c else outAt (twistSign D o) c

/-- The slot on the other side of the new crossing. -/
theorem joinedAt_add_two (c : Name D × Bool) :
    ((joinedAt D o x c).1, (joinedAt D o x c).2 + 2) =
      if D.isOutgoing x = true then outAt (twistSign D o) c else inAt (twistSign D o) c := by
  cases hx : D.isOutgoing x <;> cases hc : c.2 <;> cases hs : twistSign D o c.1 <;>
    simp [joinedAt, inAt, outAt, hx, hc, hs]

section Edges

variable {G : GaussDiagram} {e : Fin G.numArrows → Name D} [NeZero G.numArrows]
  (hw : IsOfWord D.gaussDiagram w D.isPositive id)
  (hG : IsOfWord G (twistedWord D o w d S L) (twistSign D o) e) (hL : ∀ y ∈ L, y.1 ≠ d)
include hw hG hL

/-- Slots away from the row are joined as before. -/
theorem edgeFun_turnedAt (hx : x.1 ≠ d) (hz : z.1 ≠ d) (h : IsJoined D d x z) (hxL : x ∉ L)
    (hzL : z ∉ L) : G.edgeFun (slotAt e (turnedAt D S x)) = slotAt e (turnedAt D S z) := by
  have key : ∀ {x z}, x.1 ≠ d → z.1 ≠ d → IsJoined D d x z → x ∉ L → z ∉ L →
      D.isOutgoing x = true →
        G.edgeFun (slotAt e (turnedAt D S x)) = slotAt e (turnedAt D S z) ∧
          G.edgeFun (slotAt e (turnedAt D S z)) = slotAt e (turnedAt D S x) :=
    fun {x z} hx hz h hxL hzL ho => by
      obtain ⟨w', hr, hi⟩ := exists_infix_of_isJoined (o := o) (S := S) hw hL ho hx hz h
      rw [twistVisits_of_notMem hxL, twistVisits_of_notMem hzL] at hi
      rw [turnedAt_eq_outAt (o := o) ho,
        turnedAt_eq_inAt (o := o) (x := z) (by rw [h.isOutgoing, ho]; rfl)]
      exact (hG.of_isRotated (isRotated_twistedWord hr)).edgeFun_of_infix hi
  cases ho : D.isOutgoing x
  · exact (key hz hx h.symm hzL hxL (by rw [h.isOutgoing, ho]; rfl)).2
  · exact (key hx hz h hxL hzL ho).1

/-- A strand of the row goes on to the new crossing, and behind it as before. -/
theorem edgeFun_joinedAt (hx : x.1 ≠ d) (hz : z.1 ≠ d) (h : IsJoined D d x z) (hzL : z ∉ L)
    {c : Name D × Bool} (hc : twistVisits o L x = [c]) :
    G.edgeFun (slotAt e (turnedAt D S x)) = slotAt e (joinedAt D o x c) ∧
      G.edgeFun (slotAt e ((joinedAt D o x c).1, (joinedAt D o x c).2 + 2)) =
        slotAt e (turnedAt D S z) := by
  rw [joinedAt_add_two, joinedAt]
  cases ho : D.isOutgoing x
  · have ho' : D.isOutgoing z = true := by rw [h.isOutgoing, ho]; rfl
    obtain ⟨w', hr, hi⟩ := exists_infix_of_isJoined (o := o) (S := S) hw hL ho' hz hx h.symm
    rw [twistVisits_of_notMem hzL, hc] at hi
    have hG' := hG.of_isRotated (isRotated_twistedWord hr)
    rw [turnedAt_eq_inAt (o := o) ho, turnedAt_eq_outAt (o := o) ho']
    exact ⟨(hG'.edgeFun_of_infix (.trans ⟨[_], [], rfl⟩ hi)).2,
      (hG'.edgeFun_of_infix (.trans ⟨[], [_], rfl⟩ hi)).2⟩
  · have ho' : D.isOutgoing z = false := by rw [h.isOutgoing, ho]; rfl
    obtain ⟨w', hr, hi⟩ := exists_infix_of_isJoined (o := o) (S := S) hw hL ho hx hz h
    rw [twistVisits_of_notMem hzL, hc] at hi
    have hG' := hG.of_isRotated (isRotated_twistedWord hr)
    rw [turnedAt_eq_outAt (o := o) ho, turnedAt_eq_inAt (o := o) ho']
    exact ⟨(hG'.edgeFun_of_infix (.trans ⟨[], [_], rfl⟩ hi)).1,
      (hG'.edgeFun_of_infix (.trans ⟨[_], [], rfl⟩ hi)).1⟩

end Edges

/-- The two strands of a row of two cross, the second one a quarter turn clockwise of the first. -/
theorem joinedAt_pair : joinedAt D o x (.inr (x, y), o) =
    ((joinedAt D o y (.inr (x, y), !o)).1, (joinedAt D o y (.inr (x, y), !o)).2 + 1) := by
  cases hx : D.isOutgoing x <;> cases hy : D.isOutgoing y <;> cases o <;>
    simp [joinedAt, inAt, outAt, twistSign, hx, hy]

/-- The first strand of a row of two is the upper one or the lower one. -/
theorem joinedAt_pair_snd : (![false, true, false, true] : Fin 4 → Bool)
    (joinedAt D o x (.inr (x, y), o)).2 = o := by
  cases hx : D.isOutgoing x <;> cases hy : D.isOutgoing y <;> cases o <;>
    simp [joinedAt, inAt, outAt, twistSign, hx, hy]

end RefinedNotions.HalfTwist
