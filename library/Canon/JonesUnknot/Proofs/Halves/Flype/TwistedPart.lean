/-
A half twist is pushed through a part of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype.TwistedCrossing

/-!
# Pushing a half twist through a diagram

The crossing at the ends of a part of a knot diagram is a half twist of two strands. It can be
pushed through the part, crossing by crossing, and it turns the part over.

## Main definitions

* `RefinedNotions.HalfTwist.IsTwisted`: the half twist is pushed over some crossings.

## Main results

* `RefinedNotions.HalfTwist.isTwisted_start`, `RefinedNotions.HalfTwist.IsTwisted.join`,
  `RefinedNotions.HalfTwist.IsTwisted.cap`: the steps.
* `RefinedNotions.HalfTwist.exists_isOfWord_numArrows_eq`: a half twist of two strands is one crossing.
-/

open Canon Function RefinedNotions.PassMove

namespace RefinedNotions.HalfTwist

variable {D : LinkDiagram} {o : Bool} {w : List (Fin D.numCrossings × Bool)}
  {d : Fin D.numCrossings} {S : Finset (Fin D.numCrossings)}
  {L A B : List (Fin D.numCrossings × Fin 4)}

/-- The crossing `d` is taken out, the crossings of `S` are turned over and the strands at the slots
`L` of these crossings get a half twist, without a change of the knot. -/
structure IsTwisted (D : LinkDiagram) (o : Bool) (w : List (Fin D.numCrossings × Bool))
    (d : Fin D.numCrossings) (S : Finset (Fin D.numCrossings))
    (L : List (Fin D.numCrossings × Fin 4)) : Prop where
  nodup : L.Nodup
  mem_self : d ∈ S
  fst_mem : ∀ x ∈ L, x.1 ∈ S
  isVirtuallyEquivalent : ∀ {G : GaussDiagram} {e : Fin G.numArrows → Name D},
    IsOfWord G (twistedWord D o w d S L) (twistSign D o) e → D.gaussDiagram.IsVirtuallyEquivalent G

/-- The names when the crossing `d` is replaced by the new crossing of the strands at `x` and
`y`. -/
def newName (d : Fin D.numCrossings) (x y : Fin D.numCrossings × Fin 4) (c : Fin D.numCrossings) :
    Name D := if c = d then .inr (x, y) else .inl c

theorem injective_newName (d : Fin D.numCrossings) (x y : Fin D.numCrossings × Fin 4) :
    Injective (newName d x y) := fun c c' h => by
  rw [newName, newName] at h
  split_ifs at h with h₁ h₂ h₂
  · rw [h₁, h₂]
  · exact Sum.inl_injective h

/-- A crossing is a half twist of two strands. -/
theorem isTwisted_start (hw : IsOfWord D.gaussDiagram w D.isPositive id) (d : Fin D.numCrossings)
    (k : Fin 4) : IsTwisted D (D.visitOfSlot (d, k)).2 w d {d} [(d, k), (d, k + 3)] where
  nodup := by simp
  mem_self := by simp
  fst_mem := by simp
  isVirtuallyEquivalent {G e} hG := by
    obtain ⟨x, y, o, hxy, hx, hy, hp⟩ : ∃ x y o, [(d, k), (d, k + 3)] = [x, y] ∧
        D.visitOfSlot x = (d, o) ∧ D.visitOfSlot y = (d, !o) ∧
          D.isPositive d = (o != (D.isOutgoing x == D.isOutgoing y)) := by
      refine ⟨_, _, _, rfl, rfl, by fin_cases k <;> rfl, ?_⟩
      fin_cases k <;> cases h : D.isPositive d <;> simp [LinkDiagram.isOutgoing, h]
    have ho : (D.visitOfSlot (d, k)).2 = o := by rw [(List.cons.inj hxy).1, hx]
    rw [ho, hxy] at hG
    have hn : x ≠ y := by
      rintro rfl
      rw [hx] at hy
      simp at hy
    have hf : w.map (Prod.map (newName d x y) id) = twistedWord D o w d {d} [x, y] := by
      rw [twistedWord, List.map_eq_flatMap]
      refine List.flatMap_congr fun v hv => ?_
      have hL : [x, y].Nodup := by simpa using hn
      have hxd : x.1 = d := congrArg Prod.fst hx
      have hyd : y.1 = d := congrArg Prod.fst hy
      by_cases hv : v.1 = d
      · have hnd := (List.nodup_flatMap.1 (nodup_twistedWord (o := o) (d := d) (S := {d}) hw.nodup
          hL)).1 v ‹_›
        refine (List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2
          fun n => ?_)).symm
        rw [List.mem_singleton]
        obtain ⟨c | ⟨y', z'⟩, b⟩ := n
        · rw [inl_mem_nearVisits]
          refine iff_of_false (fun h => h.1 ?_) fun h => ?_
          · rw [← hv, h.2]
          · exact Sum.inl_ne_inr ((congrArg Prod.fst h).trans (if_pos hv))
        · have hvis : D.visitOfSlot (if b = o then x else y) = (d, b) := by
            split_ifs with hb
            · rw [hx, hb]
            · rw [hy, Bool.eq_not_of_ne hb]
          rw [inr_mem_nearVisits hL]
          constructor
          · rintro ⟨h, hv'⟩
            have h := h.eq_of_length rfl
            simp only [List.cons.injEq, and_true] at h
            rw [h.1, h.2, hvis] at hv'
            rw [hv', h.1, h.2]
            exact Prod.ext (if_pos rfl).symm rfl
          · intro h
            have h₁ : Sum.inr (y', z') = newName d x y v.1 := congrArg Prod.fst h
            rw [show newName d x y v.1 = .inr (x, y) from if_pos hv, Sum.inr.injEq,
              Prod.mk.injEq] at h₁
            rw [h₁.1, h₁.2, hvis]
            exact ⟨.refl _, Prod.ext hv (congrArg Prod.snd h).symm⟩
      · have hcn : ∀ i, (v.1, i) ∉ [x, y] := fun i h => by
          rcases List.mem_cons.1 h with h | h
          · exact hv ((congrArg Prod.fst h).trans hxd)
          · exact hv ((congrArg Prod.fst (List.mem_singleton.1 h)).trans hyd)
        rw [nearVisits, twistVisits_of_notMem (hcn _), twistVisits_of_notMem (hcn _), if_neg hv]
        simp only [Finset.mem_singleton, hv, decide_false, Bool.xor_false, List.reverse_nil,
          List.nil_append, List.append_nil]
        exact congrArg (fun n => [(n, v.2)]) (if_neg hv)
    have hs : ∀ c, twistSign D o (newName d x y c) = D.isPositive c := fun c => by
      rw [newName]
      split_ifs with hc
      · rw [hc, hp]
        exact (by decide : ∀ o p q : Bool, ((p != q) == o) = (o != (p == q))) _ _ _
      · rfl
    exact .rel _ _ (.inl (IsOfWord.isIso (hf ▸ hw.map (f := newName d x y) (s' := twistSign D o)
      (injective_newName d x y) hs) hG))

/-- The half twist is pulled off an edge. -/
theorem IsTwisted.cap (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {x : Fin D.numCrossings × Fin 4} (h : IsTwisted D o w d S (A ++ x :: D.edge x :: B)) :
    IsTwisted D o w d S (A ++ B) := by
  have hs : (A ++ B).Sublist (A ++ x :: D.edge x :: B) :=
    List.Sublist.append_left (List.sublist_append_right [x, D.edge x] B) A
  refine ⟨h.nodup.sublist hs, h.mem_self, fun y hy => h.fst_mem y (hs.subset hy),
    fun {G e} hG => ?_⟩
  obtain ⟨K, e', hK⟩ := exists_isOfWord_twistedWord (o := o) (d := d) (S := S) hw h.nodup
  exact .trans _ K _ (h.isVirtuallyEquivalent hK) (isVirtuallyEquivalent_cap hw h.nodup hK hG)

/-- The half twist is pushed over a crossing at the end of one of its strands. -/
theorem IsTwisted.join (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {x : Fin D.numCrossings × Fin 4} (h : IsTwisted D o w d S (A ++ x :: B))
    (hx : (D.edge x).1 ∉ S) :
    IsTwisted D o w d (insert (D.edge x).1 S) (A ++ ([((D.edge x).1, (D.edge x).2 + 3),
      ((D.edge x).1, (D.edge x).2 + 2), ((D.edge x).1, (D.edge x).2 + 1)] ++ B)) := by
  have hS : ∀ y ∈ A ++ x :: B, y ∉ D.clockwiseSlots (D.edge x).1 (D.edge x).2 := fun y hy hy' =>
    hx (UnorientedDiagram.mem_clockwiseSlots.1 hy' ▸ h.fst_mem y hy)
  have hp : ((A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B)).Perm
      ((A ++ x :: B) ++ D.clockwiseSlots (D.edge x).1 (D.edge x).2) := by
    simpa using List.Perm.append_left A (List.Perm.cons x List.perm_append_comm)
  have hn : ((A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B)).Nodup :=
    hp.nodup_iff.2 (List.nodup_append.2 ⟨h.nodup, UnorientedDiagram.nodup_clockwiseSlots _ _,
      fun y hy z hz e => hS y hy (e ▸ hz)⟩)
  have h' : IsTwisted D o w d (insert (D.edge x).1 S) (A ++ x :: D.edge x ::
      ([((D.edge x).1, (D.edge x).2 + 3), ((D.edge x).1, (D.edge x).2 + 2),
        ((D.edge x).1, (D.edge x).2 + 1)] ++ B)) := by
    have e : (A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B) = A ++ x :: D.edge x ::
      ([((D.edge x).1, (D.edge x).2 + 3), ((D.edge x).1, (D.edge x).2 + 2),
        ((D.edge x).1, (D.edge x).2 + 1)] ++ B) := by simp [UnorientedDiagram.clockwiseSlots]
    rw [← e]
    refine ⟨hn, Finset.mem_insert_of_mem h.mem_self, fun y hy => ?_, fun {G e} hG => ?_⟩
    · rcases List.mem_append.1 (hp.subset hy) with hy | hy
      · exact Finset.mem_insert_of_mem (h.fst_mem y hy)
      · rw [UnorientedDiagram.mem_clockwiseSlots.1 hy]
        exact Finset.mem_insert_self _ _
    · obtain ⟨K, e', hK⟩ := exists_isOfWord_twistedWord (o := o) (d := d) (S := S) hw h.nodup
      refine .trans _ K _ (h.isVirtuallyEquivalent hK) (.symm _ _ (isVirtuallyEquivalent_born
        (e' := e') hw _ (fun e => hx (by rw [e]; exact h.mem_self)) hx hn hG ?_))
      simpa using hK
  exact h'.cap hw

/-- A half twist of two strands is one crossing. -/
theorem exists_isOfWord_numArrows_eq (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {x y : Fin D.numCrossings × Fin 4} (hxy : x ≠ y) :
    ∃ (G : GaussDiagram) (e : Fin G.numArrows → Name D),
      IsOfWord G (twistedWord D o w d S [x, y]) (twistSign D o) e ∧
        G.numArrows = D.numCrossings := by
  have hL : [x, y].Nodup := by simpa using hxy
  obtain ⟨G, e, hG⟩ := exists_isOfWord_twistedWord (o := o) (d := d) (S := S) hw hL
  refine ⟨G, e, hG, ?_⟩
  have hr : Set.range e = Set.range (newName d x y) := Set.ext fun n => by
    rw [← hG.mem_iff (n, true), mem_twistedWord_iff (fun v => (hw.mem_iff v).2 ⟨v.1, rfl⟩) hL]
    constructor
    · rintro (⟨c, hc, h⟩ | ⟨y', z', h', h⟩)
      · exact ⟨c, (if_neg hc).trans h.symm⟩
      · have h' := h'.eq_of_length rfl
        simp only [List.cons.injEq, and_true] at h'
        exact ⟨d, (if_pos rfl).trans (by rw [← h'.1, ← h'.2]; exact h.symm)⟩
    · rintro ⟨c, h⟩
      by_cases hc : c = d
      · exact .inr ⟨x, y, .refl _, h.symm.trans (if_pos hc)⟩
      · exact .inl ⟨c, hc, h.symm.trans (if_neg hc)⟩
  simpa using (Nat.card_range_of_injective hG.injective).symm.trans
    ((congrArg (fun s : Set (Name D) => Nat.card s) hr).trans (Nat.card_range_of_injective
      (injective_newName d x y)))

end RefinedNotions.HalfTwist
