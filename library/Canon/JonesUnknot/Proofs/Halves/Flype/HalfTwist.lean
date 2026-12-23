/-
Words of knot diagrams in which a row of strands gets a half twist.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype.Circles
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.Sweep

/-!
# Half twists of rows of strands

Some edges of a knot diagram are cut by a line, and the strands through the line get a half twist
beside it. This file writes down the word of the new diagram. The crossings on one side of the line
may be turned over at the same time.

## Main definitions

* `RefinedNotions.HalfTwist.twistedWord`: the word of the twisted diagram.
-/

open Canon Function RefinedNotions.PassMove

namespace RefinedNotions.HalfTwist

section Rows

variable {κ σ : Type*} [DecidableEq σ]

/-- The visits of the strand `x` in the half twist of a row of strands, in their order: it meets the
other strands in the order of the row, and it is the upper one of itself and a later strand if `o`
is true, and otherwise the lower one. -/
def twistVisits (o : Bool) : List σ → σ → List ((κ ⊕ σ × σ) × Bool)
  | [], _ => []
  | y :: L, x => if y = x then L.map fun z => (.inr (x, z), o) else
      if x ∈ L then (.inr (y, x), !o) :: twistVisits o L x else []

variable {o : Bool} {A B L : List σ} {x : σ}

theorem twistVisits_of_notMem (h : x ∉ L) : twistVisits (κ := κ) o L x = [] := by
  cases L with
  | nil => rfl
  | cons y L =>
    rw [List.mem_cons, not_or] at h
    rw [twistVisits, if_neg (Ne.symm h.1), if_neg h.2]

theorem twistVisits_append (h : x ∉ A) : twistVisits (κ := κ) o (A ++ x :: B) x =
    A.map (fun y => (.inr (y, x), !o)) ++ B.map fun z => (.inr (x, z), o) := by
  induction A with
  | nil => simp [twistVisits]
  | cons y A ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.cons_append, twistVisits, if_neg (Ne.symm h.1), if_pos (by simp), ih h.2]
    rfl

/-- Dropping strands from a half twist. -/
theorem filter_twistVisits (hL : L.Nodup) (p : σ → Bool) {q : κ ⊕ σ × σ → Bool}
    (hq : ∀ y z, q (.inr (y, z)) = (p y && p z)) :
    (twistVisits o L x).filter (fun v => q v.1) = twistVisits o (L.filter p) x := by
  by_cases h : x ∈ L
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    have hA : x ∉ A := fun h => (List.nodup_append.1 hL).2.2 x h x (by simp) rfl
    rw [twistVisits_append hA, List.filter_append, List.filter_map, List.filter_map]
    cases hx : p x
    · have h₁ : x ∉ (A ++ x :: B).filter p := fun h => by simp [hx] at h
      rw [twistVisits_of_notMem h₁]
      simp [comp_def, hq, hx]
    · rw [List.filter_append, List.filter_cons_of_pos hx,
        twistVisits_append fun h => hA (List.mem_of_mem_filter h)]
      simp [comp_def, hq, hx]
  · rw [twistVisits_of_notMem h, twistVisits_of_notMem fun h' => h (List.mem_of_mem_filter h')]
    rfl

omit [DecidableEq σ] in
/-- The strands before and after a given one. -/
theorem pair_sublist_iff (hL : (A ++ x :: B).Nodup) {y : σ} :
    ([y, x].Sublist (A ++ x :: B) ↔ y ∈ A) ∧ ([x, y].Sublist (A ++ x :: B) ↔ y ∈ B) := by
  have hA : x ∉ A := fun h => (List.nodup_append.1 hL).2.2 x h x (by simp) rfl
  have hB : x ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hL).2.1).1
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨r, r', hr, hy, hx⟩ := List.cons_sublist_iff.1 h
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 hx)
    rw [← List.append_assoc] at hr
    rw [((List.append_cons_inj_of_notMem hA hB).1 hr).1]
    exact List.mem_append_left _ hy
  · exact (List.singleton_sublist.2 h).append (List.singleton_sublist.2 (by simp))
  · obtain ⟨r, r', hr, hx, hy⟩ := List.cons_sublist_iff.1 h
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
    rw [List.append_assoc, List.cons_append] at hr
    rw [((List.append_cons_inj_of_notMem hA hB).1 hr).2.2]
    exact List.mem_append_right _ (List.singleton_sublist.1 hy)
  · exact ((List.singleton_sublist.2 h).cons_cons x).trans (List.sublist_append_right _ _)

omit [DecidableEq σ] in
/-- The strands after and before the middle of a row. -/
theorem mem_of_pair_sublist {M : List σ} (hL : (A ++ (M ++ B)).Nodup) {y z : σ}
    (h : [y, z].Sublist (A ++ (M ++ B))) :
    (y ∈ M → z ∈ M ∨ z ∈ B) ∧ (z ∈ M → y ∈ A ∨ y ∈ M) := by
  constructor <;> intro hM <;> obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hM
  · rw [List.append_assoc, List.cons_append, ← List.append_assoc] at h hL
    rcases List.mem_append.1 ((pair_sublist_iff hL).2.1 h) with h | h
    exacts [.inl (by simp [h]), .inr h]
  · rw [List.append_assoc, List.cons_append, ← List.append_assoc] at h hL
    rcases List.mem_append.1 ((pair_sublist_iff hL).1.1 h) with h | h
    exacts [.inl h, .inr (by simp [h])]

/-- The visits of a strand in a half twist. -/
theorem mem_twistVisits (hL : L.Nodup) {y z : σ} {b : Bool} :
    (.inr (y, z), b) ∈ twistVisits (κ := κ) o L x ↔
      [y, z].Sublist L ∧ x = if b = o then y else z := by
  by_cases h : x ∈ L
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    have hA : x ∉ A := fun h => (List.nodup_append.1 hL).2.2 x h x (by simp) rfl
    rw [twistVisits_append hA, List.mem_append, List.mem_map, List.mem_map]
    simp only [Prod.mk.injEq, Sum.inr.injEq]
    constructor
    · rintro (⟨y, hy, ⟨rfl, rfl⟩, rfl⟩ | ⟨z, hz, ⟨rfl, rfl⟩, rfl⟩)
      · exact ⟨(pair_sublist_iff hL).1.2 hy, by simp⟩
      · exact ⟨(pair_sublist_iff hL).2.2 hz, by simp⟩
    · rintro ⟨hs, hx⟩
      split_ifs at hx with hb
      · subst hx hb
        exact .inr ⟨z, (pair_sublist_iff hL).2.1 hs, ⟨rfl, rfl⟩, rfl⟩
      · subst hx
        exact .inl ⟨y, (pair_sublist_iff hL).1.1 hs, ⟨rfl, rfl⟩, (Bool.eq_not_of_ne hb).symm⟩
  · rw [twistVisits_of_notMem h]
    refine iff_of_false List.not_mem_nil fun ⟨hs, hx⟩ => h ?_
    split_ifs at hx
    exacts [hx ▸ hs.subset (by simp), hx ▸ hs.subset (by simp)]

theorem inl_notMem_twistVisits {c : κ} {b : Bool} : (.inl c, b) ∉ twistVisits o L x := by
  induction L with
  | nil => simp [twistVisits]
  | cons y L ih =>
    rw [twistVisits]
    split_ifs <;> simp [ih]

/-- A strand does not come twice to the same crossing of a half twist. -/
theorem nodup_twistVisits (hL : L.Nodup) : (twistVisits (κ := κ) o L x).Nodup := by
  by_cases h : x ∈ L
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    have hA : x ∉ A := fun h => (List.nodup_append.1 hL).2.2 x h x (by simp) rfl
    rw [twistVisits_append hA, List.nodup_append]
    refine ⟨(List.nodup_append.1 hL).1.map fun y z h => by simpa using h,
      (List.nodup_cons.1 (List.nodup_append.1 hL).2.1).2.map fun y z h => by simpa using h,
      fun v hv w hw e => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
    obtain ⟨z, -, hz⟩ := List.mem_map.1 hw
    simp [← e] at hz
  · rw [twistVisits_of_notMem h]
    exact List.nodup_nil

end Rows

variable (D : LinkDiagram)

/-- The names of the crossings when a row of slots is twisted: those of the diagram, and pairs of
slots. -/
abbrev Name : Type :=
  Fin D.numCrossings ⊕ (Fin D.numCrossings × Fin 4) × (Fin D.numCrossings × Fin 4)

/-- What a visit becomes when the strands at the slots `L` are twisted: the crossing `d` is taken
out and those of `S` are turned over. -/
def nearVisits (o : Bool) (d : Fin D.numCrossings) (S : Finset (Fin D.numCrossings))
    (L : List (Fin D.numCrossings × Fin 4)) (v : Fin D.numCrossings × Bool) :
    List (Name D × Bool) :=
  (twistVisits o L (v.1, D.inSlot v.1 v.2)).reverse ++
    (if v.1 = d then [] else [(.inl v.1, v.2 ^^ decide (v.1 ∈ S))]) ++
      twistVisits o L (v.1, D.outSlot v.1 v.2)

/-- The word `w` of visits, with the crossing `d` taken out, those of `S` turned over, and a half
twist of the strands at the slots `L`. -/
def twistedWord (o : Bool) (w : List (Fin D.numCrossings × Bool)) (d : Fin D.numCrossings)
    (S : Finset (Fin D.numCrossings)) (L : List (Fin D.numCrossings × Fin 4)) :
    List (Name D × Bool) :=
  w.flatMap (nearVisits D o d S L)

/-- The signs of the crossings of a twisted word. -/
def twistSign (o : Bool) : Name D → Bool :=
  Sum.elim D.isPositive fun p => (D.isOutgoing p.1 != D.isOutgoing p.2) == o

variable {D} {o : Bool} {w : List (Fin D.numCrossings × Bool)} {d : Fin D.numCrossings}
  {S : Finset (Fin D.numCrossings)} {L : List (Fin D.numCrossings × Fin 4)}

theorem visitOfSlot_eq_iff {x : Fin D.numCrossings × Fin 4} {v : Fin D.numCrossings × Bool} :
    D.visitOfSlot x = v ↔ x = (v.1, D.inSlot v.1 v.2) ∨ x = (v.1, D.outSlot v.1 v.2) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := D.eq_slot_of_isOutgoing x
    rw [← h]
    split_ifs at this
    exacts [.inr this, .inl this]
  · rintro (rfl | rfl)
    exacts [D.visitOfSlot_inSlot _ _, D.visitOfSlot_outSlot _ _]

theorem inl_mem_nearVisits {v : Fin D.numCrossings × Bool} {c : Fin D.numCrossings} {b : Bool} :
    (.inl c, b) ∈ nearVisits D o d S L v ↔ c ≠ d ∧ v = (c, b ^^ decide (c ∈ S)) := by
  have h : ∀ x, (.inl c, b) ∉ twistVisits o L x := fun x => inl_notMem_twistVisits
  simp only [nearVisits, List.mem_append, List.mem_reverse, h, false_or, or_false]
  obtain ⟨a, b'⟩ := v
  by_cases hv : a = d
  · rw [if_pos hv]
    simp only [List.not_mem_nil, Prod.mk.injEq, false_iff]
    rintro ⟨h₁, rfl, -⟩
    exact h₁ hv
  · rw [if_neg hv, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq, Sum.inl.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨hv, rfl, by simp⟩
    · rintro ⟨-, rfl, rfl⟩
      exact ⟨rfl, by simp⟩

theorem inr_mem_nearVisits (hL : L.Nodup) {v : Fin D.numCrossings × Bool}
    {y z : Fin D.numCrossings × Fin 4} {b : Bool} :
    (.inr (y, z), b) ∈ nearVisits D o d S L v ↔
      [y, z].Sublist L ∧ v = D.visitOfSlot (if b = o then y else z) := by
  have h : (.inr (y, z), b) ∉ (if v.1 = d then [] else
      [((.inl v.1, v.2 ^^ decide (v.1 ∈ S)) : Name D × Bool)]) := by split_ifs <;> simp
  simp only [nearVisits, List.mem_append, List.mem_reverse, h, or_false, mem_twistVisits hL]
  rw [eq_comm (a := v), visitOfSlot_eq_iff, ← and_or_left, eq_comm (b := ite _ _ _),
    eq_comm (b := ite _ _ _)]

/-- The visits of a twisted word do not come twice. -/
theorem nodup_twistedWord (hw : w.Nodup) (hL : L.Nodup) : (twistedWord D o w d S L).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => ?_, hw.imp fun {v v'} hv n hn hn' => hv ?_⟩
  · have hne : (v.1, D.inSlot v.1 v.2) ≠ (v.1, D.outSlot v.1 v.2) := by
      rw [LinkDiagram.inSlot, LinkDiagram.outSlot, ne_eq, Prod.mk.injEq, not_and]
      intro _
      split_ifs <;> decide
    rw [nearVisits, List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.2 (nodup_twistVisits hL), by split_ifs <;> simp, ?_⟩,
      nodup_twistVisits hL, ?_⟩
    · rintro n hn m hm rfl
      split_ifs at hm
      · exact List.not_mem_nil hm
      · rw [List.mem_singleton.1 hm, List.mem_reverse] at hn
        exact inl_notMem_twistVisits hn
    · rintro ⟨c | ⟨y, z⟩, b⟩ hn m hm rfl
      · exact inl_notMem_twistVisits hm
      · rw [mem_twistVisits hL] at hm
        rcases List.mem_append.1 hn with hn | hn
        · rw [List.mem_reverse, mem_twistVisits hL] at hn
          exact hne (hn.2.trans hm.2.symm)
        · split_ifs at hn <;> simp at hn
  · obtain ⟨c | ⟨y, z⟩, b⟩ := n
    · exact (inl_mem_nearVisits.1 hn).2.trans (inl_mem_nearVisits.1 hn').2.symm
    · exact ((inr_mem_nearVisits hL).1 hn).2.trans ((inr_mem_nearVisits hL).1 hn').2.symm

/-- The names that occur in a twisted word. -/
theorem mem_twistedWord_iff (hw : ∀ v, v ∈ w) (hL : L.Nodup) {n : Name D × Bool} :
    n ∈ twistedWord D o w d S L ↔
      (∃ c ≠ d, n.1 = .inl c) ∨ ∃ y z, [y, z].Sublist L ∧ n.1 = .inr (y, z) := by
  rw [twistedWord, List.mem_flatMap]
  obtain ⟨c | ⟨y, z⟩, b⟩ := n
  · simp [inl_mem_nearVisits, hw]
  · simp [inr_mem_nearVisits hL, hw]

/-- A twisted word has a Gauss diagram. -/
theorem exists_isOfWord_twistedWord (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    (hL : L.Nodup) :
    ∃ (G : GaussDiagram) (e : _), IsOfWord G (twistedWord D o w d S L) (twistSign D o) e := by
  have hmem : ∀ v, v ∈ w := fun v => (hw.mem_iff v).2 ⟨v.1, rfl⟩
  obtain ⟨G, e, hG, -⟩ := exists_isOfWord (nodup_twistedWord (d := d) (S := S) (o := o) hw.nodup hL)
    (fun v hv => by rwa [mem_twistedWord_iff hmem hL] at hv ⊢) (twistSign D o)
  exact ⟨G, e, hG⟩

/-- A word may be read from any place. -/
theorem _root_.RefinedNotions.PassMove.IsOfWord.of_isRotated {ι : Type*} [DecidableEq ι]
    {G : GaussDiagram} {l l' : List (ι × Bool)} {s : ι → Bool} {e : Fin G.numArrows → ι}
    (h : IsOfWord G l s e) (hl : l ~r l') : IsOfWord G l' s e where
  nodup := hl.nodup_iff.1 h.nodup
  injective := h.injective
  mem_iff v := hl.mem_iff.symm.trans (h.mem_iff v)
  isPositive_eq := h.isPositive_eq
  next_eq v := by rw [← List.formPerm_eq_of_isRotated h.nodup hl, h.next_eq]
  numCircles_eq := h.numCircles_eq

/-- What a visit becomes is a part of the twisted word. -/
theorem infix_nearVisits {v : List (Fin D.numCrossings × Bool)} (hv : v <:+: w) :
    v.flatMap (nearVisits D o d S L) <:+: twistedWord D o w d S L := by
  obtain ⟨p, q, rfl⟩ := hv
  exact ⟨p.flatMap (nearVisits D o d S L), q.flatMap (nearVisits D o d S L), by
    rw [twistedWord, List.flatMap_append, List.flatMap_append]⟩

/-- The visits of a strand through a crossing of the diagram, read from one of its slots. -/
theorem infix_through (hw : ∀ v, v ∈ w) {x : Fin D.numCrossings × Fin 4} (hx : x.1 ≠ d) :
    along (!D.isOutgoing x) ((twistVisits o L x).reverse ++
      (.inl x.1, (D.visitOfSlot x).2 ^^ decide (x.1 ∈ S)) :: twistVisits o L (D.opposite x)) <:+:
        twistedWord D o w d S L := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem (hw (D.visitOfSlot x))
  refine .trans ?_ (infix_nearVisits (v := [D.visitOfSlot x]) ⟨p, q, by simp [hpq]⟩)
  rw [List.flatMap_singleton, nearVisits, if_neg (by exact hx)]
  have ho := D.isOutgoing_opposite x
  cases h : D.isOutgoing x
  · have e := D.outSlot_visitOfSlot (x := D.opposite x) (by rw [ho, h]; rfl)
    rw [D.visitOfSlot_opposite] at e
    rw [D.inSlot_visitOfSlot h, e, List.append_assoc]
    exact List.infix_rfl
  · have e := D.inSlot_visitOfSlot (x := D.opposite x) (by rw [ho, h]; rfl)
    rw [D.visitOfSlot_opposite] at e
    rw [D.outSlot_visitOfSlot h, e, Bool.not_true, along, if_neg Bool.false_ne_true,
      List.reverse_append, List.reverse_cons, List.reverse_reverse]
    exact List.infix_rfl

/-- The visits of the strand at a slot. -/
theorem infix_twistVisits (hw : ∀ v, v ∈ w) (x : Fin D.numCrossings × Fin 4) :
    along (D.isOutgoing x) (twistVisits o L x) <:+: twistedWord D o w d S L := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem (hw (D.visitOfSlot x))
  refine .trans ?_ (infix_nearVisits (v := [D.visitOfSlot x]) ⟨p, q, by simp [hpq]⟩)
  rw [List.flatMap_singleton, nearVisits]
  cases h : D.isOutgoing x
  · rw [D.inSlot_visitOfSlot h, List.append_assoc]
    exact (List.prefix_append _ _).isInfix
  · rw [D.outSlot_visitOfSlot h]
    exact (List.suffix_append _ _).isInfix

/-- The visits of a strand along an edge, when the word is read from a suitable place. -/
theorem exists_infix_edge (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    (x : Fin D.numCrossings × Fin 4) :
    ∃ w', w ~r w' ∧ along (D.isOutgoing x) (twistVisits o L x ++
      (twistVisits o L (D.edge x)).reverse) <:+: twistedWord D o w' d S L := by
  have key : ∀ x : Fin D.numCrossings × Fin 4, D.isOutgoing x = true → ∃ w', w ~r w' ∧
      twistVisits o L x ++ (twistVisits o L (D.edge x)).reverse <:+:
        twistedWord D o w' d S L := by
    intro x hx
    have hx' : D.isOutgoing (D.edge x) = false := by rw [D.isOutgoing_edge, hx]; rfl
    have hmem : ∀ v, v ∈ w := fun v => (hw.mem_iff v).2 ⟨v.1, rfl⟩
    obtain ⟨p, q, hpq⟩ := List.append_of_mem (hmem (D.visitOfSlot x))
    have hr : w ~r D.visitOfSlot x :: (q ++ p) := by
      rw [hpq]
      exact List.isRotated_append
    have hnext := (hw.next_eq (D.visitOfSlot x)).symm
    rw [next_visitOfSlot hx, List.formPerm_eq_of_isRotated hw.nodup hr] at hnext
    rcases hqp : q ++ p with _ | ⟨v, t⟩
    · have := hr.mem_iff.1 (hmem ((D.visitOfSlot x).1, !(D.visitOfSlot x).2))
      rw [hqp, List.mem_singleton, Prod.ext_iff] at this
      simp at this
    · rw [hqp] at hr hnext
      have hv : v = D.visitOfSlot (D.edge x) :=
        (List.formPerm_apply_head _ _ _ (hr.nodup_iff.1 hw.nodup)).symm.trans hnext
      refine ⟨_, hr, .trans ?_ (infix_nearVisits (v := [D.visitOfSlot x, v]) ⟨[], t, by simp⟩)⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hv]
      rw [nearVisits, nearVisits, D.outSlot_visitOfSlot hx, D.inSlot_visitOfSlot hx']
      generalize (twistVisits o L ((D.visitOfSlot x).1, _)).reverse ++ _ = P
      generalize twistVisits o L ((D.visitOfSlot (D.edge x)).1, _) = Q
      generalize (if (D.visitOfSlot (D.edge x)).1 = d then [] else _) = M
      exact ⟨P, M ++ Q, by simp only [List.append_assoc]⟩
  cases h : D.isOutgoing x
  · obtain ⟨w', hr, hw'⟩ := key (D.edge x) (by rw [D.isOutgoing_edge, h]; rfl)
    refine ⟨w', hr, ?_⟩
    rw [D.edge_edge] at hw'
    simpa [along] using hw'
  · exact key x h

/-- Dropping slots from a twisted row near a visit. -/
theorem filter_nearVisits (hL : L.Nodup) (p : Fin D.numCrossings × Fin 4 → Bool)
    {q : Name D → Bool} (hq : ∀ c, q (.inl c) = true)
    (hq' : ∀ y z, q (.inr (y, z)) = (p y && p z)) (v : Fin D.numCrossings × Bool) :
    (nearVisits D o d S L v).filter (fun v => q v.1) = nearVisits D o d S (L.filter p) v := by
  rw [nearVisits, nearVisits, List.filter_append, List.filter_append,
    List.filter_reverse, filter_twistVisits hL p hq', filter_twistVisits hL p hq']
  congr 2
  split_ifs <;> simp [hq]

/-- Dropping slots from a twisted row. -/
theorem filter_twistedWord (hL : L.Nodup) (p : Fin D.numCrossings × Fin 4 → Bool)
    {q : Name D → Bool} (hq : ∀ c, q (.inl c) = true)
    (hq' : ∀ y z, q (.inr (y, z)) = (p y && p z)) :
    (twistedWord D o w d S L).filter (fun v => q v.1) = twistedWord D o w d S (L.filter p) := by
  rw [twistedWord, twistedWord, List.filter_flatMap]
  exact congrArg (List.flatMap · w) (funext (filter_nearVisits hL p hq hq'))

end RefinedNotions.HalfTwist
