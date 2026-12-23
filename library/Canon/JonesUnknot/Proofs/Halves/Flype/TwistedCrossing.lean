/-
A half twist is pulled over a crossing.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype.TwistedEdge

/-!
# Pulling a half twist over a crossing

A line that runs round a crossing of a knot diagram can be pulled over this crossing, also when the
strands through the line get a half twist beside it. The crossing is then turned over.

## Main results

* `RefinedNotions.HalfTwist.isVirtuallyEquivalent_born`
-/

open Canon Function RefinedNotions.PassMove

namespace RefinedNotions.HalfTwist

/-- The rows of two strands that cross one another and get a half twist at all four ends. -/
def crossedRows (o m p q : Bool) : List (List (Fin 7 × Bool)) :=
  [along p [(2, o), (1, o), (0, o), (6, !m), (1, !o), (3, !o), (5, o)],
   along q [(4, o), (3, o), (0, !o), (6, m), (2, !o), (4, !o), (5, !o)]]

/-- The signs of the crossings of two strands that cross one another and get a half twist. -/
def crossedSign (o m p q : Bool) : Fin 7 → Bool :=
  ![((!p) != !q) == o, ((!p) != p) == o, ((!p) != q) == o, ((!q) != p) == o, ((!q) != q) == o,
    (p != q) == o, m != ((!p) == !q)]

/-- The moves that take out all crossings but one. -/
def crossedMoves (o m : Bool) : List (Move (Fin 7)) :=
  if m == o then [if o then .slide 0 1 3 else .slide 3 1 0, .cancel 3 6, .untwist 1, .cancel 0 2,
    .untwist 4]
  else [.cancel 0 6, .untwist 1, if o then .slide 3 4 2 else .slide 2 4 3, .untwist 4, .cancel 2 5]

/-- The crossing that stays. -/
def lastCrossing (o m : Bool) : Fin 7 := if m == o then 5 else 3

theorem crossedMoves_run (o m p q : Bool) :
    Move.run (crossedSign o m p q) (crossedMoves o m) (crossedRows o m p q) = true := by
  revert o m p q
  decide

theorem crossedSign_lastCrossing (o m p q : Bool) :
    crossedSign o m p q (lastCrossing o m) = (m != ((!p) == !q)) := by
  revert o m p q
  decide

theorem mem_dropped_crossedMoves (o m : Bool) (i : Fin 7) :
    i ∈ (crossedMoves o m).flatMap Move.dropped ↔ i ≠ lastCrossing o m := by
  revert o m i
  decide

/-- The signs of the crossings of an earlier strand with the two strands. -/
theorem aroundSign_before (o m r p q : Bool) :
    ![(r != !p) == o, (r != !q) == o, (r != p) == o, (r != q) == o, m != ((!p) == !q)] =
      aroundSign o o (!m) r p q := by
  revert o m r p q
  decide

/-- The signs of the crossings of a later strand with the two strands. -/
theorem aroundSign_after (o m r p q : Bool) :
    ![((!p) != r) == o, ((!q) != r) == o, (p != r) == o, (q != r) == o, m != ((!p) == !q)] =
      aroundSign (!o) o m r p q := by
  revert o m r p q
  decide

variable {D : LinkDiagram} {o : Bool} {w : List (Fin D.numCrossings × Bool)}
  {c d : Fin D.numCrossings} {S : Finset (Fin D.numCrossings)}
  {A B : List (Fin D.numCrossings × Fin 4)} {G H : GaussDiagram}
  {e : Fin G.numArrows → Name D} {e' : Fin H.numArrows → Name D}

/-- The four slots of a crossing in clockwise order, with their strands. -/
theorem exists_clockwiseSlots_eq (D : LinkDiagram) (c : Fin D.numCrossings) (k : Fin 4) :
    ∃ s₁ s₂ s₃ s₄ m, D.clockwiseSlots c k = [s₁, s₂, s₃, s₄] ∧ D.opposite s₁ = s₃ ∧
      D.opposite s₂ = s₄ ∧ D.visitOfSlot s₁ = (c, m) ∧ D.visitOfSlot s₂ = (c, !m) ∧
      D.isPositive c = (m != (D.isOutgoing s₁ == D.isOutgoing s₂)) := by
  refine ⟨_, _, _, _, _, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · show (c, k + 3 + 2) = (c, k + 1)
    rw [add_assoc]
    rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> cases h : D.isPositive c <;> simp [LinkDiagram.isOutgoing, h]

/-- **A half twist is pulled over a crossing that the row passes on all four sides.** -/
theorem isVirtuallyEquivalent_born (hw : IsOfWord D.gaussDiagram w D.isPositive id) (k : Fin 4)
    (hcd : c ≠ d) (hcS : c ∉ S) (hL : (A ++ (D.clockwiseSlots c k ++ B)).Nodup)
    (hG : IsOfWord G (twistedWord D o w d (insert c S) (A ++ (D.clockwiseSlots c k ++ B)))
      (twistSign D o) e)
    (hH : IsOfWord H (twistedWord D o w d S (A ++ B)) (twistSign D o) e') :
    G.IsVirtuallyEquivalent H := by
  have hmem : ∀ v, v ∈ w := fun v => (hw.mem_iff v).2 ⟨v.1, rfl⟩
  have hc : ∀ x ∈ A ++ B, x.1 ≠ c := fun x hx h => by
    have hx' := UnorientedDiagram.mem_clockwiseSlots (k := k).2 h
    rw [List.nodup_append] at hL
    rcases List.mem_append.1 hx with hx | hx
    · exact hL.2.2 x hx x (List.mem_append_left _ hx') rfl
    · exact (List.nodup_append.1 hL.2.1).2.2 x hx' x hx rfl
  have hs : ∀ x, x.1 = c ↔ x ∈ D.clockwiseSlots c k := fun x =>
    UnorientedDiagram.mem_clockwiseSlots.symm
  obtain ⟨s₁, s₂, s₃, s₄, m, he, h₁₃, h₂₄, hv₁, hv₂, hp⟩ := exists_clockwiseSlots_eq D c k
  rw [he] at hs hL hG
  have ho₃ : D.isOutgoing s₁ = !D.isOutgoing s₃ := by
    rw [← h₁₃, D.isOutgoing_opposite, Bool.not_not]
  have ho₄ : D.isOutgoing s₂ = !D.isOutgoing s₄ := by
    rw [← h₂₄, D.isOutgoing_opposite, Bool.not_not]
  have hc₁ : s₁.1 = c := congrArg Prod.fst hv₁
  have hc₂ : s₂.1 = c := congrArg Prod.fst hv₂
  have hm₁ : (D.visitOfSlot s₁).2 = m := congrArg Prod.snd hv₁
  have hm₂ : (D.visitOfSlot s₂).2 = !m := congrArg Prod.snd hv₂
  have hn := (List.nodup_append.1 (List.nodup_append.1 hL).2.1).1
  have hn' : (s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₁ ≠ s₄) ∧ (s₂ ≠ s₃ ∧ s₂ ≠ s₄) ∧ s₃ ≠ s₄ := by
    simpa [List.nodup_cons] using hn
  obtain ⟨⟨n₁₂, n₁₃, n₁₄⟩, ⟨n₂₃, n₂₄⟩, n₃₄⟩ := hn'
  have hA : ∀ a ∈ A, a.1 ≠ c := fun a ha => hc a (List.mem_append_left _ ha)
  have hB : ∀ b ∈ B, b.1 ≠ c := fun b hb => hc b (List.mem_append_right _ hb)
  have hsA : ∀ x, x.1 = c → x ∉ A := fun x hx h => hA x h hx
  have ht₁ := twistVisits_append (κ := Fin D.numCrossings) (o := o) (A := A) (x := s₁)
    (B := s₂ :: s₃ :: s₄ :: B) (hsA _ hc₁)
  have ht₂ := twistVisits_append (κ := Fin D.numCrossings) (o := o) (A := A ++ [s₁]) (x := s₂)
    (B := s₃ :: s₄ :: B) (by simp [hsA _ hc₂, n₁₂.symm])
  have hc₃ : s₃.1 = c := (hs s₃).2 (by simp)
  have hc₄ : s₄.1 = c := (hs s₄).2 (by simp)
  have ht₃ := twistVisits_append (κ := Fin D.numCrossings) (o := o) (A := A ++ [s₁, s₂]) (x := s₃)
    (B := s₄ :: B) (by simp [hsA _ hc₃, n₁₃.symm, n₂₃.symm])
  have ht₄ := twistVisits_append (κ := Fin D.numCrossings) (o := o) (A := A ++ [s₁, s₂, s₃])
    (x := s₄) (B := B) (by simp [hsA _ hc₄, n₁₄.symm, n₂₄.symm, n₃₄.symm])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ht₁ ht₂ ht₃ ht₄ hG hL
  have hU := infix_through (o := o) (S := insert c S) (L := A ++ s₁ :: s₂ :: s₃ :: s₄ :: B) hmem
    (hc₁ ▸ hcd)
  have hV := infix_through (o := o) (S := insert c S) (L := A ++ s₁ :: s₂ :: s₃ :: s₄ :: B) hmem
    (hc₂ ▸ hcd)
  rw [h₁₃, ht₁, ht₃, hc₁, hm₁, decide_eq_true (Finset.mem_insert_self c S), Bool.xor_true] at hU
  rw [h₂₄, ht₂, ht₄, hc₂, hm₂, decide_eq_true (Finset.mem_insert_self c S), Bool.xor_true] at hV
  rw [ho₃, Bool.not_not] at hU
  rw [ho₄, Bool.not_not] at hV
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.reverse_append, List.reverse_cons] at hU hV
  set p := D.isOutgoing s₃
  set q := D.isOutgoing s₄
  set l := twistedWord D o w d (insert c S) (A ++ s₁ :: s₂ :: s₃ :: s₄ :: B) with hl
  have hinj : Injective ![s₁, s₂, s₃, s₄] := by
    refine List.nodup_ofFn.1 ?_
    simpa [List.ofFn_succ] using hn
  -- the strands before the crossing are pulled away
  let k₁ : Name D → Bool := Sum.elim (fun _ => true) fun n =>
    !(decide (n.1 ∈ A) && decide (n.2.1 = c))
  obtain ⟨K₁, e₁, hK₁⟩ := hG.exists_filter k₁
  have h₁ : G.IsVirtuallyEquivalent K₁ := by
    refine hG.isVirtuallyEquivalent_of_circles (ys := A)
      (u := fun a i => .inr (a, ![s₁, s₂, s₃, s₄] i)) (r := D.isOutgoing) (c := .inl c) (t := o)
      (z := o) (b := !m) (p := p) (q := q) hK₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c' | ⟨y, z⟩, b⟩ -
      · simp [k₁]
      · simp only [k₁, Sum.elim_inr, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, hs,
          Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨hy, hz⟩
          refine ⟨y, hy, ?_⟩
          simpa [Fin.exists_fin_succ] using hz
        · rintro ⟨_, hy, i, rfl, rfl⟩
          exact ⟨hy, by fin_cases i <;> simp⟩
    · exact (List.nodup_append.1 hL).1
    · intro y i y' i' h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, hinj h.2⟩
    · simp
    · intro a ha
      exact (along_infix (infix_twistVisits_of_mem_left (P := A) (M := [s₁, s₂, s₃, s₄]) hL
        ha)).trans (infix_twistVisits hmem a)
    · refine (along_infix ⟨(B.map fun b => (.inr (s₁, b), o)).reverse ++
        [(.inr (s₁, s₄), o), (.inr (s₁, s₃), o), (.inr (s₁, s₂), o)],
        (.inr (s₁, s₃), !o) :: (.inr (s₂, s₃), !o) :: (.inr (s₃, s₄), o) ::
          B.map fun b => (.inr (s₃, b), o), ?_⟩).trans hU
      simp
    · refine (along_infix ⟨(B.map fun b => (.inr (s₂, b), o)).reverse ++
        [(.inr (s₂, s₄), o), (.inr (s₂, s₃), o), (.inr (s₁, s₂), !o)],
        (.inr (s₁, s₄), !o) :: (.inr (s₂, s₄), !o) :: (.inr (s₃, s₄), !o) ::
          B.map fun b => (.inr (s₄, b), o), ?_⟩).trans hV
      simp
    · intro a _
      simp only [twistSign, Sum.elim_inl, Sum.elim_inr, hp, ho₃, ho₄, Matrix.cons_val]
      exact aroundSign_before o m (D.isOutgoing a) p q
  -- all crossings of the two strands but one are taken out
  let f : Fin 7 → Name D := ![.inr (s₁, s₂), .inr (s₁, s₃), .inr (s₁, s₄), .inr (s₂, s₃),
    .inr (s₂, s₄), .inr (s₃, s₄), .inl c]
  have hf : Injective f := List.nodup_ofFn.1 (by
    simp [f, List.ofFn_succ, n₁₂, n₁₃, n₂₃, n₂₄, n₃₄])
  let k₂ : Name D → Bool := fun n =>
    decide (∀ i, i ≠ lastCrossing o m → f i ≠ n)
  obtain ⟨K₂, e₂, hK₂⟩ := hK₁.exists_filter k₂
  have hkA : ∀ z, z.1 = c → (A.map fun a => ((.inr (a, z), !o) : Name D × Bool)).filter
      (fun v => k₁ v.1) = [] := fun z hz =>
    filter_map_drop fun a ha => by simp [k₁, hz, ha]
  have hkB : ∀ z, z.1 = c → (B.map fun b => ((.inr (z, b), o) : Name D × Bool)).filter
      (fun v => k₁ v.1) = B.map fun b => (.inr (z, b), o) := fun z hz =>
    filter_map_keep fun b hb => by simp [k₁, hB b hb]
  have hkf : ∀ i, k₁ (f i) = true := fun i => by
    fin_cases i <;> simp [k₁, f, hsA, hc₁, hc₂, hc₃]
  have g₁₂ : k₁ (.inr (s₁, s₂)) = true := hkf 0
  have g₁₃ : k₁ (.inr (s₁, s₃)) = true := hkf 1
  have g₁₄ : k₁ (.inr (s₁, s₄)) = true := hkf 2
  have g₂₃ : k₁ (.inr (s₂, s₃)) = true := hkf 3
  have g₂₄ : k₁ (.inr (s₂, s₄)) = true := hkf 4
  have g₃₄ : k₁ (.inr (s₃, s₄)) = true := hkf 5
  have g₀ : k₁ (.inl c) = true := hkf 6
  have hU₁ := hU.filter fun v => k₁ v.1
  have hV₁ := hV.filter fun v => k₁ v.1
  simp only [filter_along, List.filter_append, List.filter_reverse, List.filter_cons, g₁₂, g₁₃, g₁₄,
    g₂₃, g₃₄, g₀, if_true, hkA s₁ hc₁, hkA s₃ hc₃, hkB s₁ hc₁, hkB s₃ hc₃, List.reverse_nil,
    List.nil_append] at hU₁
  simp only [filter_along, List.filter_append, List.filter_reverse, List.filter_cons, g₁₂, g₁₄,
    g₂₃, g₂₄, g₃₄, g₀, if_true, hkA s₂ hc₂, hkA s₄ hc₄, hkB s₂ hc₂, hkB s₄ hc₄, List.reverse_nil,
    List.nil_append, Bool.not_not] at hV₁
  have hsf : ∀ i, twistSign D o (f i) = crossedSign o m p q i := fun i => by
    rw [crossedSign, ← ho₃, ← ho₄, ← hp]
    fin_cases i <;> rfl
  have h₂ : K₁.IsVirtuallyEquivalent K₂ := by
    refine hK₁.isVirtuallyEquivalent_of_run hf (ms := crossedMoves o m) (R := crossedRows o m p q)
      ?_ ?_ (e' := e₂) ?_
    · rw [← crossedMoves_run o m p q]
      congr 1
      exact funext hsf
    · intro row hrow
      simp only [crossedRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl
      · rw [map_along]
        exact (along_infix ⟨(B.map fun b => (.inr (s₁, b), o)).reverse,
          B.map fun b => (.inr (s₃, b), o), by simp [f]⟩).trans hU₁
      · rw [map_along]
        exact (along_infix ⟨(B.map fun b => (.inr (s₂, b), o)).reverse,
          B.map fun b => (.inr (s₄, b), o), by simp [f]⟩).trans hV₁
    · convert hK₂ using 3 with v
      rw [decide_eq_decide, List.mem_map]
      simp only [mem_dropped_crossedMoves, not_exists, not_and]
  -- the strands after the crossing are pulled away
  have hfc : ∀ i z b, f i = .inr (z, b) → z.1 = c ∧ b.1 = c := fun i z b h => by
    fin_cases i <;> simp [f] at h <;> simp [← h.1, ← h.2, hc₁, hc₂, hc₃, hc₄]
  have hkB₂ : ∀ z, (B.map fun b => ((.inr (z, b), o) : Name D × Bool)).filter
      (fun v => k₂ v.1) = B.map fun b => (.inr (z, b), o) := fun z =>
    filter_map_keep fun b hb => decide_eq_true fun i _ h => hB b hb (hfc i z b h).2
  have hkf₂ : ∀ i, k₂ (f i) = decide (i = lastCrossing o m) := fun i =>
    decide_eq_decide.2 ⟨fun h => by_contra fun h' => h i h' rfl,
      fun h j hj hji => hj ((hf hji).trans h)⟩
  have hU₂ : along p ((B.map fun b => ((.inr (s₁, b), o) : Name D × Bool)).reverse ++
      (f (lastCrossing o m), m) :: B.map fun b => (.inr (s₃, b), o)) <:+:
        (l.filter fun v => k₁ v.1).filter fun v => k₂ v.1 := by
    convert hU₁.filter fun v => k₂ v.1 using 1
    simp only [filter_along, List.filter_append, List.filter_reverse, List.filter_cons, hkB₂]
    simp only [show k₂ (.inr (s₁, s₂)) = _ from hkf₂ 0, show k₂ (.inr (s₁, s₃)) = _ from hkf₂ 1,
      show k₂ (.inr (s₁, s₄)) = _ from hkf₂ 2, show k₂ (.inr (s₂, s₃)) = _ from hkf₂ 3,
      show k₂ (.inr (s₃, s₄)) = _ from hkf₂ 5, show k₂ (.inl c) = _ from hkf₂ 6]
    cases o <;> cases m <;> simp [lastCrossing, f]
  have hV₂ : along q ((B.map fun b => ((.inr (s₂, b), o) : Name D × Bool)).reverse ++
      (f (lastCrossing o m), !m) :: B.map fun b => (.inr (s₄, b), o)) <:+:
        (l.filter fun v => k₁ v.1).filter fun v => k₂ v.1 := by
    convert hV₁.filter fun v => k₂ v.1 using 1
    simp only [filter_along, List.filter_append, List.filter_reverse, List.filter_cons, hkB₂]
    simp only [show k₂ (.inr (s₁, s₂)) = _ from hkf₂ 0, show k₂ (.inr (s₂, s₄)) = _ from hkf₂ 4,
      show k₂ (.inr (s₁, s₄)) = _ from hkf₂ 2, show k₂ (.inr (s₂, s₃)) = _ from hkf₂ 3,
      show k₂ (.inr (s₃, s₄)) = _ from hkf₂ 5, show k₂ (.inl c) = _ from hkf₂ 6]
    cases o <;> cases m <;> simp [lastCrossing, f]
  let k₃ : Name D → Bool := Sum.elim (fun _ => true) fun n =>
    !(decide (n.1.1 = c) && decide (n.2 ∈ B))
  obtain ⟨K₃, e₃, hK₃⟩ := hK₂.exists_filter k₃
  have h₃ : K₂.IsVirtuallyEquivalent K₃ := by
    refine hK₂.isVirtuallyEquivalent_of_circles (ys := B)
      (u := fun b i => .inr (![s₁, s₂, s₃, s₄] i, b)) (r := D.isOutgoing)
      (c := f (lastCrossing o m)) (t := !o) (z := o) (b := m) (p := p) (q := q) hK₃
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c' | ⟨y, z⟩, b⟩ -
      · simp [k₃]
      · simp only [k₃, Sum.elim_inr, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, hs,
          Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨hy, hz⟩
          refine ⟨z, hz, ?_⟩
          simpa [Fin.exists_fin_succ] using hy
        · rintro ⟨_, hz, i, rfl, rfl⟩
          exact ⟨by fin_cases i <;> simp, hz⟩
    · exact (List.nodup_append.1 (List.nodup_append.1
        (show (A ++ ([s₁, s₂, s₃, s₄] ++ B)).Nodup from hL)).2.1).2.1
    · intro y i y' i' h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨h.2, hinj h.1⟩
    · exact fun b hb i h => hB b hb (hfc _ _ _ h.symm).2
    · intro b hb
      have h : along (D.isOutgoing b) ([s₁, s₂, s₃, s₄].map fun z => (.inr (z, b), !o)) <:+: l :=
        (along_infix (infix_twistVisits_of_mem_right (P := A) (M := [s₁, s₂, s₃, s₄]) hL hb)).trans
          (infix_twistVisits hmem b)
      have h := (h.filter fun v => k₁ v.1).filter fun v => k₂ v.1
      rw [filter_along, filter_along, filter_map_keep fun z hz => by simp [k₁, hB b hb],
        filter_map_keep fun z hz => by
          exact decide_eq_true fun i _ h => hB b hb (hfc i z b h).2] at h
      exact h
    · rw [Bool.not_not]
      exact hU₂
    · rw [Bool.not_not]
      exact hV₂
    · intro b _
      rw [hsf, crossedSign_lastCrossing]
      simp only [twistSign, Sum.elim_inr, ho₃, ho₄, Matrix.cons_val]
      exact aroundSign_after o m (D.isOutgoing b) p q
  -- the crossing that stays is the old one, turned back
  have hkc : k₂ (.inl c) = false := by
    rw [show k₂ (.inl c) = _ from hkf₂ 6]
    cases o <;> cases m <;> rfl
  let r : Name D → Name D := fun n => if n = f (lastCrossing o m) then .inl c else n
  have hlast : ∃ y z, f (lastCrossing o m) = .inr (y, z) ∧
      [y, z].Sublist (A ++ s₁ :: s₂ :: s₃ :: s₄ :: B) ∧ (y.1 = c ∧ z.1 = c) ∧
        ∀ b, D.visitOfSlot (if b = o then y else z) = (c, b) := by
    have hv₃ : D.visitOfSlot s₃ = (c, m) := by rw [← h₁₃, D.visitOfSlot_opposite, hv₁]
    have hv₄ : D.visitOfSlot s₄ = (c, !m) := by rw [← h₂₄, D.visitOfSlot_opposite, hv₂]
    rcases eq_or_ne m o with rfl | hmo
    · refine ⟨s₃, s₄, by simp [lastCrossing, f], ((List.sublist_append_left [s₃, s₄] B).trans
        (List.sublist_append_right [s₁, s₂] _)).trans (List.sublist_append_right A _),
        ⟨hc₃, hc₄⟩, fun b => ?_⟩
      split_ifs with hb
      · rw [hv₃, hb]
      · rw [hv₄, Bool.eq_not_of_ne hb]
    · refine ⟨s₂, s₃, by simp [lastCrossing, f, hmo], ((List.sublist_append_left [s₂, s₃]
        (s₄ :: B)).trans (List.sublist_append_right [s₁] _)).trans (List.sublist_append_right A _),
        ⟨hc₂, hc₃⟩, fun b => ?_⟩
      split_ifs with hb
      · rw [hv₂, hb, Bool.eq_not_of_ne hmo, Bool.not_not]
      · rw [hv₃, Bool.eq_not_of_ne hb, Bool.eq_not_of_ne hmo]
  have hr : (((l.filter fun v => k₁ v.1).filter fun v => k₂ v.1).filter fun v => k₃ v.1).map
      (Prod.map r id) = twistedWord D o w d S (A ++ B) := by
    rw [hl, twistedWord, twistedWord, List.filter_flatMap, List.filter_flatMap, List.filter_flatMap,
      List.map_flatMap]
    refine List.flatMap_congr fun v hv => ?_
    have hord : ∀ {y z}, [y, z].Sublist (A ++ s₁ :: s₂ :: s₃ :: s₄ :: B) →
        (y.1 = c → z.1 ≠ c → z ∈ B) ∧ (z.1 = c → y.1 ≠ c → y ∈ A) := fun {y z} h => by
      have h := mem_of_pair_sublist (M := [s₁, s₂, s₃, s₄]) hL h
      rw [← hs, ← hs] at h
      exact ⟨fun h₁ h₂ => (h.1 h₁).resolve_left h₂, fun h₁ h₂ => (h.2 h₁).resolve_right h₂⟩
    by_cases hvc : v.1 = c
    · obtain ⟨y, z, hyz, hsub, ⟨hyc, hzc⟩, hvis⟩ := hlast
      have hnd := (List.nodup_flatMap.1 hG.nodup).1 v hv
      suffices h : ((((nearVisits D o d (insert c S) (A ++ s₁ :: s₂ :: s₃ :: s₄ :: B) v).filter
          fun v => k₁ v.1).filter fun v => k₂ v.1).filter fun v => k₃ v.1) =
            [(f (lastCrossing o m), v.2)] by
        have hcn : ∀ i, (v.1, i) ∉ A ++ B := fun i h => hc _ h hvc
        rw [h, nearVisits, twistVisits_of_notMem (hcn _), twistVisits_of_notMem (hcn _), hvc,
          if_neg hcd, decide_eq_false hcS, Bool.xor_false]
        simp [r]
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (((hnd.filter _).filter _).filter _)
        (List.nodup_singleton _)).2 fun n => ?_)
      rw [List.mem_filter, List.mem_filter, List.mem_filter, List.mem_singleton]
      constructor
      · rintro ⟨⟨⟨hn, p₁⟩, p₂⟩, p₃⟩
        obtain ⟨c' | ⟨y', z'⟩, b⟩ := n
        · obtain ⟨-, rfl⟩ := inl_mem_nearVisits.1 hn
          rw [show c' = c from hvc, hkc] at p₂
          exact absurd p₂ Bool.false_ne_true
        · obtain ⟨hsub', hv'⟩ := (inr_mem_nearVisits hL).1 hn
          have hyz' : y'.1 = c ∧ z'.1 = c := by
            have h₀ : y'.1 = c ∨ z'.1 = c := by
              have h₀ : (D.visitOfSlot (if b = o then y' else z')).1 = c := hv' ▸ hvc
              split_ifs at h₀
              exacts [.inl h₀, .inr h₀]
            by_contra h
            rcases h₀ with h₀ | h₀
            · have h₁ : z'.1 ≠ c := fun h₁ => h ⟨h₀, h₁⟩
              simp [k₃, h₀, (hord hsub').1 h₀ h₁] at p₃
            · have h₁ : y'.1 ≠ c := fun h₁ => h ⟨h₁, h₀⟩
              simp [k₁, h₀, (hord hsub').2 h₀ h₁] at p₁
          obtain ⟨i, hi⟩ : ∃ i, f i = .inr (y', z') := by
            have h := hsub'.filter fun x => decide (x.1 = c)
            have hAc : A.filter (fun x => decide (x.1 = c)) = [] :=
              List.filter_eq_nil_iff.2 fun a ha => by simp [hA a ha]
            have hBc : B.filter (fun x => decide (x.1 = c)) = [] :=
              List.filter_eq_nil_iff.2 fun b hb => by simp [hB b hb]
            simp only [List.filter_cons, List.filter_append, hAc, hBc, hc₁, hc₂, hc₃, hc₄, hyz'.1,
              hyz'.2, decide_true, if_true, List.filter_nil, List.nil_append] at h
            rw [← List.mem_sublists'] at h
            simp [List.sublists'_cons] at h
            rcases h with h | h | h | h | h | h <;> rw [h.1, h.2]
            exacts [⟨5, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
          rw [← hi, hkf₂, decide_eq_true_eq] at p₂
          rw [p₂, hyz, Sum.inr.injEq, Prod.mk.injEq] at hi
          rw [← hi.1, ← hi.2, hvis] at hv'
          rw [hyz, hv', hi.1, hi.2]
      · rintro rfl
        have hlk : k₂ (f (lastCrossing o m)) = true := (hkf₂ _).trans (decide_eq_true rfl)
        refine ⟨⟨⟨?_, ?_⟩, hlk⟩, ?_⟩
        · rw [hyz, inr_mem_nearVisits hL, hvis]
          exact ⟨hsub, Prod.ext hvc rfl⟩
        · exact hkf _
        · rw [hyz]
          simp [k₃, hyc]
          exact fun h => hB _ h hzc
    · let q : Name D → Bool := Sum.elim (fun _ => true) fun n =>
        decide (n.1.1 ≠ c) && decide (n.2.1 ≠ c)
      have hLc : (A ++ s₁ :: s₂ :: s₃ :: s₄ :: B).filter (fun x => decide (x.1 ≠ c)) = A ++ B := by
        rw [List.filter_append, List.filter_eq_self.2 fun a ha => by simp [hA a ha]]
        simp only [List.filter_cons, hc₁, hc₂, hc₃, hc₄, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, if_false]
        rw [List.filter_eq_self.2 fun b hb => by simp [hB b hb]]
      have hSv : nearVisits D o d (insert c S) (A ++ B) v = nearVisits D o d S (A ++ B) v := by
        rw [nearVisits, nearVisits]
        simp [Finset.mem_insert, hvc]
      rw [List.filter_filter, List.filter_filter, List.filter_congr (q := fun v => q v.1),
        filter_nearVisits hL (fun x => decide (x.1 ≠ c)) (fun _ => rfl) fun _ _ => rfl, hLc, hSv]
      · refine (List.map_congr_left fun n hn => ?_).trans (List.map_id _)
        obtain ⟨y, z, hyz, -, ⟨hyc, -⟩, -⟩ := hlast
        refine Prod.ext (if_neg fun h => ?_) rfl
        rw [hyz] at h
        obtain ⟨n, b⟩ := n
        subst h
        exact hc y (((inr_mem_nearVisits (hLc ▸ hL.filter _)).1 hn).1.subset (by simp)) hyc
      · rintro ⟨c' | ⟨y, z⟩, b⟩ hn
        · obtain ⟨-, rfl⟩ := inl_mem_nearVisits.1 hn
          have h₂ : k₂ (.inl c') = true := decide_eq_true fun i _ h => hvc (by
            fin_cases i <;> simp [f] at h
            exact h.symm)
          simp [k₁, k₃, q, h₂]
        · obtain ⟨hsub, hv'⟩ := (inr_mem_nearVisits hL).1 hn
          have h₀ : y.1 ≠ c ∨ z.1 ≠ c := by
            have h₀ : (D.visitOfSlot (if b = o then y else z)).1 ≠ c := hv' ▸ hvc
            split_ifs at h₀
            exacts [.inl h₀, .inr h₀]
          have h₂ : k₂ (.inr (y, z)) = true := decide_eq_true fun i _ h => by
            have := hfc i y z h
            tauto
          have := hord hsub
          simp only [k₁, k₃, q, h₂, Sum.elim_inr]
          by_cases hy : y.1 = c
          · simp [hy, this.1 hy (h₀.resolve_left (not_not.2 hy))]
          · by_cases hz : z.1 = c
            · simp [hy, hz, this.2 hz hy]
            · simp [hy, hz]
  have hne : ∀ a, e₃ a ≠ .inl c := fun a h => by
    have h' := (List.mem_filter.1 (List.mem_filter.1 (hK₃.mem (a, true))).1).2
    rw [Prod.map_apply, h, hkc] at h'
    exact Bool.false_ne_true h'
  refine h₁.trans _ K₁ _ (h₂.trans _ K₂ _ (h₃.trans _ K₃ _ (.rel _ _ (.inl
    (IsOfWord.isIso (hr ▸ hK₃.map (f := r) (s' := twistSign D o) ?_ ?_) hH)))))
  · intro a a' h
    simp only [r, comp_apply] at h
    split_ifs at h with ha ha' ha'
    · exact hK₃.injective (ha.trans ha'.symm)
    · exact absurd h.symm (hne a')
    · exact absurd h (hne a)
    · exact hK₃.injective h
  · intro a
    simp only [r]
    split_ifs with ha
    · rw [ha, hsf, crossedSign_lastCrossing, ← ho₃, ← ho₄, ← hp]
      rfl
    · rfl

end RefinedNotions.HalfTwist
