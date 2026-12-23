/-
A half twist is pulled off an edge.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype.HalfTwist

/-!
# Pulling a half twist off an edge

A line that cuts an edge of a knot diagram twice in a row can be pulled off this edge, also when the
strands through the line get a half twist beside it.

## Main results

* `RefinedNotions.HalfTwist.isVirtuallyEquivalent_cap`
-/

open Canon Function RefinedNotions.PassMove

namespace RefinedNotions.HalfTwist

section Rows

theorem filter_map_keep {α β : Type*} {l : List α} {f : α → β} {p : β → Bool}
    (h : ∀ a ∈ l, p (f a) = true) : (l.map f).filter p = l.map f :=
  List.filter_eq_self.2 fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    exact h a ha

theorem filter_map_drop {α β : Type*} {l : List α} {f : α → β} {p : β → Bool}
    (h : ∀ a ∈ l, p (f a) = false) : (l.map f).filter p = [] :=
  List.filter_eq_nil_iff.2 fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    simp [h a ha]

variable {κ σ : Type*} [DecidableEq σ] {o : Bool} {P M Q : List σ} {z : σ}

/-- A strand meets neighbours of the row that come before it one after the other. -/
theorem infix_twistVisits_of_mem_right (h : (P ++ (M ++ Q)).Nodup) (hz : z ∈ Q) :
    M.map (fun m => (.inr (m, z), !o)) <:+: twistVisits (κ := κ) o (P ++ (M ++ Q)) z := by
  obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hz
  have e : P ++ (M ++ (Q₁ ++ z :: Q₂)) = (P ++ (M ++ Q₁)) ++ z :: Q₂ := by simp
  rw [e] at h ⊢
  rw [twistVisits_append fun h' => (List.nodup_append.1 h).2.2 z h' z (by simp) rfl,
    List.map_append, List.map_append]
  exact ((List.prefix_append _ _).isInfix.trans (List.suffix_append _ _).isInfix).trans
    (List.prefix_append _ _).isInfix

/-- A strand meets neighbours of the row that come after it one after the other. -/
theorem infix_twistVisits_of_mem_left (h : (P ++ (M ++ Q)).Nodup) (hz : z ∈ P) :
    M.map (fun m => (.inr (z, m), o)) <:+: twistVisits (κ := κ) o (P ++ (M ++ Q)) z := by
  obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hz
  have e : P₁ ++ z :: P₂ ++ (M ++ Q) = P₁ ++ z :: (P₂ ++ (M ++ Q)) := by simp
  rw [e] at h ⊢
  rw [twistVisits_append fun h' => (List.nodup_append.1 h).2.2 z h' z (by simp) rfl,
    List.map_append, List.map_append]
  exact ((List.prefix_append _ _).isInfix.trans (List.suffix_append _ _).isInfix).trans
    (List.suffix_append _ _).isInfix

end Rows

variable {D : LinkDiagram} {o : Bool} {w : List (Fin D.numCrossings × Bool)}
  {d : Fin D.numCrossings} {S : Finset (Fin D.numCrossings)}
  {L : List (Fin D.numCrossings × Fin 4)}

/-- A twisted word read from another place. -/
theorem isRotated_twistedWord {w' : List (Fin D.numCrossings × Bool)} (h : w ~r w') :
    twistedWord D o w d S L ~r twistedWord D o w' d S L := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, twistedWord, twistedWord, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop (n % w.length) w, List.flatMap_append]
  exact List.isRotated_append

variable {A B : List (Fin D.numCrossings × Fin 4)} {G H : GaussDiagram}
  {e : Fin G.numArrows → Name D} {e' : Fin H.numArrows → Name D}

/-- **A half twist is pulled off an edge that two neighbouring strands of the row share.** -/
theorem isVirtuallyEquivalent_cap (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {x : Fin D.numCrossings × Fin 4} (hL : (A ++ x :: D.edge x :: B).Nodup)
    (hG : IsOfWord G (twistedWord D o w d S (A ++ x :: D.edge x :: B)) (twistSign D o) e)
    (hH : IsOfWord H (twistedWord D o w d S (A ++ B)) (twistSign D o) e') :
    G.IsVirtuallyEquivalent H := by
  obtain ⟨w', hr, hE⟩ := exists_infix_edge (o := o) (d := d) (S := S)
    (L := A ++ x :: D.edge x :: B) hw x
  replace hG := hG.of_isRotated (isRotated_twistedWord hr)
  replace hH := hH.of_isRotated (isRotated_twistedWord hr)
  have hmem : ∀ v, v ∈ w' := fun v => hr.mem_iff.1 ((hw.mem_iff v).2 ⟨v.1, rfl⟩)
  have hxy : D.isOutgoing (D.edge x) = !D.isOutgoing x := D.isOutgoing_edge x
  generalize D.edge x = y at *
  set l := twistedWord D o w' d S (A ++ x :: y :: B) with hl
  have hn := hL
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hn
  obtain ⟨hA, ⟨⟨nxy, hxB⟩, hyB, hB⟩, hAL⟩ := hn
  have hxA : x ∉ A := fun h => (hAL x h).1 rfl
  have hyA : y ∉ A ++ [x] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun h => (hAL y h).2.1 rfl, Ne.symm nxy⟩
  have hx : twistVisits o (A ++ x :: y :: B) x =
      A.map (fun a => ((.inr (a, x), !o) : Name D × Bool)) ++
        (.inr (x, y), o) :: B.map fun b => (.inr (x, b), o) := twistVisits_append hxA
  have hy : twistVisits o (A ++ x :: y :: B) y =
      A.map (fun a => ((.inr (a, y), !o) : Name D × Bool)) ++
        (.inr (x, y), !o) :: B.map fun b => (.inr (y, b), o) := by
    have := twistVisits_append (κ := Fin D.numCrossings) (o := o) (B := B) hyA
    simpa using this
  rw [hx, hy] at hE
  have hA' : ∀ a ∈ A, a ≠ x ∧ a ≠ y ∧ a ∉ B := fun a ha =>
    ⟨(hAL a ha).1, (hAL a ha).2.1, fun h => (hAL a ha).2.2 a h rfl⟩
  have hB' : ∀ b ∈ B, b ≠ x ∧ b ≠ y := fun b hb =>
    ⟨fun h => hxB (h ▸ hb), fun h => hyB (h ▸ hb)⟩
  have hs : ∀ z, (twistSign D o (.inr (x, z)) ≠ twistSign D o (.inr (y, z))) ∧
      twistSign D o (.inr (z, x)) ≠ twistSign D o (.inr (z, y)) := fun z => by
    simp only [twistSign, Sum.elim_inr, hxy]
    cases D.isOutgoing x <;> cases D.isOutgoing z <;> cases o <;> decide
  -- the strands after the edge are pulled away
  let k₁ : Name D → Bool := Sum.elim (fun _ => true) fun p =>
    !((decide (p.1 = x) || decide (p.1 = y)) && decide (p.2 ∈ B))
  obtain ⟨K₁, e₁, hK₁⟩ := hG.exists_filter k₁
  have h₁ : G.IsVirtuallyEquivalent K₁ := by
    refine hG.isVirtuallyEquivalent_of_strip (ys := B) (u := fun b => .inr (x, b))
      (u' := fun b => .inr (y, b)) (r := D.isOutgoing) (t := o) (p := D.isOutgoing x) hK₁
      (fun v _ => ?_) hB (fun a b h => by simpa using h) (fun a b h => by simpa using h)
      (fun a b h => by simp [nxy] at h) (fun b hb => ?_) ?_ fun b _ => (hs b).1
    · obtain ⟨c | ⟨u, v⟩, b⟩ := v
      · simp [k₁]
      · simp only [k₁, Sum.elim_inr, Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨fun h => ⟨v, h.2, h.1.imp (⟨·, rfl⟩) (⟨·, rfl⟩)⟩, by
          rintro ⟨_, hv, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
          exacts [⟨.inl h, hv⟩, ⟨.inr h, hv⟩]⟩
    · refine .trans (along_infix ?_) (infix_twistVisits hmem b)
      exact infix_twistVisits_of_mem_right (P := A) (M := [x, y]) hL hb
    · refine .trans (along_infix ⟨A.map (fun a => (.inr (a, x), !o)) ++ [(.inr (x, y), o)],
        (.inr (x, y), !o) :: (A.map fun a => (.inr (a, y), !o)).reverse, ?_⟩) hE
      simp
  -- the kink is pulled straight
  have hE₁ := hE.filter fun v => k₁ v.1
  have hkx : k₁ (.inr (x, y)) = true := by simp [k₁, hyB]
  have hkA : ∀ z, z = x ∨ z = y → (A.map fun a => ((.inr (a, z), !o) : Name D × Bool)).filter
      (fun v => k₁ v.1) = A.map fun a => (.inr (a, z), !o) := fun z _ =>
    filter_map_keep fun a ha => by simp [k₁, hA' a ha]
  have hkB : ∀ z, z = x ∨ z = y → (B.map fun b => ((.inr (z, b), o) : Name D × Bool)).filter
      (fun v => k₁ v.1) = [] := fun z hz => filter_map_drop fun b hb => by
    obtain rfl | rfl := hz <;> simp [k₁, hb]
  rw [filter_along, List.filter_append, List.filter_append, List.filter_reverse, List.filter_append,
    List.filter_cons_of_pos (by exact hkx), List.filter_cons_of_pos (by exact hkx),
    hkA x (.inl rfl), hkA y (.inr rfl), hkB x (.inl rfl), hkB y (.inr rfl)] at hE₁
  obtain ⟨K₂, e₂, hK₂⟩ := hK₁.exists_filter fun n => n ≠ .inr (x, y)
  have h₂ : K₁.IsVirtuallyEquivalent K₂ := by
    have hb : ∃ b, [(.inr (x, y), b), (.inr (x, y), !b)] <:+: l.filter fun v => k₁ v.1 := by
      cases h : D.isOutgoing x <;> rw [h] at hE₁
      · exact ⟨!o, .trans ⟨A.map fun a => (.inr (a, y), !o),
          (A.map fun a => (.inr (a, x), !o)).reverse, by simp [along]⟩ hE₁⟩
      · exact ⟨o, .trans ⟨A.map fun a => (.inr (a, x), !o),
          (A.map fun a => (.inr (a, y), !o)).reverse, by simp [along]⟩ hE₁⟩
    obtain ⟨b, hb⟩ := hb
    exact .rel _ _ (.inr (.inl (hK₁.isFirstMove (i := .inr (x, y)) (b := b) (e' := e₂)
      (p := fun n => n ≠ .inr (x, y)) hK₂ (by simp) (hb.subset (by simp))
      (formPerm_eq_of_infix hK₁.nodup hb))))
  -- the strands before the edge are pulled away
  refine h₁.trans _ K₁ _ (h₂.trans _ K₂ _ ?_)
  have hE₂ := hE₁.filter fun v => decide (v.1 ≠ (.inr (x, y) : Name D))
  have hkA₂ : ∀ z, (A.map fun a => ((.inr (a, z), !o) : Name D × Bool)).filter
      (fun v => decide (v.1 ≠ (.inr (x, y) : Name D))) = A.map fun a => (.inr (a, z), !o) :=
    fun z => filter_map_keep fun a ha => by simp [hA' a ha]
  rw [filter_along, List.filter_append, List.filter_append, List.filter_reverse, List.filter_append,
    List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp), hkA₂, hkA₂] at hE₂
  let p : Fin D.numCrossings × Fin 4 → Bool := fun z => decide (z ≠ x) && decide (z ≠ y)
  let q : Name D → Bool := Sum.elim (fun _ => true) fun n => p n.1 && p n.2
  refine hK₂.isVirtuallyEquivalent_of_strip (ys := A) (u := fun a => .inr (a, x))
    (u' := fun a => .inr (a, y)) (r := D.isOutgoing) (t := !o) (p := D.isOutgoing x) (k := q)
    (e' := e') ?_
    (fun v hv => ?_) hA (fun a b h => by simpa using h) (fun a b h => by simpa using h)
    (fun a b h => by simp [nxy] at h) (fun a ha => ?_) (by simpa using hE₂) fun a _ => (hs a).2
  · have hp : (A ++ x :: y :: B).filter p = A ++ B := by
      rw [List.filter_append, List.filter_cons_of_neg (by simp [p]),
        List.filter_cons_of_neg (by simp [p]), List.filter_eq_self.2 fun a ha => by
          simp [p, hA' a ha], List.filter_eq_self.2 fun b hb => by simp [p, hB' b hb]]
    rw [List.filter_filter, List.filter_filter, List.filter_congr (q := fun v => q v.1), hl,
      filter_twistedWord hL p (fun _ => rfl) fun _ _ => rfl, hp]
    · exact hH
    · rintro ⟨c | ⟨u, v⟩, b⟩ -
      · simp [q, k₁]
      · rw [Bool.and_assoc, Bool.and_eq_left_iff_imp]
        simp only [q, p, k₁, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => ⟨by simp [h.1.1], by simp [h.1]⟩
  · obtain ⟨hv, h₀⟩ := List.mem_filter.1 hv
    obtain ⟨hv, h₁⟩ := List.mem_filter.1 hv
    rcases (mem_twistedWord_iff hmem hL).1 hv with ⟨c, -, hc⟩ | ⟨u, u', hu, hc⟩
    · simp [hc, q]
    · rw [hc] at h₀ h₁
      simp only [ne_eq, decide_eq_true_eq, Sum.inr.injEq, Prod.mk.injEq, not_and] at h₀
      simp only [k₁, Sum.elim_inr, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h₁
      rw [hc]
      simp only [q, p, Sum.elim_inr, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not,
        Sum.inr.injEq, Prod.mk.injEq]
      have hL' : ((A ++ [x]) ++ y :: B).Nodup := by simpa using hL
      rw [show A ++ x :: y :: B = (A ++ [x]) ++ y :: B by simp] at hu
      have hu' := hu
      rw [List.append_assoc, List.singleton_append] at hu'
      constructor
      · rintro ((rfl | rfl) | rfl | rfl)
        · rcases List.mem_cons.1 ((pair_sublist_iff hL).2.1 hu') with rfl | hv
          · exact absurd rfl (h₀ rfl)
          · simp [hv] at h₁
        · simp [(pair_sublist_iff hL').2.1 hu] at h₁
        · exact ⟨u, (pair_sublist_iff hL).1.1 hu', .inl ⟨rfl, rfl⟩⟩
        · rcases List.mem_append.1 ((pair_sublist_iff hL').1.1 hu) with hu | hu
          · exact ⟨u, hu, .inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl (h₀ (List.mem_singleton.1 hu))
      · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [.inr (.inl rfl), .inr (.inr rfl)]
  · have h : along (D.isOutgoing a) ([x, y].map fun z => (.inr (a, z), o)) <:+: l :=
      (along_infix (infix_twistVisits_of_mem_left (P := A) (M := [x, y]) hL ha)).trans
        (infix_twistVisits hmem a)
    have h := (h.filter fun v => k₁ v.1).filter fun v => decide (v.1 ≠ (.inr (x, y) : Name D))
    rw [filter_along, filter_along, filter_map_keep fun z hz => by simp [k₁, hA' a ha],
      filter_map_keep fun z hz => by simp [hA' a ha]] at h
    simpa using h

end RefinedNotions.HalfTwist
