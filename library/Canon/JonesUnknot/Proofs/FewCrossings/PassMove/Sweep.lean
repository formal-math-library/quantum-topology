import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.SweptStart
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Peeling

/-!
# Sweeping a run over a diagram

A run over some crossings of a knot diagram is taken off and laid over another row of edges, each
time next to a slot. Changes of the row are moves of Gauss diagrams, so they need no plane. The run
is pulled over a crossing when it passes round it over all four edges, and it is pulled off an edge
that it passes twice.

## Main results

* `RefinedNotions.PassMove.isVirtuallyEquivalent_born`: the run is pulled over a crossing.
* `RefinedNotions.PassMove.isVirtuallyEquivalent_cap`: the run is pulled off an edge.
* `RefinedNotions.PassMove.isVirtuallyEquivalent_first`,
  `RefinedNotions.PassMove.isVirtuallyEquivalent_last`: a kink at an end of the run is pulled straight.
-/

open Canon

namespace RefinedNotions.PassMove

/-- The last entry of a word is followed by the first. -/
theorem formPerm_concat {α : Type*} [DecidableEq α] (a b : α) (l : List α) :
    (a :: (l ++ [b])).formPerm b = a := by
  have h := List.formPerm_apply_getLast a (l ++ [b])
  rwa [List.getLast_cons (by simp), List.getLast_concat] at h

section Words

variable {ι : Type*} [DecidableEq ι] {G H : GaussDiagram} {l : List (ι × Bool)} {s : ι → Bool}
  {e : Fin G.numArrows → ι} {e' : Fin H.numArrows → ι}

/-- Two second moves, one after the other. -/
theorem IsOfWord.isVirtuallyEquivalent_of_bigons {x₀ x₁ x₂ x₃ : ι} {p : ι → Bool}
    (hG : IsOfWord G l s e) (hH : IsOfWord H (l.filter fun v => p v.1) s e')
    (hp : ∀ k, p k = false ↔ k ∈ [x₀, x₁, x₂, x₃]) (hs : s x₀ ≠ s x₂) (hs' : s x₁ ≠ s x₃)
    (hne : ∀ x ∈ [x₁, x₃], x ∉ [x₀, x₂])
    (h : ∀ b, [(x₀, b), (x₂, b)] <:+: l ∨ [(x₂, b), (x₀, b)] <:+: l)
    (h' : ∀ b, [(x₁, b), (x₃, b)] <:+: l ∨ [(x₃, b), (x₁, b)] <:+: l) :
    G.IsVirtuallyEquivalent H := by
  obtain ⟨K, e'', hK, -⟩ := exists_isOfWord (l := l.filter fun v => v.1 ∉ [x₀, x₂])
    (hG.nodup.filter _) (fun v hv => by
      obtain ⟨hv, hv'⟩ := List.mem_filter.1 hv
      exact List.mem_filter.2 ⟨(hG.mem_iff _).2 ((hG.mem_iff v).1 hv), hv'⟩) s
  have hf : ∀ {x y : ι} {b : Bool}, x ∈ [x₁, x₃] → y ∈ [x₁, x₃] → [(x, b), (y, b)] <:+: l →
      [(x, b), (y, b)] <:+: l.filter fun v => v.1 ∉ [x₀, x₂] := fun {x y b} hx hy h => by
    have h := h.filter fun v => v.1 ∉ [x₀, x₂]
    rwa [List.filter_cons_of_pos (by simpa using hne x hx),
      List.filter_cons_of_pos (by simpa using hne y hy), List.filter_nil] at h
  have hH' : IsOfWord H ((l.filter fun v => v.1 ∉ [x₀, x₂]).filter fun v => v.1 ∉ [x₁, x₃])
      s e' := by
    rw [List.filter_filter]
    convert hH using 3 with v
    rw [Bool.eq_iff_iff, ← Bool.not_eq_false (p v.1), hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil]
    tauto
  have h₁ := hG.isSecondMove (p := fun i => i ∉ [x₀, x₂]) hK
    (by simp [or_iff_not_imp_left]) hs h
  have h₂ := hK.isSecondMove (p := fun i => i ∉ [x₁, x₃]) hH' (by simp [or_iff_not_imp_left]) hs'
    fun b => (h' b).imp (hf (by simp) (by simp)) (hf (by simp) (by simp))
  exact .trans _ K _ (.rel _ _ (.inr (.inr (.inl h₁)))) (.rel _ _ (.inr (.inr (.inl h₂))))

/-- A strand that passes over the four edges at a crossing `c`, in their order round the crossing,
may be taken off. It meets the upper strand there at `tm` and `tm'`, the lower one at `tb` and
`tb'`. -/
theorem IsOfWord.isVirtuallyEquivalent_of_around {c tm tb tm' tb' : ι} {oT oM oB : Bool}
    {p : ι → Bool} (hG : IsOfWord G l s e) (hH : IsOfWord H (l.filter fun v => p v.1) s e')
    (hp : ∀ k, p k = false ↔ k ∈ [tb', tm, tb, tm'])
    (hn : [c, tm, tb, tm', tb'].Nodup)
    (hT : (if oT then [(tb', true), (tm, true), (tb, true), (tm', true)] else
      [(tm', true), (tb, true), (tm, true), (tb', true)]) <:+: l)
    (hM : (if oM then [(tm, false), (c, true), (tm', false)] else
      [(tm', false), (c, true), (tm, false)]) <:+: l)
    (hB : (if oB then [(tb, false), (c, false), (tb', false)] else
      [(tb', false), (c, false), (tb, false)]) <:+: l)
    (hm : s tm = !oM) (hm' : s tm' = oM) (hb : s tb = !oB) (hb' : s tb' = oB)
    (hs : oT = oM ↔ s tb = s c) : G.IsVirtuallyEquivalent H := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨n₀, n₁, n₂, n₃⟩, ⟨m₁, m₂, m₃⟩, ⟨k₂, k₃⟩, k⟩ := hn
  have hT' : (if oT then [(tm, true), (tb, true)] else [(tb, true), (tm, true)]) <:+: l := by
    refine .trans ?_ hT
    cases oT <;> exact ⟨[_], [_], rfl⟩
  have hM' : (if oM then [(tm, false), (c, true)] else [(c, true), (tm, false)]) <:+: l := by
    refine .trans ?_ hM
    cases oM
    · exact ⟨[_], [], rfl⟩
    · exact ⟨[], [_], rfl⟩
  have hB' : (if oB then [(tb, false), (c, false)] else [(c, false), (tb, false)]) <:+: l := by
    refine .trans ?_ hB
    cases oB
    · exact ⟨[_], [], rfl⟩
    · exact ⟨[], [_], rfl⟩
  obtain ⟨K, e'', hK, hKw⟩ := hG.exists_isThirdMove m₁ (Ne.symm n₁) (Ne.symm n₀) hT' hM' hB'
    (by rw [hm, hb]; cases oM <;> cases oB <;> decide) hs
  have hH' : IsOfWord H ((l.map (slide tm tb c)).filter fun v => p v.1) s e' := by
    rwa [filter_map_slide hG.nodup m₁ (Ne.symm n₁) (Ne.symm n₀) hT' hM' hB' ((hp _).2 (by simp))
      ((hp _).2 (by simp))]
  have hT'' := hT.map (slide tm tb c)
  have hM'' := hM.map (slide tm tb c)
  have hB'' := hB.map (slide tm tb c)
  have hval : [(tm, true), (tb, true), (tm', true), (tb', true), (c, true), (tm, false),
      (tb, false), (tm', false), (tb', false), (c, false)].map (slide tm tb c) =
      [(tb, true), (tm, true), (tm', true), (tb', true), (tm, false), (c, true), (c, false),
        (tm', false), (tb', false), (tb, false)] := by
    simp [slide, Equiv.swap_apply_def, n₀, n₁, m₁, Ne.symm n₀, Ne.symm n₁, Ne.symm n₂, Ne.symm n₃,
      Ne.symm m₁, Ne.symm m₂, Ne.symm m₃, Ne.symm k₂, Ne.symm k₃]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hval
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₀⟩ := hval
  refine .trans _ K _ (.rel _ _ (.inr (.inr (.inr hK)))) (hKw.isVirtuallyEquivalent_of_bigons
    hH' hp ?_ ?_ ?_ ?_ ?_)
  · rw [hb, hb']; simp
  · rw [hm, hm']; simp
  · simp [m₃, m₁, Ne.symm k₂, k]
  · rintro (_ | _)
    · cases oB
      · exact .inl (.trans ⟨[], [(c, false)], by simp [e₇, e₉, e₀]⟩ hB'')
      · exact .inr (.trans ⟨[(c, false)], [], by simp [e₇, e₉, e₀]⟩ hB'')
    · cases oT
      · exact .inr (.trans ⟨[(tm', true), (tm, true)], [], by simp [e₁, e₂, e₃, e₄]⟩ hT'')
      · exact .inl (.trans ⟨[], [(tm, true), (tm', true)], by simp [e₁, e₂, e₃, e₄]⟩ hT'')
  · rintro (_ | _)
    · cases oM
      · exact .inr (.trans ⟨[], [(c, true)], by simp [e₅, e₆, e₈]⟩ hM'')
      · exact .inl (.trans ⟨[(c, true)], [], by simp [e₅, e₆, e₈]⟩ hM'')
    · cases oT
      · exact .inr (.trans ⟨[], [(tb, true), (tb', true)], by simp [e₁, e₂, e₃, e₄]⟩ hT'')
      · exact .inl (.trans ⟨[(tb', true), (tb, true)], [], by simp [e₁, e₂, e₃, e₄]⟩ hT'')

end Words

variable {D : LinkDiagram} {run : List (Fin D.numCrossings)}
  {rest : List (Fin D.numCrossings × Bool)} {A B : List (Fin D.numCrossings × Fin 4)}
  {G H : GaussDiagram} {e : Fin G.numArrows → _} {e' : Fin H.numArrows → _}

/-- The visits at a crossing of the old diagram, when the run is moved. -/
def visitsNear (D : LinkDiagram) (run : List (Fin D.numCrossings))
    (X : List (Fin D.numCrossings × Fin 4)) (v : Fin D.numCrossings × Bool) :
    List ((Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool) :=
  lowerVisit D X (v.1, D.inSlot v.1 v.2) ++ (if v.1 ∈ run then [] else [(.inl v.1, v.2)]) ++
    lowerVisit D X (v.1, D.outSlot v.1 v.2)

/-- Visits that are together in the old diagram give visits that are together in the new one. -/
theorem infix_sweptWord (X : List (Fin D.numCrossings × Fin 4))
    {l : List (Fin D.numCrossings × Bool)} (hl : l <:+: rest) :
    l.flatMap (visitsNear D run X) <:+: sweptWord D run rest X := by
  obtain ⟨p, q, rfl⟩ := hl
  refine .trans ⟨p.flatMap (visitsNear D run X), q.flatMap (visitsNear D run X), ?_⟩
    (List.suffix_append _ _).isInfix
  rw [← List.flatMap_append, ← List.flatMap_append]
  rfl

/-- The word of a shorter row of edges is got by dropping crossings of the moved run. -/
theorem exists_filter_sweptWord {Y : List (Fin D.numCrossings × Fin 4)}
    (hX : (A ++ (Y ++ B)).Nodup) :
    ∃ p : Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4 → Bool,
      (∀ i, p i = false ↔ i ∈ Y.map .inr) ∧
      (sweptWord D run rest (A ++ (Y ++ B))).filter (fun v => p v.1) =
        sweptWord D run rest (A ++ B) := by
  obtain ⟨-, h₂, h₃⟩ := List.nodup_append.1 hX
  obtain ⟨-, -, h₄⟩ := List.nodup_append.1 h₂
  have hf : (A ++ (Y ++ B)).filter (· ∉ Y) = A ++ B := by
    rw [List.filter_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
      List.filter_eq_self.2, List.nil_append]
    · exact fun x hx => decide_eq_true fun hy => h₄ x hy x hx rfl
    · simp
    · exact fun x hx => decide_eq_true fun hy => h₃ x hx x (List.mem_append_left _ hy) rfl
  refine ⟨Sum.elim (fun _ => true) (· ∉ Y), ?_, ?_⟩
  · rintro (c | x) <;> simp
  have h : ∀ x, (lowerVisit D (A ++ (Y ++ B)) x).filter
      (fun v => Sum.elim (fun _ => true) (· ∉ Y) v.1) = lowerVisit D (A ++ B) x := fun x => by
    rw [← hf]
    by_cases hx : x ∈ A ++ (Y ++ B) <;> by_cases hy : x ∈ Y <;>
      simp only [lowerVisit, hx, hy, List.mem_filter] <;> simp [hy]
  rw [sweptWord, sweptWord, List.filter_append, List.filter_map, List.filter_flatMap]
  congr 1
  · rw [← hf]
    rfl
  · congr 1
    funext v
    rw [List.filter_append, List.filter_append, h, h]
    congr 2
    split_ifs <;> simp

/-- The visit after the end of an outgoing edge. -/
theorem next_visitOfSlot {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) :
    D.gaussDiagram.next (D.visitOfSlot x) = D.visitOfSlot (D.edge x) := by
  conv_rhs => rw [← D.outSlot_visitOfSlot hx]
  rfl

/-- The word of a run goes on as the diagram does. -/
theorem IsRun.formPerm_eq (h : IsRun D run rest) {v w : Fin D.numCrossings × Bool}
    (hvw : D.gaussDiagram.next v = w) : (run.map (·, true) ++ rest).formPerm v = w :=
  (congrArg (fun σ : Equiv.Perm (Fin D.numCrossings × Bool) => σ v) h.next_eq).symm.trans hvw

/-- The visit before the run is the last of the rest. -/
theorem IsRun.exists_concat (h : IsRun D run rest) {v : Fin D.numCrossings × Bool} (hv : v ∈ rest)
    {c : Fin D.numCrossings} (hc : run.head? = some c) (hvc : D.gaussDiagram.next v = (c, true)) :
    ∃ p, rest = p ++ [v] := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hv
  rcases q with _ | ⟨w, q⟩
  · exact ⟨p, rfl⟩
  have hw : [v, w] <:+: run.map (·, true) ++ (p ++ v :: w :: q) :=
    ⟨run.map (·, true) ++ p, q, by simp⟩
  have hcw : w = (c, true) := (formPerm_eq_of_infix h.nodup hw).symm.trans (h.formPerm_eq hvc)
  exact (List.disjoint_of_nodup_append h.nodup (a := w)
    (hcw ▸ List.mem_map.2 ⟨c, List.mem_of_mem_head? hc, rfl⟩) (by simp)).elim

/-- The visit after the run is the first of the rest. -/
theorem IsRun.exists_cons (h : IsRun D run rest) (hr : rest ≠ []) {v : Fin D.numCrossings × Bool}
    {c : Fin D.numCrossings} (hc : run.getLast? = some c)
    (hvc : D.gaussDiagram.next (c, true) = v) : ∃ p, rest = v :: p := by
  obtain ⟨w, q, rfl⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 hc
  have hw : [(c, true), w] <:+: run.map (·, true) ++ w :: q :=
    ⟨r.map (·, true), q, by simp [hr]⟩
  exact ⟨q, congrArg (· :: q)
    ((formPerm_eq_of_infix h.nodup hw).symm.trans (h.formPerm_eq hvc))⟩

/-- Visits outside the run that follow one another are neighbours in the rest. -/
theorem IsRun.infix_rest (h : IsRun D run rest) {v w : Fin D.numCrossings × Bool} (hv : v ∈ rest)
    (hw : w ∈ rest) (hvw : D.gaussDiagram.next v = w) : [v, w] <:+: rest := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hv
  rcases q with _ | ⟨w', q⟩
  · obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
    have hc : w = (c, true) := (h.formPerm_eq hvw).symm.trans (by
      rw [← List.append_assoc]
      exact formPerm_concat _ _ _)
    exact (List.disjoint_of_nodup_append h.nodup (a := w) (by simp [hc]) hw).elim
  · have hw' : [v, w'] <:+: run.map (·, true) ++ (p ++ v :: w' :: q) :=
      ⟨run.map (·, true) ++ p, q, by simp⟩
    obtain rfl := (formPerm_eq_of_infix h.nodup hw').symm.trans (h.formPerm_eq hvw)
    exact ⟨p, q, by simp⟩

/-- A moved run that passes round a crossing, over its four edges, may be pulled over it. -/
theorem isVirtuallyEquivalent_born (h : IsRun D run rest) {c : Fin D.numCrossings} (k : Fin 4)
    (hc : c ∉ run) (hG : IsOfWord G (sweptWord D run rest (A ++ B)) (sweptSign D) e)
    (hH : IsOfWord H (sweptWord D run rest (A ++ (D.clockwiseSlots c k ++ B))) (sweptSign D) e') :
    G.IsVirtuallyEquivalent H := by
  have hX : (A ++ (D.clockwiseSlots c k ++ B)).Nodup :=
    (List.Nodup.of_append_left hH.nodup).of_map _
  have hmem : ∀ s, (c, s) ∈ D.clockwiseSlots c k := fun s => by
    have h4 : ∀ k s : Fin 4, s = k ∨ s = k + 3 ∨ s = k + 2 ∨ s = k + 1 := by decide
    simpa [UnorientedDiagram.clockwiseSlots] using h4 k s
  have hinf : ∀ b, [(Sum.inr (c, D.inSlot c b), false), (.inl c, b),
      (.inr (c, D.outSlot c b), false)] <:+:
        sweptWord D run rest (A ++ (D.clockwiseSlots c k ++ B)) := fun b => by
    have hb : (c, b) ∈ rest := (List.mem_append.1 (h.mem (c, b))).resolve_left (by simp [hc])
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hb
    simpa [visitsNear, lowerVisit, hmem, hc] using infix_sweptWord (run := run)
      (A ++ (D.clockwiseSlots c k ++ B)) (l := [(c, b)]) ⟨p, q, by simp [hpq]⟩
  have htop : (D.clockwiseSlots c k).map (fun x => (Sum.inr x, true)) <:+:
      sweptWord D run rest (A ++ (D.clockwiseSlots c k ++ B)) :=
    ⟨A.map fun x => (Sum.inr x, true), _, by simp [sweptWord]; rfl⟩
  obtain ⟨p, hp, hf⟩ := exists_filter_sweptWord (run := run) (rest := rest) hX
  have key : ∀ (u w : Fin 4) (oT : Bool), (u = 1 ∨ u = 3) → (w = 0 ∨ w = 2) →
      D.clockwiseSlots c k = (if oT then [(c, w + 2), (c, u), (c, w), (c, u + 2)] else
        [(c, u + 2), (c, w), (c, u), (c, w + 2)]) →
      (oT = (D.inSlot c true == u) ↔ D.isOutgoing (c, w) = D.isPositive c) →
      H.IsVirtuallyEquivalent G := by
    intro u w oT hu hw hcw ho
    refine hH.isVirtuallyEquivalent_of_around (c := .inl c) (tm := .inr (c, u)) (tb := .inr (c, w))
      (tm' := .inr (c, u + 2)) (tb' := .inr (c, w + 2)) (oT := oT) (oM := D.inSlot c true == u)
      (oB := D.inSlot c false == w) (hf ▸ hG) (fun i => (hp i).trans ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by exact ho)
    · cases oT <;> rw [hcw]
      · exact List.mem_reverse (as := [Sum.inr (c, w + 2), Sum.inr (c, u), Sum.inr (c, w),
          Sum.inr (c, u + 2)])
      · rfl
    · rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
    · convert htop using 1
      cases oT <;> simp [hcw]
    · convert hinf true using 1
      rcases hu with rfl | rfl <;> cases hP : D.isPositive c <;>
        simp [LinkDiagram.inSlot, LinkDiagram.outSlot, hP]
    · convert hinf false using 1
      rcases hw with rfl | rfl <;> simp [LinkDiagram.inSlot, LinkDiagram.outSlot]
    · rcases hu with rfl | rfl <;> cases hP : D.isPositive c <;>
        simp [LinkDiagram.inSlot, sweptSign, LinkDiagram.isOutgoing, hP]
    · rcases hu with rfl | rfl <;> cases hP : D.isPositive c <;>
        simp [LinkDiagram.inSlot, sweptSign, LinkDiagram.isOutgoing, hP]
    · rcases hw with rfl | rfl <;>
        simp [LinkDiagram.inSlot, sweptSign, LinkDiagram.isOutgoing]
    · rcases hw with rfl | rfl <;>
        simp [LinkDiagram.inSlot, sweptSign, LinkDiagram.isOutgoing]
  have hs : ∀ P : Bool, (true = ((if P then 3 else 1 : Fin 4) == 3) ↔ true = P) ∧
      (false = ((if P then 3 else 1 : Fin 4) == 3) ↔ false = P) ∧
      (true = ((if P then 3 else 1 : Fin 4) == 1) ↔ false = P) ∧
      (false = ((if P then 3 else 1 : Fin 4) == 1) ↔ true = P) := by decide
  refine .symm _ _ ?_
  fin_cases k
  · exact key 3 2 true (by simp) (by simp) rfl (hs _).1
  · exact key 3 0 false (by simp) (by simp) rfl (hs _).2.1
  · exact key 1 0 true (by simp) (by simp) rfl (hs _).2.2.1
  · exact key 1 2 false (by simp) (by simp) rfl (hs _).2.2.2

/-- A moved run that passes a slot by which a strand leaves is the last that this strand meets near
the crossing. -/
theorem exists_visitsNear_concat {X : List (Fin D.numCrossings × Fin 4)}
    {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) (hX : x ∈ X) :
    ∃ p, visitsNear D run X (D.visitOfSlot x) = p ++ [(.inr x, false)] :=
  ⟨_, by rw [visitsNear, D.outSlot_visitOfSlot hx, lowerVisit, lowerVisit, if_pos hX]⟩

/-- A moved run that passes a slot by which a strand enters is the first that this strand meets near
the crossing. -/
theorem exists_visitsNear_cons {X : List (Fin D.numCrossings × Fin 4)}
    {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = false) (hX : x ∈ X) :
    ∃ p, visitsNear D run X (D.visitOfSlot x) = (.inr x, false) :: p :=
  ⟨_, by
    rw [visitsNear, D.inSlot_visitOfSlot hx, lowerVisit, if_pos hX, List.append_assoc]
    rfl⟩

/-- The two visits under a moved run that passes near both ends of an edge follow one another. -/
theorem IsRun.infix_edge (h : IsRun D run rest) {X : List (Fin D.numCrossings × Fin 4)}
    {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) (hX : x ∈ X)
    (hX' : D.edge x ∈ X) (hr : D.visitOfSlot x ∈ rest) (hr' : D.visitOfSlot (D.edge x) ∈ rest) :
    [(Sum.inr x, false), (Sum.inr (D.edge x), false)] <:+: sweptWord D run rest X := by
  refine .trans ?_ (infix_sweptWord X (h.infix_rest hr hr' (next_visitOfSlot hx)))
  obtain ⟨p, hp⟩ := exists_visitsNear_concat (run := run) hx hX
  obtain ⟨q, hq⟩ := exists_visitsNear_cons (run := run) (x := D.edge x)
    (by rw [D.isOutgoing_edge, hx]; rfl) hX'
  exact ⟨p, q, by simp [hp, hq]⟩

/-- A moved run that passes over an edge and back is pulled away from it. -/
theorem isVirtuallyEquivalent_cap (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hr : D.visitOfSlot x ∈ rest) (hr' : D.visitOfSlot (D.edge x) ∈ rest)
    (hG : IsOfWord G (sweptWord D run rest (A ++ x :: D.edge x :: B)) (sweptSign D) e)
    (hH : IsOfWord H (sweptWord D run rest (A ++ B)) (sweptSign D) e') :
    G.IsVirtuallyEquivalent H := by
  obtain ⟨p, hp, hf⟩ := exists_filter_sweptWord (run := run) (rest := rest) (A := A) (B := B)
    (Y := [x, D.edge x]) ((List.Nodup.of_append_left hG.nodup).of_map _)
  refine .rel _ _ (.inr (.inr (.inl (hG.isSecondMove (i := .inr x) (j := .inr (D.edge x))
    (by exact hf ▸ hH) (by simpa using hp) ?_ ?_))))
  · simp [sweptSign, D.isOutgoing_edge]
  · rintro (_ | _)
    · cases ho : D.isOutgoing x
      · have h' := h.infix_edge (X := A ++ x :: D.edge x :: B) (x := D.edge x)
          (by rw [D.isOutgoing_edge, ho]; rfl) (by simp) (by simp [D.edge_edge]) hr'
          (by rwa [D.edge_edge])
        rw [D.edge_edge] at h'
        exact .inr h'
      · exact .inl (h.infix_edge ho (by simp) (by simp) hr hr')
    · exact .inl ⟨A.map fun x => (.inr x, true), _, by simp [sweptWord]; rfl⟩

/-- A kink of the moved run at its beginning is pulled straight. -/
theorem isVirtuallyEquivalent_first (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hr : D.visitOfSlot x ∈ rest) {c : Fin D.numCrossings} (hc : run.head? = some c)
    (hx : D.edge x = (c, D.inSlot c true))
    (hG : IsOfWord G (sweptWord D run rest (x :: B)) (sweptSign D) e)
    (hH : IsOfWord H (sweptWord D run rest B) (sweptSign D) e') :
    G.IsVirtuallyEquivalent H := by
  obtain ⟨p, hp, hf⟩ := exists_filter_sweptWord (run := run) (rest := rest) (A := []) (B := B)
    (Y := [x]) ((List.Nodup.of_append_left hG.nodup).of_map _)
  have ho : D.isOutgoing x = true := by
    have h := D.isOutgoing_edge x
    rw [hx, D.isOutgoing_inSlot] at h
    simpa using h.symm
  have hnext : D.gaussDiagram.next (D.visitOfSlot x) = (c, true) := by
    rw [next_visitOfSlot ho, hx, D.visitOfSlot_inSlot]
  obtain ⟨q, rfl⟩ := h.exists_concat hr hc hnext
  obtain ⟨r, hr'⟩ := exists_visitsNear_concat (run := run) (X := x :: B) ho (by simp)
  have hword : sweptWord D run (q ++ [D.visitOfSlot x]) (x :: B) = (.inr x, true) ::
      (B.map (fun x => (.inr x, true)) ++ (q.flatMap (visitsNear D run (x :: B)) ++
        (r ++ [(.inr x, false)]))) := by
    rw [← hr', ← List.flatMap_singleton (visitsNear D run (x :: B)), ← List.flatMap_append]
    rfl
  refine .rel _ _ (.inr (.inl (hG.isFirstMove (i := .inr x) (b := false)
    (by exact hf ▸ hH) (by simpa using hp) ?_ ?_)))
  · simp [hword]
  · rw [hword, ← List.append_assoc, ← List.append_assoc]
    exact formPerm_concat _ _ _

/-- A kink of the moved run at its end is pulled straight. -/
theorem isVirtuallyEquivalent_last (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hr : D.visitOfSlot x ∈ rest) {c : Fin D.numCrossings} (hc : run.getLast? = some c)
    (hx : D.edge x = (c, D.outSlot c true))
    (hG : IsOfWord G (sweptWord D run rest (A ++ [x])) (sweptSign D) e)
    (hH : IsOfWord H (sweptWord D run rest A) (sweptSign D) e') :
    G.IsVirtuallyEquivalent H := by
  obtain ⟨p, hp, hf⟩ := exists_filter_sweptWord (run := run) (rest := rest) (A := A) (B := [])
    (Y := [x]) ((List.Nodup.of_append_left hG.nodup).of_map _)
  have ho : D.isOutgoing x = false := by
    have h := D.isOutgoing_edge x
    rw [hx, D.isOutgoing_outSlot] at h
    simpa using h.symm
  have hnext := next_visitOfSlot (D.isOutgoing_outSlot c true)
  rw [D.visitOfSlot_outSlot, ← hx, D.edge_edge] at hnext
  obtain ⟨q, rfl⟩ := h.exists_cons (List.ne_nil_of_mem hr) hc hnext
  obtain ⟨r, hr'⟩ := exists_visitsNear_cons (run := run) (X := A ++ [x]) ho (by simp)
  have hinf : [(.inr x, true), (.inr x, false)] <:+:
      sweptWord D run (D.visitOfSlot x :: q) (A ++ [x]) := by
    refine ⟨A.map (fun x => (.inr x, true)), r ++ q.flatMap (visitsNear D run (A ++ [x])), ?_⟩
    change _ = (A ++ [x]).map _ ++ (D.visitOfSlot x :: q).flatMap (visitsNear D run (A ++ [x]))
    simp [hr']
  simp only [List.append_nil] at hf
  exact .rel _ _ (.inr (.inl (hG.isFirstMove (i := .inr x) (b := true) (hf ▸ hH)
    (by simpa using hp) (hinf.subset (by simp)) (formPerm_eq_of_infix hG.nodup hinf))))

end RefinedNotions.PassMove
