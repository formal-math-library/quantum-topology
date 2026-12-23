import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.GaussWord

/-!
# Gauss diagrams of the words of moved runs

Every cyclic word that visits each of its crossings twice, once on the upper and once on the lower
strand, is the word of a Gauss diagram. In particular this holds for the words of moved runs. The
run that stays beside its old place gives the diagram that one started with.

## Main results

* `RefinedNotions.PassMove.exists_isOfWord`: a word has a Gauss diagram.
* `RefinedNotions.PassMove.exists_isOfWord_swept`: the word of a moved run has one.
* `RefinedNotions.PassMove.isIso_start`: the diagram of a run that is not moved.
-/

open Canon Function

namespace RefinedNotions.PassMove

/-! ### Diagrams of words -/

/-- A Gauss diagram whose ends form one cyclic word has one circle. -/
theorem numCircles_eq_one {G : GaussDiagram} {l : List (Fin G.numArrows × Bool)} (hl : l.Nodup)
    (hall : ∀ v, v ∈ l) (hnext : G.next = l.formPerm)
    (he : G.numEmptyCircles = if G.numArrows = 0 then 1 else 0) : G.numCircles = 1 := by
  rw [GaussDiagram.numCircles_eq_card_quotient, he]
  split_ifs with h0
  · have : IsEmpty (Quotient G.circleSetoid) :=
      ⟨fun q => q.inductionOn fun v => absurd v.1.isLt (by omega)⟩
    rw [Nat.card_of_isEmpty]
  · rw [add_zero]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => ?_⟩,
      ⟨Quotient.mk _ (⟨0, Nat.pos_of_ne_zero h0⟩, true)⟩⟩
    refine Quotient.inductionOn₂ q q' fun v w => Quotient.sound (GaussDiagram.circleSetoid_iff.2 ?_)
    obtain ⟨k, -, hk⟩ := (hl.isCycleOn_formPerm.2 (hall v) (hall w)).exists_pow_eq'
    exact ⟨k, by rw [hnext, ← Equiv.Perm.coe_pow, hk]⟩

/-- **A word has a Gauss diagram.** -/
theorem exists_isOfWord {ι : Type*} [DecidableEq ι] {l : List (ι × Bool)} (hl : l.Nodup)
    (hf : ∀ v ∈ l, (v.1, !v.2) ∈ l) (s : ι → Bool) :
    ∃ (G : GaussDiagram) (e : Fin G.numArrows → ι),
      IsOfWord G l s e ∧ 2 * G.numArrows = l.length := by
  let A : Finset ι := (l.map Prod.fst).toFinset
  let e : Fin A.card → ι := fun a => A.equivFin.symm a
  have he : Injective e := Subtype.val_injective.comp A.equivFin.symm.injective
  have hmem : ∀ v, v ∈ l ↔ v.1 ∈ Set.range e := fun v => by
    have h1 : v.1 ∈ Set.range e ↔ v.1 ∈ A :=
      ⟨fun ⟨a, ha⟩ => ha ▸ (A.equivFin.symm a).2, fun h => ⟨A.equivFin ⟨_, h⟩, by simp [e]⟩⟩
    rw [h1, List.mem_toFinset, List.mem_map]
    refine ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, hw, hwv⟩ => ?_⟩
    rcases eq_or_ne w.2 v.2 with h | h
    · rwa [← Prod.ext hwv h]
    · rw [← show (w.1, !w.2) = v from Prod.ext hwv (Bool.not_eq.2 h)]
      exact hf w hw
  obtain ⟨m, hml⟩ : ∃ m : List (Fin A.card × Bool), m.map (Prod.map e id) = l := by
    have : l ∈ Set.range (List.map (Prod.map e (id : Bool → Bool))) := by
      rw [Set.range_list_map]
      intro v hv
      obtain ⟨a, ha⟩ := (hmem v).1 hv
      exact ⟨(a, v.2), Prod.ext ha rfl⟩
    exact this
  have hm : m.Nodup := .of_map _ (hml ▸ hl)
  have hall : ∀ v, v ∈ m := fun v => by
    have := (hmem (Prod.map e id v)).2 ⟨v.1, rfl⟩
    rwa [← hml, List.mem_map_of_injective (he.prodMap injective_id)] at this
  refine ⟨⟨A.card, if A.card = 0 then 1 else 0, m.formPerm, s ∘ e⟩, e,
    ⟨hl, he, hmem, fun _ => rfl, fun v => ?_, numCircles_eq_one hm hall rfl rfl⟩, ?_⟩
  · rw [← hml]
    exact (VolumeConjecture.Expansion.SignedWord.formPerm_map_apply hm (hml ▸ hl) (hall v)).symm
  · have := List.toFinset_card_of_nodup hm
    rw [show m.toFinset = Finset.univ from Finset.eq_univ_of_forall fun v =>
      List.mem_toFinset.2 (hall v), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at this
    rw [← hml, List.length_map, ← this, mul_comm]

/-! ### Words of moved runs -/

variable {D : LinkDiagram} {run : List (Fin D.numCrossings)}
  {rest : List (Fin D.numCrossings × Bool)} {X : List (Fin D.numCrossings × Fin 4)}

/-- The visit of the old diagram that a visit of the new word stands for, or next to which it lies
if it is one under the moved run. -/
def oldVisit (D : LinkDiagram) (w : (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool) :
    Fin D.numCrossings × Bool :=
  Sum.elim (fun c => (c, w.2)) D.visitOfSlot w.1

/-- What a visit of the old diagram becomes when the run is moved: itself, unless it lay under the
run, and the visits under the moved run beside it. -/
theorem mem_visits_iff {v : Fin D.numCrossings × Bool}
    {w : (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool} :
    w ∈ lowerVisit D X (v.1, D.inSlot v.1 v.2) ++ (if v.1 ∈ run then [] else [(.inl v.1, v.2)]) ++
      lowerVisit D X (v.1, D.outSlot v.1 v.2) ↔
    oldVisit D w = v ∧ ((∃ x ∈ X, w = (.inr x, false)) ∨ ∃ c ∉ run, w.1 = .inl c) := by
  have hlow : ∀ x, w ∈ lowerVisit D X x ↔ x ∈ X ∧ w = (.inr x, false) := fun x => by
    rw [lowerVisit]
    split_ifs with h <;> simp [h]
  rw [List.mem_append, List.mem_append, hlow, hlow]
  obtain ⟨c | x, b⟩ := w
  · have : ((.inl c, b) : (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool) ∈
        (if v.1 ∈ run then [] else [(.inl v.1, v.2)]) ↔ (c, b) = v ∧ c ∉ run := by
      split_ifs with h
      · simp only [List.not_mem_nil, false_iff, not_and, not_not]
        rintro rfl
        exact h
      · simp only [List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, h⟩
        · rintro ⟨rfl, -⟩
          exact ⟨rfl, rfl⟩
    simp [this, oldVisit]
  · have hmid : ((.inr x, b) : (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool) ∉
        (if v.1 ∈ run then [] else [(.inl v.1, v.2)]) := by split_ifs <;> simp
    have hslot : D.visitOfSlot x = v ↔
        x = (v.1, D.inSlot v.1 v.2) ∨ x = (v.1, D.outSlot v.1 v.2) := by
      refine ⟨fun h => ?_, ?_⟩
      · have := D.eq_slot_of_isOutgoing x
        rw [← h]
        split_ifs at this
        exacts [.inr this, .inl this]
      · rintro (rfl | rfl)
        exacts [D.visitOfSlot_inSlot _ _, D.visitOfSlot_outSlot _ _]
    simp only [hmid, or_false, Prod.mk.injEq, Sum.inr.injEq, oldVisit, Sum.elim_inr, hslot,
      reduceCtorEq, and_false, exists_false]
    constructor
    · rintro (⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩)
      exacts [⟨.inl rfl, _, hx, rfl, rfl⟩, ⟨.inr rfl, _, hx, rfl, rfl⟩]
    · rintro ⟨h | h, _, hx, rfl, rfl⟩
      exacts [.inl ⟨h ▸ hx, h, rfl⟩, .inr ⟨h ▸ hx, h, rfl⟩]

/-- The visits of a moved run. -/
theorem IsRun.mem_sweptWord_iff (h : IsRun D run rest) (hr : ∀ x ∈ X, D.visitOfSlot x ∈ rest)
    {w : (Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool} :
    w ∈ sweptWord D run rest X ↔ (∃ x ∈ X, w.1 = .inr x) ∨ ∃ c ∉ run, w.1 = .inl c := by
  rw [sweptWord, List.mem_append, List.mem_map, List.mem_flatMap]
  simp only [mem_visits_iff]
  obtain ⟨c | x, b⟩ := w
  · simp only [oldVisit, Sum.elim_inl, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
      exists_false, false_or, Sum.inl.injEq, exists_eq_right']
    refine ⟨fun ⟨_, _, _, h⟩ => h, fun hc => ⟨_, ?_, rfl, hc⟩⟩
    refine (List.mem_append.1 (h.mem (c, b))).resolve_left fun hm => hc ?_
    obtain ⟨c', hc', he⟩ := List.mem_map.1 hm
    cases he
    exact hc'
  · cases b
    · simp only [oldVisit, Sum.elim_inr, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
        exists_false, or_false, false_or, and_true, exists_eq_right']
      exact ⟨fun ⟨_, _, _, hx⟩ => hx, fun hx => ⟨_, hr x hx, rfl, hx⟩⟩
    · simp [oldVisit]

/-- No visit occurs twice in the word of a moved run. -/
theorem nodup_sweptWord (hrest : rest.Nodup) (hX : X.Nodup) : (sweptWord D run rest X).Nodup := by
  refine List.Nodup.append (hX.map fun x y h => by simpa using h) ?_ fun w hw hw' => ?_
  · refine List.nodup_flatMap.2 ⟨fun v _ => ?_, hrest.imp fun {v v'} hv w hw hw' => hv ?_⟩
    · have hne : D.inSlot v.1 v.2 ≠ D.outSlot v.1 v.2 := by
        rw [LinkDiagram.inSlot, LinkDiagram.outSlot]
        split_ifs <;> decide
      rw [lowerVisit, lowerVisit]
      split_ifs <;> simp [hne]
    · exact (mem_visits_iff.1 hw).1.symm.trans (mem_visits_iff.1 hw').1
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hw'
    simpa using (mem_visits_iff.1 hv).2

/-- **The word of a moved run has a Gauss diagram**, with one crossing for every slot that the run
passes and for every crossing that it did not pass before. -/
theorem exists_isOfWord_swept (h : IsRun D run rest) (hX : X.Nodup)
    (hr : ∀ x ∈ X, D.visitOfSlot x ∈ rest) :
    ∃ (G : GaussDiagram) (e : _), IsOfWord G (sweptWord D run rest X) (sweptSign D) e ∧
      G.numArrows + run.length = D.numCrossings + X.length := by
  obtain ⟨G, e, hG, -⟩ := exists_isOfWord (nodup_sweptWord (run := run) h.nodup.of_append_right hX)
    (fun w hw => by rwa [h.mem_sweptWord_iff hr] at hw ⊢) (sweptSign D)
  refine ⟨G, e, hG, ?_⟩
  have hrun : run.Nodup := .of_map _ h.nodup.of_append_left
  have himage : Finset.univ.image e = (Finset.univ \ run.toFinset).disjSum X.toFinset := by
    ext n
    have := (hG.mem_iff (n, true)).symm.trans (h.mem_sweptWord_iff hr)
    simp only [Set.mem_range] at this
    simp only [Finset.mem_image, Finset.mem_univ, true_and, this, Finset.mem_disjSum,
      Finset.mem_sdiff, List.mem_toFinset]
    rw [or_comm]
    simp only [eq_comm]
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ hG.injective, Finset.card_univ, Fintype.card_fin,
    Finset.card_disjSum, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, List.toFinset_card_of_nodup hrun, List.toFinset_card_of_nodup hX] at hcard
  have : run.length ≤ D.numCrossings := by
    simpa [List.toFinset_card_of_nodup hrun] using Finset.card_le_univ run.toFinset
  omega

/-- **A run that is laid beside its old place** gives back the diagram. -/
theorem isIso_start (h : IsRun D run rest) {G : GaussDiagram} {e : Fin G.numArrows → _}
    (hG : IsOfWord G (sweptWord D run rest (run.map fun c => (c, D.inSlot c true + 3)))
      (sweptSign D) e) : D.gaussDiagram.IsIso G := by
  let f : Fin D.numCrossings → Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4 := fun c =>
    if c ∈ run then .inr (c, D.inSlot c true + 3) else .inl c
  have hf : Injective f := fun c d hcd => by
    simp only [f] at hcd
    split_ifs at hcd <;> simp_all
  have h₀ : IsOfWord D.gaussDiagram (run.map (·, true) ++ rest) D.isPositive id :=
    ⟨h.nodup, injective_id, fun v => ⟨fun _ => ⟨v.1, rfl⟩, fun _ => h.mem v⟩, fun _ => rfl,
      fun v => congrArg (· v) h.next_eq, h.numCircles_eq⟩
  have hs : ∀ c, sweptSign D (f c) = D.isPositive c := fun c => by
    simp only [f]
    split_ifs
    · cases hc : D.isPositive c <;> simp [sweptSign, LinkDiagram.isOutgoing, LinkDiagram.inSlot, hc]
    · rfl
  have hword : (run.map (·, true) ++ rest).map (Prod.map f id) =
      sweptWord D run rest (run.map fun c => (c, D.inSlot c true + 3)) := by
    rw [List.map_append, sweptWord, List.map_map, List.map_map, List.map_eq_flatMap (l := rest)]
    refine congrArg₂ _ (List.map_congr_left fun c hc => ?_) (List.flatMap_congr fun v hv => ?_)
    · simp [f, hc]
    · have hX : ∀ k, (v.1, k) ∈ run.map (fun c => (c, D.inSlot c true + 3)) ↔
          v.1 ∈ run ∧ k = D.inSlot v.1 true + 3 := fun k => by
        simp only [List.mem_map, Prod.mk.injEq]
        exact ⟨fun ⟨c, hc, hcv, hk⟩ => hcv ▸ ⟨hc, hk.symm⟩, fun ⟨hv, hk⟩ => ⟨_, hv, rfl, hk.symm⟩⟩
      obtain ⟨c, b⟩ := v
      simp only [lowerVisit, hX, f, Prod.map, id]
      by_cases hc : c ∈ run
      · have hb : b = false := by
          by_contra hb
          rw [Bool.not_eq_false] at hb
          subst hb
          exact List.disjoint_of_nodup_append h.nodup (List.mem_map_of_mem hc) hv
        subst hb
        cases hp : D.isPositive c <;> simp [hc, hp, LinkDiagram.inSlot, LinkDiagram.outSlot]
      · simp [hc]
  exact (h₀.map (f := f) (s' := sweptSign D) hf hs).isIso (hword ▸ hG)

end RefinedNotions.PassMove
