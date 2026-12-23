/-
Three surfaces in one list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.TripleList

/-!
# Three composable surfaces as a well formed list

The first two surfaces with their open boundaries joined, beside the third, form a list whose open
boundaries can be joined again; up to the names of the boundaries this is the list of all three.
So that list is well formed, and each closed boundary between two of the surfaces is one of its
circles, the marked slot on the later surface and the annulus on the earlier one.

* `ChainFactorization.CellList.isWellFormed_tripleList`: the list is well formed.
* `ChainFactorization.CellList.hasCircle_tripleList_left`, `hasCircle_tripleList_right`: its
  circles.
* `ChainFactorization.CellList.wordAt_tripleList_left`, `wordAt_tripleList_right`: the slots of
  their annuli.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- An annulus and a closed incoming boundary with indices that occur once make a circle. -/
theorem hasCircle_of_mem [DecidableEq W] [DecidableEq CI] {t : W × CI}
    {G : List (CellItem L W CI OI OO)} (hG : IsWellFormed G)
    (ha : (G.filterMap CellItem.annulusIndex).Nodup)
    (hc : ((G.filterMap CellItem.closedInIndex).map Prod.fst).Nodup)
    {w : List (ℕ × Option L)} (hw : CellItem.annulus t.1 w ∈ G)
    {s : ℕ} (hs : CellItem.closedIn t.2 s ∈ G) :
    HasCircle t G ∧ wordAt G t.1 = w ∧ slotAt G t.2 = s := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
  have hs' : CellItem.closedIn t.2 s ∈ A ++ B := by
    simpa using hs
  obtain ⟨A', B', hAB⟩ := List.append_of_mem hs'
  rw [List.filterMap_append, List.filterMap_cons_some (f := CellItem.annulusIndex) (b := t.1) rfl,
    List.nodup_middle, List.nodup_cons] at ha
  rw [((List.perm_middle.filterMap CellItem.closedInIndex).map Prod.fst).nodup_iff,
    List.filterMap_cons_none rfl, hAB, List.filterMap_append,
    List.filterMap_cons_some (f := CellItem.closedInIndex) (b := (t.2, s)) rfl, List.map_append,
    List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append,
    ← List.filterMap_append] at hc
  have hoff : ∀ x ∈ A' ++ B', offCircle t x = true := fun x hx => by
    simp only [offCircle, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun he => ha.1 ?_, fun he => hc.1 ?_⟩
    · rw [← List.filterMap_append]
      refine List.mem_filterMap.2 ⟨x, ?_, he⟩
      rw [hAB]
      exact List.perm_middle.mem_iff.2 (List.mem_cons_of_mem _ hx)
    · obtain ⟨p, hp, hpt⟩ := Option.map_eq_some_iff.1 he
      exact List.mem_map.2 ⟨p, List.mem_filterMap.2 ⟨x, hx, hp⟩, hpt⟩
  have hperm : (A ++ CellItem.annulus t.1 w :: B).Perm
      (.annulus t.1 w :: .closedIn t.2 s :: (A' ++ B')) :=
    List.perm_middle.trans (List.Perm.cons _ (hAB ▸ List.perm_middle))
  have hH : HasCircle t (A ++ CellItem.annulus t.1 w :: B) := by
    refine ⟨hG, w, s, hperm.trans (List.Perm.cons _ (List.Perm.cons _ ?_))⟩
    refine (List.Perm.of_eq (List.filter_eq_self.2 hoff).symm).trans ?_
    refine List.Perm.trans ?_ (hperm.filter _).symm
    simp [offCircle, CellItem.annulusIndex, CellItem.closedInIndex]
  refine ⟨hH, ?_, ?_⟩
  · rcases hH.cases_mem hw with h | h | h
    · exact (CellItem.annulus.inj h).2.symm
    · cases h
    · simp [offCircle, CellItem.annulusIndex] at h
  · rcases hH.cases_mem hs with h | h | h
    · cases h
    · exact (CellItem.closedIn.inj h).2.symm
    · simp [offCircle, CellItem.closedInIndex] at h

namespace CellList

variable {α β γ δ : OpenClosedBoundary L} {l : CellList α β} {r : CellList β γ} {s : CellList γ δ}

/-- Two boundary objects beside each other. -/
private def besideBoundary (a b : OpenClosedBoundary L) : OpenClosedBoundary L :=
  ⟨a.numClosed + b.numClosed, a.numOpen + b.numOpen, Fin.append a.src b.src,
    Fin.append a.tgt b.tgt⟩

/-- Separate the two parts of the outer objects again. -/
private def splitIndex {m n k : ℕ} : Fin (m + n) ⊕ Fin k → (Fin m ⊕ Fin n) ⊕ Fin k :=
  Sum.map finSumFinEquiv.symm id

/-- An item of the third surface as one of a pair with the first two. -/
private def thirdItem (x : CellItem L (Fin δ.numClosed) (Fin γ.numClosed) (Fin γ.numOpen)
    (Fin δ.numOpen)) : PairItem (besideBoundary α β) γ (besideBoundary δ β) :=
  (x.mapSlots (2 * · + 1)).mapIndex
    (fun c => Sum.inl (Fin.castAdd β.numClosed c)) Sum.inr Sum.inr
    (fun o => Sum.inl (Fin.castAdd β.numOpen o))

/-- An item of the first two surfaces as one of a pair with the third. -/
private def firstItem (x : PairItem α β γ) :
    PairItem (besideBoundary α β) γ (besideBoundary δ β) :=
  (x.mapSlots (2 * ·)).mapIndex
    (Sum.elim Sum.inr fun c => Sum.inl (Fin.natAdd δ.numClosed c))
    (Sum.elim (fun c => Sum.inl (Fin.castAdd β.numClosed c))
      fun c => Sum.inl (Fin.natAdd α.numClosed c))
    (Sum.elim (fun o => Sum.inl (Fin.castAdd β.numOpen o))
      fun o => Sum.inl (Fin.natAdd α.numOpen o))
    (Sum.elim Sum.inr fun o => Sum.inl (Fin.natAdd δ.numOpen o))

variable (hl : l.IsNodal) (hr : r.IsNodal) (hs : s.IsNodal)

include hl hr hs

/-- **Three surfaces in one list are well formed.** -/
theorem isWellFormed_tripleList : IsWellFormed (tripleList l r s) := by
  set J := joinOpen (pairList l r) with hJdef
  have hJ := isGlueState_joinOpen hl hr
  set S : List (PairItem (besideBoundary α β) γ (besideBoundary δ β)) := s.map thirdItem with hSdef
  set P : List (PairItem (besideBoundary α β) γ (besideBoundary δ β)) := J.map firstItem with hPdef
  have hfodd : Function.Injective fun a : ℕ => 2 * a + 1 := fun a b h => by simpa using h
  have hfeven : Function.Injective fun a : ℕ => 2 * a := fun a b h => by simpa using h
  have hS : IsWellFormed S := isWellFormed_map hfodd _ _ _ _ s hs.isWellFormed
  have hP : IsWellFormed P := isWellFormed_map hfeven _ _ _ _ J hJ.wellFormed
  have hSs : itemSlots S = (itemSlots s).map (2 * · + 1) := itemSlots_map _ _ _ _ s
  have hPs : itemSlots P = (itemSlots J).map (2 * ·) := itemSlots_map _ _ _ _ J
  have hg : IsWellFormed (S ++ P) := isWellFormed_append hS hP (by
    rw [hSs, hPs]
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, e⟩ := List.mem_map.1 hb
    omega)
  -- no inner open boundary of the first pair is left
  have hIn : ∀ o a, CellItem.openIn (.inr o) a ∉ J := fun o a hm => by
    have := hJ.openIn_perm.mem_iff.1 (List.mem_map.2 ⟨(.inr o, a),
      List.mem_filterMap.2 ⟨_, hm, rfl⟩, rfl⟩)
    simp at this
  have hOut : ∀ o a, CellItem.openOut (.inr o) a ∉ J := fun o a hm => by
    have := hJ.openOut_perm.mem_iff.1 (List.mem_map.2 ⟨(.inr o, a),
      List.mem_filterMap.2 ⟨_, hm, rfl⟩, rfl⟩)
    simp at this
  have hinS : ∀ o a, CellItem.openIn (.inr o) a ∈ S ++ P →
      ∃ a', a = 2 * a' + 1 ∧ CellItem.openIn o a' ∈ s := fun o a hm => by
    rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    · cases x <;> simp [thirdItem, CellItem.mapSlots, CellItem.mapIndex] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, rfl, hx⟩
    · cases x <;> simp [firstItem, CellItem.mapSlots, CellItem.mapIndex] at e
      rename_i o' b
      cases o' <;> simp at e
  have houtP : ∀ o b, CellItem.openOut (.inr o) b ∈ S ++ P →
      ∃ b', b = 2 * b' ∧ CellItem.openOut (.inl o) b' ∈ J := fun o b hm => by
    rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    · cases x <;> simp [thirdItem, CellItem.mapSlots, CellItem.mapIndex] at e
    · cases x <;> simp [firstItem, CellItem.mapSlots, CellItem.mapIndex] at e
      rename_i o' b'
      cases o' with
      | inl o' =>
        simp only [Sum.elim_inl, Sum.inr.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨_, rfl, hx⟩
      | inr o' => simp at e
  have hidx : ((S ++ P).filterMap CellItem.openInIndex).map Prod.fst =
      ((s.filterMap CellItem.openInIndex).map Prod.fst).map Sum.inr ++
        ((J.filterMap CellItem.openInIndex).map Prod.fst).map
          (Sum.elim (fun o => Sum.inl (Fin.castAdd β.numOpen o))
            fun o => Sum.inl (Fin.natAdd α.numOpen o)) := by
    simp only [hSdef, hPdef, List.filterMap_append, List.map_append, List.map_filterMap,
      List.filterMap_map]
    congr 1 <;> refine List.filterMap_congr fun x _ => ?_ <;> cases x <;> rfl
  have hnodup : (((S ++ P).filterMap CellItem.openInIndex).map Prod.fst).Nodup := by
    rw [hidx]
    refine List.Nodup.append
      ((hs.openIn_perm.nodup_iff.2 (List.nodup_finRange _)).map Sum.inr_injective)
      (((hJ.openIn_perm.map _).nodup_iff).2 ?_) fun x hx hy => ?_
    · refine ((List.nodup_finRange _).map Sum.inl_injective).map_on ?_
      intro x hx y hy e
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      simp only [Sum.elim_inl] at e
      rw [Fin.castAdd_injective _ _ (Sum.inl_injective e)]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, e⟩ := List.mem_map.1 hy
      cases j <;> simp at e
  have hinner : (((S ++ P).filterMap innerOpenOut).map Prod.fst).Perm
      (((S ++ P).filterMap innerOpenIn).map Prod.fst) := by
    have ho : ((S ++ P).filterMap innerOpenOut).map Prod.fst =
        ((J.filterMap CellItem.openOutIndex).map Prod.fst).filterMap Sum.getLeft? := by
      simp only [hSdef, hPdef, List.filterMap_append, List.map_append, List.map_filterMap,
        List.filterMap_map, List.filterMap_filterMap]
      rw [List.filterMap_eq_nil_iff.2 fun x _ => by cases x <;> rfl, List.nil_append]
      refine List.filterMap_congr fun x _ => ?_
      rcases x with v | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o, a⟩ | ⟨o | o, a⟩ <;> rfl
    have hi : ((S ++ P).filterMap innerOpenIn).map Prod.fst =
        (s.filterMap CellItem.openInIndex).map Prod.fst := by
      simp only [hSdef, hPdef, List.filterMap_append, List.map_append, List.map_filterMap,
        List.filterMap_map]
      rw [List.filterMap_eq_nil_iff (l := J) |>.2 fun x _ => by
        rcases x with v | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o, a⟩ <;> rfl,
        List.append_nil]
      exact List.filterMap_congr fun x _ => by cases x <;> rfl
    rw [ho, hi]
    refine (hJ.openOut_perm.filterMap _).trans ((List.Perm.of_eq ?_).trans hs.openIn_perm.symm)
    simp [List.filterMap_map, Function.comp_def]
  have hg' : IsWellFormed (joinOpen (S ++ P)) := by
    refine isWellFormed_joinOpen hg hnodup hinner fun o a b ha hb => ?_
    obtain ⟨a', rfl, ha'⟩ := hinS o a ha
    obtain ⟨b', rfl, hb'⟩ := houtP o b hb
    have has : a' ∈ itemSlots s := hs.isWellFormed.end_mem_slots ha' List.mem_cons_self
    have hbs : b' ∈ itemSlots J := hJ.wellFormed.end_mem_slots hb' List.mem_cons_self
    have h₁ := hS.agree hg.nodup_slots hg.nodup_ends (List.subset_append_left _ _)
      (a := 2 * a' + 1) (by
        rw [hSs]
        exact List.mem_map.2 ⟨a', has, rfl⟩)
    have h₂ := hP.agree hg.nodup_slots hg.nodup_ends (List.subset_append_right _ _)
      (a := 2 * b') (by
        rw [hPs]
        exact List.mem_map.2 ⟨b', hbs, rfl⟩)
    obtain ⟨hb₁, hb₂⟩ := hJ.openOut_labels o b' hb'
    rw [h₁.2.2.1.trans (braneAfter_map hfodd _ _ _ _ s a'),
      h₁.2.2.2.trans (braneBefore_map hfodd _ _ _ _ s a'),
      h₂.2.2.1.trans (braneAfter_map hfeven _ _ _ _ J b'),
      h₂.2.2.2.trans (braneBefore_map hfeven _ _ _ _ J b'), hb₁, hb₂]
    obtain ⟨ha₁, ha₂⟩ := hs.openIn_labels o a' ha'
    exact ⟨ha₂, ha₁.symm⟩
  -- the list of all three, boundaries renamed
  have hlook : ∀ o : Fin γ.numOpen, ((S ++ P).filterMap CellItem.openInIndex).lookup (.inr o) =
      (inSlot s o).map (2 * · + 1) := fun o => by
    obtain ⟨a, ha, hm⟩ := hs.exists_inSlot o
    rw [ha, Option.map_some]
    have := lawfulBEq_sum (A := Fin (besideBoundary α β).numOpen) (B := Fin γ.numOpen)
    exact lookup_eq_some_of_mem (p := (Sum.inr o, 2 * a + 1)) hnodup
      (List.mem_filterMap.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), rfl⟩)
  have hleft : ∀ {m n k : ℕ} (c : Fin m),
      splitIndex (k := k) (Sum.inl (Fin.castAdd n c)) = Sum.inl (Sum.inl c) := fun c => by
    simp [splitIndex]
  have hright : ∀ {m n k : ℕ} (c : Fin n),
      splitIndex (k := k) (Sum.inl (Fin.natAdd m c)) = Sum.inl (Sum.inr c) := fun c => by
    simp [splitIndex]
  have hT : tripleList l r s = (joinOpen (S ++ P)).map fun x =>
      (x.mapSlots id).mapIndex splitIndex splitIndex splitIndex splitIndex := by
    rw [tripleList, ← hJdef]
    simp only [pairList, List.map_nil, List.append_nil]
    unfold joinOpen
    generalize (S ++ P).filterMap CellItem.openInIndex = T at hlook
    rw [hSdef, hPdef, List.filterMap_append, List.map_append, List.map_filterMap,
      List.map_filterMap, List.filterMap_map, List.filterMap_map, List.filterMap_map]
    refine congrArg₂ (· ++ ·) (List.filterMap_congr fun x _ => ?_)
      (List.filterMap_congr fun x hx => ?_)
    · cases x <;> simp [thirdItem, PairEmbedding.item, embedComposite, CellItem.embed,
        CellItem.mapSlots, CellItem.mapIndex] <;>
        first | exact (hleft _).symm | rfl
    · rcases x with v | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
      case openOut.inl =>
        obtain ⟨v, hv, -⟩ := hs.exists_inSlot o
        simp [firstItem, PairEmbedding.item, embedPairLeft, CellItem.embed, CellItem.mapSlots,
          CellItem.mapIndex, hlook, hv]
      case openIn.inr => exact absurd hx (hIn o a)
      case openOut.inr => exact absurd hx (hOut o a)
      all_goals simp [firstItem, PairEmbedding.item, embedPairLeft, CellItem.embed,
        CellItem.mapSlots, CellItem.mapIndex]
      all_goals first | exact (hleft _).symm | exact (hright _).symm | rfl
  rw [hT]
  exact isWellFormed_map Function.injective_id _ _ _ _ _ hg'

/-- The annuli and the closed incoming boundaries of the list have different indices. -/
theorem nodup_index_tripleList :
    ((tripleList l r s).filterMap CellItem.annulusIndex).Nodup ∧
      (((tripleList l r s).filterMap CellItem.closedInIndex).map Prod.fst).Nodup := by
  have hJ := isGlueState_joinOpen hl hr
  have hann : ∀ {α' β' γ' : OpenClosedBoundary L} {W CI OI OO : Type}
      (E : PairEmbedding α' β' γ' W CI OI OO) (g : List (PairItem α' β' γ')),
      (g.filterMap E.item).filterMap CellItem.annulusIndex =
          (g.filterMap CellItem.annulusIndex).map E.annulus ∧
        ((g.filterMap E.item).filterMap CellItem.closedInIndex).map Prod.fst =
          ((g.filterMap CellItem.closedInIndex).map Prod.fst).map E.closed := by
    intro α' β' γ' W CI OI OO E g
    simp only [List.filterMap_filterMap, List.map_filterMap]
    refine ⟨List.filterMap_congr fun x _ => annulusIndex_embed x,
      List.filterMap_congr fun x _ => ?_⟩
    rw [PairEmbedding.item, closedInIndex_embed, Option.map_map, Option.map_map]
    rfl
  have hs₁ : (pairList ([] : CellList α γ) s).filterMap CellItem.annulusIndex =
        (s.filterMap CellItem.annulusIndex).map Sum.inl ∧
      ((pairList ([] : CellList α γ) s).filterMap CellItem.closedInIndex).map Prod.fst =
        ((s.filterMap CellItem.closedInIndex).map Prod.fst).map Sum.inr := by
    simp only [pairList, List.map_nil, List.append_nil, List.map_filterMap, List.filterMap_map]
    exact ⟨List.filterMap_congr fun x _ => by cases x <;> rfl,
      List.filterMap_congr fun x _ => by cases x <;> rfl⟩
  simp only [tripleList, List.filterMap_append, List.map_append, hann, hs₁]
  constructor
  · refine List.Nodup.append (((hs.annulus_perm.nodup_iff.2 (List.nodup_finRange _)).map
        Sum.inl_injective).map (embedComposite α β s).annulus_injective)
      ((hJ.annulus_perm.nodup_iff.2 ?_).map (embedPairLeft α s).annulus_injective) ?_
    · refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
        ((List.nodup_finRange _).map Sum.inr_injective) fun x hx hy => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, e⟩ := List.mem_map.1 hy
      simp at e
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨-, ⟨i, -, rfl⟩, rfl⟩ := hx
      obtain ⟨j, -, e⟩ := hy
      cases j <;> simp [embedComposite, embedPairLeft] at e
  · refine List.Nodup.append (((hs.closedIn_perm.nodup_iff.2 (List.nodup_finRange _)).map
        Sum.inr_injective).map (embedComposite α β s).closed_injective)
      ((hJ.closedIn_perm.nodup_iff.2 ?_).map (embedPairLeft α s).closed_injective) ?_
    · refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
        ((List.nodup_finRange _).map Sum.inr_injective) fun x hx hy => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, e⟩ := List.mem_map.1 hy
      simp at e
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨-, ⟨i, -, rfl⟩, rfl⟩ := hx
      obtain ⟨j, -, e⟩ := hy
      simp [embedComposite, embedPairLeft] at e

/-- The data of a circle between the first and the second surface. -/
theorem circle_data_left (c : Fin β.numClosed) :
    HasCircle (circleLeft α δ (γ := γ) c) (tripleList l r s) ∧
      (∃ a, CellItem.closedIn c a ∈ r ∧
        slotAt (tripleList l r s) (circleLeft α δ (γ := γ) c).2 = 4 * a + 2) ∧
      ∀ x ∈ (wordAt (tripleList l r s) (circleLeft α δ (γ := γ) c).1).map Prod.fst,
        ∃ k, x = 4 * k := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr.closedIn_perm.mem_iff.2 (List.mem_finRange c))
  obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.1 hp
  cases y <;> simp [CellItem.closedInIndex] at hyp
  subst hyp
  rename_i c a
  obtain ⟨y', hy', hyc⟩ := List.mem_filterMap.1 (hl.annulus_perm.mem_iff.2 (List.mem_finRange c))
  cases y' <;> simp [CellItem.annulusIndex] at hyc
  subst hyc
  rename_i c w
  have hcl : CellItem.closedIn (.inl (.inr c)) (4 * a + 2) ∈ tripleList l r s := by
    refine List.mem_append_right _ (List.mem_filterMap.2 ⟨CellItem.closedIn (.inr c) (2 * a + 1),
      mem_joinOpen_of_mem (List.mem_append_left _ (List.mem_map.2 ⟨_, hy, rfl⟩))
        (fun _ _ e => by simp at e) (fun _ _ e => by simp at e), ?_⟩)
    simp [PairEmbedding.item, embedPairLeft, CellItem.embed]
    omega
  have han : CellItem.annulus (.inl (.inr c))
      ((w.map (Prod.map (2 * ·) id)).map (Prod.map (2 * ·) id)) ∈ tripleList l r s := by
    refine List.mem_append_right _ (List.mem_filterMap.2
      ⟨CellItem.annulus (.inr c) (w.map (Prod.map (2 * ·) id)),
      mem_joinOpen_of_mem (List.mem_append_right _ (List.mem_map.2 ⟨_, hy', rfl⟩))
        (fun _ _ e => by simp at e) (fun _ _ e => by simp at e), ?_⟩)
    simp [PairEmbedding.item, embedPairLeft, CellItem.embed]
  obtain ⟨h, hw, ha⟩ := hasCircle_of_mem (t := circleLeft α δ (γ := γ) c)
    (isWellFormed_tripleList hl hr hs) (nodup_index_tripleList hl hr hs).1
    (nodup_index_tripleList hl hr hs).2 han hcl
  refine ⟨h, ⟨a, hy, ha⟩, fun x hx => ?_⟩
  rw [hw, List.map_map, List.map_map] at hx
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨z.1, by simp; omega⟩

/-- The data of a circle between the second and the third surface. -/
theorem circle_data_right (c : Fin γ.numClosed) :
    HasCircle (circleRight α β δ c) (tripleList l r s) ∧
      (∃ a, CellItem.closedIn c a ∈ s ∧
        slotAt (tripleList l r s) (circleRight α β δ c).2 = 2 * a + 1) ∧
      ∀ x ∈ (wordAt (tripleList l r s) (circleRight α β δ c).1).map Prod.fst,
        ∃ k, x = 4 * k + 2 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hs.closedIn_perm.mem_iff.2 (List.mem_finRange c))
  obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.1 hp
  cases y <;> simp [CellItem.closedInIndex] at hyp
  subst hyp
  rename_i c a
  obtain ⟨y', hy', hyc⟩ := List.mem_filterMap.1 (hr.annulus_perm.mem_iff.2 (List.mem_finRange c))
  cases y' <;> simp [CellItem.annulusIndex] at hyc
  subst hyc
  rename_i c w
  have hcl : CellItem.closedIn (.inr c) (2 * a + 1) ∈ tripleList l r s :=
    List.mem_append_left _ (List.mem_filterMap.2 ⟨CellItem.closedIn (.inr c) (2 * a + 1),
      List.mem_append_left _ (List.mem_map.2 ⟨_, hy, rfl⟩), rfl⟩)
  have han : CellItem.annulus (.inr c)
      ((w.map (Prod.map (2 * · + 1) id)).map (Prod.map (2 * ·) id)) ∈ tripleList l r s := by
    refine List.mem_append_right _ (List.mem_filterMap.2
      ⟨CellItem.annulus (.inl c) (w.map (Prod.map (2 * · + 1) id)),
      mem_joinOpen_of_mem (List.mem_append_left _ (List.mem_map.2 ⟨_, hy', rfl⟩))
        (fun _ _ e => by simp at e) (fun _ _ e => by simp at e), ?_⟩)
    simp [PairEmbedding.item, embedPairLeft, CellItem.embed]
  obtain ⟨h, hw, ha⟩ := hasCircle_of_mem (t := circleRight α β δ c)
    (isWellFormed_tripleList hl hr hs) (nodup_index_tripleList hl hr hs).1
    (nodup_index_tripleList hl hr hs).2 han hcl
  refine ⟨h, ⟨a, hy, ha⟩, fun x hx => ?_⟩
  rw [hw, List.map_map, List.map_map] at hx
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨z.1, by simp; omega⟩

/-- A closed boundary between the first and the second surface is a circle. -/
theorem hasCircle_tripleList_left (c : Fin β.numClosed) :
    HasCircle (circleLeft α δ (γ := γ) c) (tripleList l r s) :=
  (circle_data_left hl hr hs c).1

/-- A closed boundary between the second and the third surface is a circle. -/
theorem hasCircle_tripleList_right (c : Fin γ.numClosed) :
    HasCircle (circleRight α β δ c) (tripleList l r s) :=
  (circle_data_right hl hr hs c).1

/-- The annulus of a circle on the left is on the first surface. -/
theorem wordAt_tripleList_left {c : Fin β.numClosed} {x : ℕ}
    (hx : x ∈ (wordAt (tripleList l r s) (circleLeft α δ (γ := γ) c).1).map Prod.fst) :
    ∃ k, x = 4 * k :=
  (circle_data_left hl hr hs c).2.2 x hx

/-- The annulus of a circle on the right is on the second surface. -/
theorem wordAt_tripleList_right {c : Fin γ.numClosed} {x : ℕ}
    (hx : x ∈ (wordAt (tripleList l r s) (circleRight α β δ c).1).map Prod.fst) :
    ∃ k, x = 4 * k + 2 :=
  (circle_data_right hl hr hs c).2.2 x hx

end CellList

end ChainFactorization
