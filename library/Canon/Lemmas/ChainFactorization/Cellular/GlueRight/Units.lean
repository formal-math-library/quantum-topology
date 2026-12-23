/-
A disc with one slot in the second cell of a composite.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface

/-!
# Units in the second cell

Gluing only makes words longer and keeps their first slots, so a disc with one slot that meets a
disc with room or an inner slot of an annulus still does so in every term of a composite, and the
composite gives zero.

* `ChainFactorization.HasUnit`: such a disc.
* `ChainFactorization.CellList.glueSum_unitAtDisc`,
  `ChainFactorization.CellList.glueSum_unitAtAnnulus`: the composites with the two relations.
-/

universe w u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- A disc with the one slot `b`, joined to a slot `a` of a disc with four slots or more or to an
inner slot `a` of an annulus. -/
def HasUnit (g : List (CellItem L W CI OI OO)) (a b : ℕ) : Prop :=
  (∃ lb, CellItem.disc [(b, lb)] ∈ g) ∧ CellItem.edge a b ∈ g ∧
    ∃ y ∈ g, (∃ w, y = CellItem.disc w ∧ 4 ≤ w.length ∧ a ∈ w.map Prod.fst) ∨
      ∃ c w, y = CellItem.annulus c w ∧ a ∈ w.tail.map Prod.fst

/-- A sublist with the same first entry has its tail among the other's. -/
theorem tail_sublist_of_head {A : Type*} {v w : List A} (h : v.Sublist w)
    (hh : w.head? = v.head?) : v.tail.Sublist w.tail := by
  cases v with
  | nil => exact List.nil_sublist _
  | cons x v => exact h.tail

/-- An insertion keeps every item, with a longer word that starts as before. -/
theorem exists_item_insertAfter (d : ℤ) (x : ℕ) (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} {y : CellItem L W CI OI OO} (hy : y ∈ g) :
    ∃ w, y.word.Sublist w ∧ w.head? = y.word.head? ∧ (x ∈ y.word.map Prod.fst ∨ w = y.word) ∧
      y.modifyWord (fun _ => w) ∈ (insertAfter d x B g).2 := by
  have hself : ∀ z : CellItem L W CI OI OO, z.modifyWord (fun _ => z.word) = z := fun z => by
    cases z <;> rfl
  induction g with
  | nil => cases hy
  | cons z g ih =>
    by_cases hz : x ∈ z.word.map Prod.fst
    · obtain ⟨p, l, q, hw, hp⟩ := exists_split hz
      rw [insertAfter_cons_split d B g hw hp]
      rcases List.mem_cons.1 hy with rfl | hy
      · refine ⟨p ++ (x, l) :: (B ++ q), ?_, ?_, .inl hz, List.mem_cons_self⟩
        · rw [hw]
          exact ((List.sublist_append_right B q).cons_cons _).append_left p
        · rw [hw]
          cases p <;> simp
      · exact ⟨_, List.Sublist.refl _, rfl, .inr rfl, List.mem_cons_of_mem _ (by rwa [hself])⟩
    · rw [insertAfter_cons_of_notMem d B g hz]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, List.Sublist.refl _, rfl, .inr rfl, by rw [hself]; exact List.mem_cons_self⟩
      · obtain ⟨w, h₁, h₂, h₃, h₄⟩ := ih hy
        exact ⟨w, h₁, h₂, h₃, List.mem_cons_of_mem _ h₄⟩

/-- A family of insertions keeps every item, with a longer word that starts as before and is
the same if no block goes after one of its slots. -/
theorem exists_item_foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)} {y : CellItem L W CI OI OO} (hy : y ∈ g) :
    ∃ w, y.word.Sublist w ∧ w.head? = y.word.head? ∧
      ((∀ b ∈ blocks, b.2 = [] ∨ b.1 ∉ y.word.map Prod.fst) → w = y.word) ∧
      y.modifyWord (fun _ => w) ∈
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g)).2 := by
  induction blocks with
  | nil => exact ⟨y.word, List.Sublist.refl _, rfl, fun _ => rfl, by cases y <;> exact hy⟩
  | cons b blocks ih =>
    obtain ⟨w, h₁, h₂, h₃, h₄⟩ := ih
    rw [List.foldr_cons]
    by_cases hb : b.2 = []
    · refine ⟨w, h₁, h₂, fun h => h₃ fun c hc => h c (List.mem_cons_of_mem _ hc), ?_⟩
      simp only [hb, insertAfter_nil]
      exact h₄
    obtain ⟨v, k₁, k₂, k₃, k₄⟩ := exists_item_insertAfter d b.1 b.2 h₄
    cases y with
    | disc u | annulus c u =>
      refine ⟨v, h₁.trans k₁, k₂.trans h₂, fun h => ?_, k₄⟩
      have hw := h₃ fun c hc => h c (List.mem_cons_of_mem _ hc)
      subst hw
      exact k₃.resolve_left ((h b List.mem_cons_self).resolve_left hb)
    | _ => exact ⟨[], List.Sublist.refl _, rfl, fun _ => rfl, k₄⟩

/-- A family of insertions with none after the slot of the unit keeps the unit. -/
theorem HasUnit.foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)} {a b : ℕ} (h : HasUnit g a b)
    (hkey : ∀ x ∈ blocks, x.1 = b → x.2 = []) :
    HasUnit (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
      (e, g)).2 a b := by
  obtain ⟨⟨lb, hdisc⟩, hedge, y, hy, hcase⟩ := h
  refine ⟨⟨lb, ?_⟩, ?_, ?_⟩
  · obtain ⟨v, -, -, hsame, hv⟩ := exists_item_foldr_insertAfter d blocks e hdisc
    obtain rfl : v = [(b, lb)] := hsame fun x hx => (em (x.1 = b)).imp (hkey x hx) fun e => by
      simp [CellItem.word, e]
    exact hv
  · obtain ⟨v, -, -, -, hv⟩ := exists_item_foldr_insertAfter d blocks e hedge
    exact hv
  · obtain ⟨v, hsub, hhead, -, hv⟩ := exists_item_foldr_insertAfter d blocks e hy
    rcases hcase with ⟨u, rfl, hlen, ha⟩ | ⟨i, u, rfl, ha⟩
    · exact ⟨_, hv, .inl ⟨v, rfl, hlen.trans hsub.length_le, (hsub.map Prod.fst).subset ha⟩⟩
    · exact ⟨_, hv, .inr ⟨i, v, rfl, ((tail_sublist_of_head hsub hhead).map Prod.fst).subset ha⟩⟩

/-- Leaving out boundaries and relabelling the slots other than those of the unit keeps the
unit. -/
theorem HasUnit.filter_map {g : List (CellItem L W CI OI OO)} {a b : ℕ} (h : HasUnit g a b)
    {p : CellItem L W CI OI OO → Bool} {f : ℕ × Option L → ℕ × Option L}
    (hp : ∀ y, y.closedInIndex = none → p y = true)
    (hf : ∀ z : ℕ × Option L, z.1 = a ∨ z.1 = b → (f z).1 = z.1) :
    HasUnit ((g.filter p).map (CellItem.modifyWord (List.map f))) a b := by
  obtain ⟨⟨lb, hdisc⟩, hedge, y, hy, hcase⟩ := h
  have himage : ∀ x ∈ g, x.closedInIndex = none →
      x.modifyWord (List.map f) ∈ (g.filter p).map (CellItem.modifyWord (List.map f)) :=
    fun x hx hn => List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hp x hn⟩)
  have hmap : ∀ {u : List (ℕ × Option L)}, a ∈ u.map Prod.fst → a ∈ (u.map f).map Prod.fst :=
    fun {u} hu => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
      exact List.mem_map.2 ⟨_, List.mem_map_of_mem hz, hf z (.inl rfl)⟩
  refine ⟨⟨(f (b, lb)).2, ?_⟩, himage _ hedge rfl, ?_⟩
  · have := himage _ hdisc rfl
    rwa [CellItem.modifyWord, List.map_singleton,
      show f (b, lb) = (b, (f (b, lb)).2) from Prod.ext (hf _ (.inr rfl)) rfl] at this
  · rcases hcase with ⟨u, rfl, hlen, ha⟩ | ⟨i, u, rfl, ha⟩
    · exact ⟨_, himage _ hy rfl, .inl ⟨_, rfl, by simpa using hlen, hmap ha⟩⟩
    · refine ⟨_, himage _ hy rfl, .inr ⟨i, _, rfl, ?_⟩⟩
      rw [← List.map_tail]
      exact hmap ha

namespace CellList

variable {α β γ : OpenClosedBoundary L} {r : CellList β γ}

/-- A closed boundary of the second cell is not at the end of an edge. -/
theorem IsNodal.closedIn_ne_edge (hr : r.IsNodal) {c : Fin β.numClosed} {s a b : ℕ}
    (hs : (c, s) ∈ r.filterMap CellItem.closedInIndex) (he : CellItem.edge a b ∈ r) :
    s ≠ a ∧ s ≠ b := by
  obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.1 hs
  cases x <;> simp [CellItem.closedInIndex] at hxs
  rename_i c' s'
  obtain ⟨rfl, rfl⟩ := hxs
  have hn := hr.ends_perm.nodup_iff.2 hr.nodup_slots
  have hdis := (List.nodup_flatMap.1 hn).2
  have hne : ∀ e ∈ (CellItem.edge a b : CellItem L (Fin γ.numClosed) (Fin β.numClosed)
      (Fin β.numOpen) (Fin γ.numOpen)).ends, s' ≠ e := fun e he' h => by
    subst h
    exact @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩ hdis _ he _ hx (by simp) _ he'
      (by simp [CellItem.ends])
  exact ⟨hne a (by simp [CellItem.ends]), hne b (by simp [CellItem.ends])⟩

/-- The marked points of the circles are not the ends of an edge of the second cell. -/
theorem IsNodal.lookup_ne_edge (hr : r.IsNodal) {a b : ℕ} (he : CellItem.edge a b ∈ r)
    {c : Fin β.numClosed} {s : ℕ}
    (hs : ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c) =
      some s) : s ≠ 2 * a + 1 ∧ s ≠ 2 * b + 1 := by
  obtain ⟨e, rfl, h⟩ := exists_of_lookup_closedInIndex _ r hs
  obtain ⟨h₁, h₂⟩ := hr.closedIn_ne_edge h he
  omega

/-- A step of gluing keeps a disc with one slot next to room. -/
theorem hasUnit_of_mem_insertAnnulus {d : ℤ} {c : Fin β.numClosed}
    {g : List (PairItem α β γ)} {w : List (ℕ × Option L)} {a b : ℕ}
    (hab : ∀ s, ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup
      (.inr c) = some s → s ≠ a ∧ s ≠ b)
    (hroom : ¬ ((pairList ([] : CellList α β) r).any fun y =>
      y.isStable && y.word.any fun z => z.1 = b) = true)
    (h : HasUnit g a b)
    {u : ℤ × List (PairItem α β γ)}
    (hu : u ∈ insertAnnulus d (pairList ([] : CellList α β) r) c w g) :
    HasUnit u.2 a b := by
  unfold insertAnnulus at hu
  split at hu
  case h_2 => cases hu
  rename_i s first rest hl
  obtain ⟨pieces, hp, rfl⟩ := List.mem_map.1 hu
  simp only
  obtain ⟨hne₁, hne₂⟩ := hab s hl
  obtain ⟨hfit, -⟩ := mem_distributions.1 hp
  refine (h.foldr_insertAfter d _ 0 fun x hx e => ?_).filter_map ?_ ?_
  · exact List.forall₂_zip hfit
      (by rw [List.zip_map_left]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      (by simpa [e] using hroom)
  · intro y hy
    simp [hy]
    rfl
  · intro z hz
    have hzs : z.1 ≠ s := by rcases hz with e | e <;> rw [e] <;> [exact hne₁.symm; exact hne₂.symm]
    split <;> simp [hzs]

variable {K : Type w} [CommRing K] {d : ℤ}

/-- A list of items with such a disc gives zero. -/
theorem chainClass_eq_zero_of_hasUnit {δ ε : OpenClosedBoundary L} {g : CellList δ ε} {a b : ℕ}
    (h : HasUnit g a b) : chainClass K d g = 0 := by
  classical
  obtain ⟨⟨lb, hdisc⟩, hedge, y, hy, hcase⟩ := h
  have hne : (CellItem.disc [(b, lb)] : CellItem L _ _ _ _) ≠ y := by
    rcases hcase with ⟨w, rfl, hw, -⟩ | ⟨c, w, rfl, -⟩
    · intro e
      cases e
      simp at hw
    · exact fun e => by cases e
  have hne' : (CellItem.edge a b : CellItem L _ _ _ _) ≠ y := by
    rcases hcase with ⟨w, rfl, -, -⟩ | ⟨c, w, rfl, -⟩ <;> exact fun e => by cases e
  obtain ⟨R, hR⟩ : ∃ R : CellList δ ε,
      g.Perm (.disc [(b, lb)] :: .edge a b :: y :: R) := by
    refine ⟨((g.erase (.disc [(b, lb)])).erase (.edge a b)).erase y, ?_⟩
    have h₁ := List.perm_cons_erase hdisc
    have hedge' : CellItem.edge a b ∈ g.erase (.disc [(b, lb)]) :=
      (List.mem_erase_of_ne (by simp)).2 hedge
    have hy' : y ∈ (g.erase (.disc [(b, lb)])).erase (.edge a b) :=
      (List.mem_erase_of_ne hne'.symm).2 ((List.mem_erase_of_ne hne.symm).2 hy)
    exact h₁.trans (((List.perm_cons_erase hedge').trans
      ((List.perm_cons_erase hy').cons _)).cons _)
  rcases hcase with ⟨w, rfl, hlen, ha⟩ | ⟨c, w, rfl, ha⟩
  · obtain ⟨p, la, q, rfl, -⟩ := exists_split ha
    exact chainClass_eq_zero_of_perm hR (chainClass_unit_disc [] R p q hlen)
  · refine chainClass_eq_zero_of_perm (l' := [CellItem.annulus c w] ++
      CellItem.disc [(b, lb)] :: CellItem.edge a b :: R) ?_ (chainClass_unit_inner
        ⟨_, List.mem_singleton.2 rfl, rfl, fun _ h => (by cases h), ha⟩)
    exact hR.trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

/-- Forgetting the glued boundary keeps such a disc. -/
theorem IsRightState.hasUnit {g : List (PairItem α β γ)} {cs : List (Fin β.numClosed)}
    (hg : IsRightState r cs g) {a b : ℕ} (h : HasUnit g a b) :
    HasUnit (g.filterMap lowerItem) a b := by
  obtain ⟨⟨lb, hdisc⟩, hedge, y, hy, hcase⟩ := h
  refine ⟨⟨lb, List.mem_filterMap.2 ⟨_, hdisc, rfl⟩⟩, List.mem_filterMap.2 ⟨_, hedge, rfl⟩, ?_⟩
  rcases hcase with ⟨w, rfl, hw⟩ | ⟨c, w, rfl, ha⟩
  · exact ⟨_, List.mem_filterMap.2 ⟨_, hy, rfl⟩, .inl ⟨w, rfl, hw⟩⟩
  · cases c with
    | inr c => exact absurd rfl (hg.annulusIndex_ne _ hy c)
    | inl c => exact ⟨_, List.mem_filterMap.2 ⟨_, hy, rfl⟩, .inr ⟨c, w, rfl, ha⟩⟩

/-- A state with such a disc has it in every term. -/
theorem hasUnit_of_mem_foldl (hr : r.IsNodal) {V : Fin β.numClosed → List (ℕ × Option L)}
    (hV : ∀ c, ∀ z ∈ V c, Even z.1) {a b : ℕ}
    (hab : ∀ c s, ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup
      (.inr c) = some s → s ≠ a ∧ s ≠ b)
    (hroom : ¬ ((pairList ([] : CellList α β) r).any fun y =>
      y.isStable && y.word.any fun z => z.1 = b) = true) :
    ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))), cs.Nodup →
      (∀ t ∈ ts, IsRightState r cs t.2 ∧ HasUnit t.2 a b) →
        ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts,
          IsRightState r [] t.2 ∧ HasUnit t.2 a b := by
  intro cs
  induction cs with
  | nil => exact fun ts _ h => h
  | cons c cs ih =>
    intro ts hn h
    rw [List.nodup_cons] at hn
    refine ih _ hn.2 fun u hu => ⟨IsRightState.of_mem_flatMap hr hV hn.1 (fun t ht => (h t ht).1)
      u hu, ?_⟩
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact hasUnit_of_mem_insertAnnulus (hab c) hroom (h t ht).2 (u := v) hv

variable (K) in
/-- **A second cell with a disc with one slot next to room** gives zero in every composite. -/
theorem glueSum_eq_zero_of_hasUnit {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal)
    {a b : ℕ} (h : HasUnit r a b) : glueSum K d l r = 0 := by
  obtain ⟨⟨lb, hdisc⟩, hedge, y, hy, hcase⟩ := h
  let up : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      PairItem α β γ := fun x =>
    (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl
  have hg : pairList ([] : CellList α β) r = r.map up := by simp [pairList, up]
  have hjoin : ∀ x ∈ r, (∀ o c, x ≠ .openIn o c) →
      up x ∈ joinOpen (pairList ([] : CellList α β) r) := fun x hx hne => by
    rw [hg, joinOpen]
    refine List.mem_filterMap.2 ⟨up x, List.mem_map_of_mem hx, ?_⟩
    cases x <;> first | rfl | exact absurd rfl (hne _ _)
  have hroom : ¬ ((pairList ([] : CellList α β) r).any fun y =>
      y.isStable && y.word.any fun z => z.1 = 2 * b + 1) = true := fun e => by
    simp only [hg, List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true,
      decide_eq_true_eq] at e
    obtain ⟨x, hx, hst, z, hz, hzb⟩ := e
    have hbx : b ∈ x.word.map Prod.fst := by
      cases x <;> simp [up, CellItem.word, CellItem.mapSlots, CellItem.mapIndex] at hz <;>
        obtain ⟨v, l', hvl, rfl⟩ := hz <;> simp at hzb <;> subst hzb <;>
        exact List.mem_map.2 ⟨_, hvl, rfl⟩
    have := eq_of_mem_word (L := L) (by simpa [CellList.slots, List.map_flatMap] using
      hr.nodup_slots) hx hdisc hbx (by simp [CellItem.word])
    subst this
    simp [up, CellItem.isStable, CellItem.mapSlots, CellItem.mapIndex] at hst
  have hstart : HasUnit (joinOpen (pairList ([] : CellList α β) r)) (2 * a + 1) (2 * b + 1) := by
    refine ⟨⟨lb, ?_⟩, hjoin _ hedge (by simp), ?_⟩
    · exact hjoin _ hdisc (by simp)
    · rcases hcase with ⟨w, rfl, hw, ha⟩ | ⟨c, w, rfl, ha⟩
      · refine ⟨_, hjoin _ hy (by simp), .inl ⟨_, rfl, by simpa using hw, ?_⟩⟩
        simpa [List.map_map, Function.comp_def] using ha
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
        refine ⟨_, hjoin _ hy (by simp), .inr ⟨_, _, rfl, ?_⟩⟩
        rw [← List.map_tail]
        exact List.mem_map.2 ⟨_, List.mem_map_of_mem hz, rfl⟩
  rw [glueSum_eq K d hl hr, signedSum_eq_zero fun t ht => ?_]
  · exact smul_zero (M := K) (A := SurfaceChains K d α γ) _
  obtain ⟨hst, hu⟩ := hasUnit_of_mem_foldl (V := pairWord l) hr
    (fun c z hz => even_of_mem_pairWord hz) (fun c s hs => hr.lookup_ne_edge hedge hs) hroom
    (List.finRange β.numClosed) _ (List.nodup_finRange _) (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      exact ⟨isRightState_joinOpen hr _, hstart⟩) t ht
  obtain ⟨⟨lb', h₁⟩, h₂, y', h₃, h₄⟩ := hst.hasUnit hu
  exact chainClass_eq_zero_of_hasUnit ⟨⟨lb', List.mem_append_left _ h₁⟩,
    List.mem_append_left _ h₂, y', List.mem_append_left _ h₃, h₄⟩

variable (K) in
/-- The relation of a disc with one slot at a disc with four slots or more. -/
theorem glueSum_unitAtDisc {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {a b : ℕ} {la lb : Option L} {v : List (ℕ × Option L)} (hv : 3 ≤ v.length)
    (hr : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: v) :: post)) :
    glueSum K d l (pre ++ .disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: v) :: post) = 0 :=
  glueSum_eq_zero_of_hasUnit K hl hr (a := a) (b := b)
    ⟨⟨lb, by simp⟩, by simp, .disc ((a, la) :: v), by simp,
      .inl ⟨_, rfl, by simp; omega, by simp⟩⟩

variable (K) in
/-- The relation of a disc with one slot at an inner slot of an annulus. -/
theorem glueSum_unitAtAnnulus {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {a b : ℕ} {la lb : Option L} {c : Fin γ.numClosed} {v v' : List (ℕ × Option L)} (hv : v ≠ [])
    (hr : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: v') :: post)) :
    glueSum K d l (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: v') :: post)
      = 0 :=
  glueSum_eq_zero_of_hasUnit K hl hr (a := a) (b := b)
    ⟨⟨lb, by simp⟩, by simp, .annulus c (v ++ (a, la) :: v'), by simp,
      .inr ⟨c, _, rfl, by
        obtain ⟨z, u, rfl⟩ := List.exists_cons_of_ne_nil hv
        simp⟩⟩

end CellList

end ChainFactorization
