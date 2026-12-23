/-
Reorderings of the second cell of a composite.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Reorder

/-!
# Reordering the second cell of a composite

Exchanging two items of the second cell, rotating one of its discs or reversing one of its edges
changes neither its circles nor its room, and the change is carried through the gluing of all
closed boundaries, so the composite changes by the sign of the move.

* `ChainFactorization.CellList.glueRight_reorder`: the move is carried through all gluings.
* `ChainFactorization.CellList.glueSum_exchange`, `glueSum_rotate`, `glueSum_reverse`: the
  composites.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

section Sums

variable {M Y : Type*} [AddCommGroup M] [Module K M]

/-- Two signed sums with terms corresponding up to one common factor. -/
theorem signedSum_forall₂ {f g : Y → M} {a : K} {ts ts' : List (ℤ × Y)}
    (h : List.Forall₂ (fun t t' => ((t.1.negOnePow : ℤ) : K) • f t.2 =
      a • ((t'.1.negOnePow : ℤ) : K) • g t'.2) ts ts') :
    signedSum K f ts = a • signedSum K g ts' := by
  induction h with
  | nil => simp
  | cons e _ ih => rw [signedSum_cons, signedSum_cons, smul_add, ih, e]

end Sums

namespace CellList

variable {r r' : CellList β γ}

/-- **A reordering of the second cell is carried through all gluings.** -/
theorem glueRight_reorder (hr : r.IsNodal) {V : Fin β.numClosed → List (ℕ × Option L)}
    (hV : ∀ c, ∀ z ∈ V c, Even z.1) {cs : List (Fin β.numClosed)} (hcs : cs.Nodup)
    (hsame : ∀ c w g, insertAnnulus d (pairList ([] : CellList α β) r') c w g =
      insertAnnulus d (pairList ([] : CellList α β) r) c w g) {k : ℤ}
    (h₀ : ReorderRel d (joinOpen (pairList ([] : CellList α β) r)) k
      (joinOpen (pairList ([] : CellList α β) r'))) :
    List.Forall₂ (fun t t' => ∃ k', ReorderRel d t.2 k' t'.2 ∧ Even (t.1 + t'.1 + k + k'))
      (glueRight (α := α) d r V cs) (glueRight (α := α) d r' V cs) := by
  have key : ∀ (cs : List (Fin β.numClosed)) (ts ts' : List (ℤ × List (PairItem α β γ))),
      cs.Nodup → (∀ t ∈ ts, IsRightState r cs t.2) →
      List.Forall₂ (fun t t' => ∃ k', ReorderRel d t.2 k' t'.2 ∧ Even (t.1 + t'.1 + k + k'))
        ts ts' →
      List.Forall₂ (fun t t' => ∃ k', ReorderRel d t.2 k' t'.2 ∧ Even (t.1 + t'.1 + k + k'))
        (cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts)
        (cs.foldl (fun ts c => ts.flatMap (rightStep d r' V c)) ts') := by
    intro cs
    induction cs with
    | nil => exact fun ts ts' _ _ h => h
    | cons c cs ih =>
      intro ts ts' hn hts h
      rw [List.nodup_cons] at hn
      refine ih _ _ hn.2 (IsRightState.of_mem_flatMap hr hV hn.1 hts) ?_
      refine List.rel_flatMap ((List.forall₂_and_left _ _).2 ⟨hts, h⟩) ?_
      rintro t t' ⟨hst, k₁, r₁, j₁, e₁⟩
      simp only [rightStep, hsame, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine (r₁.insertAnnulus fun s hl x hx => ⟨hst.stable c List.mem_cons_self s hl x hx,
        hst.count_le c List.mem_cons_self s hl x hx, fun hm => ?_⟩).imp
          fun u u' ⟨k₂, r₂, j₂, e₂⟩ => ?_
      · obtain ⟨a, rfl, -⟩ := exists_of_lookup_closedInIndex _ r hl
        obtain ⟨i, hi, -⟩ := exists_of_mem_circleCorners _ r hx
        obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hm
        exact Nat.not_even_iff_odd.2 (⟨i, hzx.trans hi⟩ : Odd z.1)
          (hV c z (List.mem_of_mem_tail hz))
      refine ⟨k₂, r₂, j₁ + j₂ - k₁ + ((V c).length - 1 : ℕ) * (itemsDegree d t.2 + 1), ?_⟩
      rw [← r₁.itemsDegree_eq]
      linear_combination e₁ + e₂
  exact key cs _ _ hcs (fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    exact isRightState_joinOpen hr cs) (List.Forall₂.cons ⟨k, h₀, k, by simp⟩ .nil)

/-- Forgetting the glued boundary keeps the degree. -/
theorem degree_of_lowerItem {y : PairItem α β γ}
    {z : CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen)}
    (h : lowerItem y = some z) : z.degree d = y.degree d := by
  cases y with
  | annulus c w => cases c <;> simp [lowerItem] at h; subst h; rfl
  | closedIn c a => cases c <;> simp [lowerItem] at h; subst h; rfl
  | openIn c a => cases c <;> simp [lowerItem] at h; subst h; rfl
  | openOut c a => cases c <;> simp [lowerItem] at h; subst h; rfl
  | _ => simp [lowerItem] at h; subst h; rfl

end CellList

open CellList in
/-- An item that is forgotten was there before the reordering. -/
theorem ReorderRel.mem_of_lowerItem_none {g g' : List (PairItem α β γ)} {k : ℤ}
    (h : ReorderRel d g k g') {y : PairItem α β γ} (hy : y ∈ g') (hn : lowerItem y = none) :
    y ∈ g := by
  induction h with
  | refl g => exact hy
  | swap pre post u v => exact ((List.Perm.swap u v post).append_left pre).mem_iff.1 hy
  | turn pre post a t =>
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    rcases hy with hy | rfl | hy
    exacts [.inl hy, absurd hn (by simp [lowerItem]), .inr (.inr hy)]
  | flip pre post a b =>
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    rcases hy with hy | rfl | hy
    exacts [.inl hy, absurd hn (by simp [lowerItem]), .inr (.inr hy)]
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hy)

open CellList in
/-- A reordering before forgetting the glued boundary multiplies the chain by its sign. -/
theorem ReorderRel.chainClass_lower {g g' : List (PairItem α β γ)} {k : ℤ}
    (h : ReorderRel d g k g') (O : CellList α γ)
    (hd : ∀ y ∈ g, lowerItem y = none → y.degree d = 0)
    (hs : CellList.IsNodal (g.filterMap lowerItem ++ O : CellList α γ)) :
    CellList.IsNodal (g'.filterMap lowerItem ++ O : CellList α γ) ∧
      chainClass K d (g.filterMap lowerItem ++ O : CellList α γ) =
        (((k.negOnePow : ℤ)) : K) • chainClass K d (g'.filterMap lowerItem ++ O : CellList α γ) :=
      by
  induction h with
  | refl g =>
    refine ⟨hs, ?_⟩
    rw [Int.negOnePow_zero, Units.val_one, Int.cast_one]
    exact (one_smul K (α := SurfaceChains K d α γ) _).symm
  | swap pre post x y =>
    simp only [List.filterMap_append, List.filterMap_cons] at hs ⊢
    cases hx : lowerItem x with
    | none =>
      simp only [hx, hd x (by simp) hx, zero_mul, Int.negOnePow_zero, Units.val_one,
        Int.cast_one] at hs ⊢
      exact ⟨hs, (one_smul K (α := SurfaceChains K d α γ) _).symm⟩
    | some x' =>
      cases hy : lowerItem y with
      | none =>
        simp only [hx, hy, hd y (by simp) hy, mul_zero, Int.negOnePow_zero, Units.val_one,
          Int.cast_one] at hs ⊢
        exact ⟨hs, (one_smul K (α := SurfaceChains K d α γ) _).symm⟩
      | some y' =>
        simp only [hx, hy, List.append_assoc, List.cons_append] at hs ⊢
        have hrel := CellRelation.exchange (d := d) (pre.filterMap lowerItem : CellList α γ)
          (post.filterMap lowerItem ++ O) x' y'
        rw [← degree_of_lowerItem hx, ← degree_of_lowerItem hy]
        exact ⟨hrel.isNodal hs (Units.ne_zero _), chainClass_eq_of_relation K d hs hrel⟩
  | turn pre post a t =>
    simp only [List.filterMap_append, List.filterMap_cons, lowerItem, List.append_assoc,
      List.cons_append] at hs ⊢
    have hrel := CellRelation.rotate (d := d) (pre.filterMap lowerItem : CellList α γ)
      (post.filterMap lowerItem ++ O) a t
    exact ⟨hrel.isNodal hs (Units.ne_zero _), chainClass_eq_of_relation K d hs hrel⟩
  | flip pre post a b =>
    simp only [List.filterMap_append, List.filterMap_cons, lowerItem, List.append_assoc,
      List.cons_append] at hs ⊢
    have hrel := CellRelation.reverse (d := d) (pre.filterMap lowerItem : CellList α γ)
      (post.filterMap lowerItem ++ O) a b
    exact ⟨hrel.isNodal hs (Units.ne_zero _), chainClass_eq_of_relation K d hs hrel⟩
  | @trans g₁ g₂ g₃ k₁ k₂ h₁ _ ih₁ ih₂ =>
    obtain ⟨s₁, e₁⟩ := ih₁ hd hs
    obtain ⟨s₂, e₂⟩ := ih₂ (fun y hy hn => hd y (h₁.mem_of_lowerItem_none hy hn) hn) s₁
    refine ⟨s₂, ?_⟩
    rw [e₁, e₂, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    exact smul_smul (M := K) (α := SurfaceChains K d α γ) _ _ _

namespace CellList

variable {r r' : CellList β γ}

/-- The sign of a signed term moved to the other side of a reordering. -/
theorem smul_eq_smul_of_even {M : Type*} [AddCommGroup M] [Module K M] {a b k k' : ℤ} {x y : M}
    (he : Even (a + b + k + k')) (h : x = ((k'.negOnePow : ℤ) : K) • y) :
    ((a.negOnePow : ℤ) : K) • x = ((k.negOnePow : ℤ) : K) • ((b.negOnePow : ℤ) : K) • y := by
  rw [h, smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 3
  rw [Int.negOnePow_eq_iff]
  obtain ⟨j, hj⟩ := he
  exact ⟨j - k - b, by linear_combination hj⟩

variable (K d) in
/-- A reordering of the second cell multiplies the composite by its sign. -/
theorem glueSum_eq_smul_of_reorder {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal)
    (hr' : r'.IsNodal) (hO : inSlot r' = inSlot r)
    (hsame : ∀ c w g, insertAnnulus d (pairList ([] : CellList α β) r') c w g =
      insertAnnulus d (pairList ([] : CellList α β) r) c w g) {k : ℤ}
    (h₀ : ReorderRel d (joinOpen (pairList ([] : CellList α β) r)) k
      (joinOpen (pairList ([] : CellList α β) r'))) :
    glueSum K d l r = ((k.negOnePow : ℤ) : K) • glueSum K d l r' := by
  rw [glueSum_eq K d hl hr, glueSum_eq K d hl hr', hO]
  have hV : ∀ c, ∀ z ∈ pairWord l c, Even z.1 := fun c z hz => even_of_mem_pairWord hz
  have hn := List.nodup_finRange β.numClosed
  have key : List.Forall₂
      (fun t t' => ((t.1.negOnePow : ℤ) : K) • chainClass K d
          (t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ) =
        ((k.negOnePow : ℤ) : K) • ((t'.1.negOnePow : ℤ) : K) • chainClass K d
          (t'.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ))
      (glueRight d r (pairWord l) (List.finRange β.numClosed))
      (glueRight d r' (pairWord l) (List.finRange β.numClosed)) := by
    refine ((List.forall₂_and_left _ _).2 ⟨fun t ht => ht,
      glueRight_reorder hr hV hn hsame h₀⟩).imp fun t t' ⟨ht, k', hrel, he⟩ => ?_
    have hd : ∀ y ∈ t.2, lowerItem y = none → y.degree d = 0 := fun y hy hy0 => by
      have hout := forall_mem_glueRight d (P := fun y => ∀ o a, y ≠ .openOut (.inr o) a)
        (fun y f h o a e => by
          cases y <;> simp [CellItem.modifyWord] at e
          exact h o a (by simp [e]))
        (fun y hy o a e => by
          subst e
          obtain ⟨z, hz, hzy⟩ := List.mem_filterMap.1 hy
          simp only [pairList, List.map_nil, List.append_nil, List.mem_map] at hz
          obtain ⟨x, -, rfl⟩ := hz
          cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hzy)
        ht y hy
      have hann := (isRightState_of_mem_glueRight hr hV hn ht).annulusIndex_ne y hy
      cases y with
      | annulus c w => cases c with
        | inl c => simp [lowerItem] at hy0
        | inr c => exact absurd rfl (hann c)
      | openOut c a => cases c with
        | inl c => simp [lowerItem] at hy0
        | inr c => exact absurd rfl (hout c a)
      | closedIn c a => simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
      | openIn c a => simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
      | _ => simp [lowerItem] at hy0
    exact smul_eq_smul_of_even (K := K) (M := SurfaceChains K d α γ) he
      (hrel.chainClass_lower (K := K) _ hd
      (isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht))).2
  rw [signedSum_forall₂ (f := fun g : List (PairItem α β γ) => chainClass K d
      (g.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ))
    (g := fun g : List (PairItem α β γ) => chainClass K d
      (g.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ)) key]
  exact smul_comm (M := K) (N := K) (α := SurfaceChains K d α γ) _ _ _

variable (K d) in
/-- **A move of the items of the second cell** multiplies the composite by its sign. -/
theorem glueSum_eq_smul_of_move {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal)
    (hr' : r'.IsNodal) {k : ℤ} (h : ReorderRel d r k r') :
    glueSum K d l r = ((k.negOnePow : ℤ) : K) • glueSum K d l r' := by
  set up : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      PairItem α β γ := fun x =>
    (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl with hup
  have hpair : ∀ r : CellList β γ, pairList ([] : CellList α β) r = r.map up := fun r => by
    simp [pairList, hup]
  have hmove : ReorderRel d (r.map up) k (r'.map up) :=
    h.map up (Prod.map (2 * · + 1) id) (2 * · + 1) (fun x => by simp [hup]) (fun _ => rfl)
      fun _ _ => rfl
  have hslots : (CellItem.itemSlots (r.map up)).Nodup := by
    have e : CellItem.itemSlots (r.map up) = r.slots.map (2 * · + 1) := by
      rw [CellItem.itemSlots, slots, List.flatMap_map, List.map_flatMap, List.map_map,
        List.map_flatMap]
      exact List.flatMap_congr fun x _ => by
        cases x <;> simp [hup, CellItem.word, CellItem.mapSlots, CellItem.mapIndex]
    rw [e]
    exact hr.nodup_slots.map fun a b h => by simpa using h
  have hends : ((r.map up).flatMap CellItem.ends).Nodup := by
    have e : (r.map up).flatMap CellItem.ends = (r.flatMap CellItem.ends).map (2 * · + 1) := by
      rw [List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun x _ => by cases x <;> rfl
    rw [e]
    exact (hr.ends_perm.nodup_iff.2 hr.nodup_slots).map fun a b h => by simpa using h
  refine glueSum_eq_smul_of_reorder K d hl hr hr'
    (funext fun o => (lookup_eq_of_perm (h.filterMap_perm _ (fun _ => rfl) fun _ _ => rfl)
      hr.nodup_openInIndex o).symm)
    (fun c w g => ReorderRel.insertAnnulus_congr ?_ (fun u => ?_) (fun u => ?_) w g) ?_
  · rw [lookup_closedInIndex_pairList, lookup_closedInIndex_pairList,
      lookup_eq_of_perm (h.filterMap_perm _ (fun _ => rfl) fun _ _ => rfl)
        (hr.closedIn_perm.nodup_iff.2 (List.nodup_finRange _))]
  · rw [hpair, hpair]
    exact hmove.circleCorners_eq hslots hends u
  · rw [hpair, hpair]
    exact hmove.any_isStable_eq u
  · rw [joinOpen_pairList_nil_eq_map, joinOpen_pairList_nil_eq_map]
    refine (h.filter (fun y hy => ?_) (fun _ => rfl) fun _ _ => rfl).map up
      (Prod.map (2 * · + 1) id) (2 * · + 1) (fun x => by simp [hup]) (fun _ => rfl) fun _ _ => rfl
    cases y with
    | openIn c a => simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    | _ => simp [CellItem.openInIndex] at hy

variable (K d) in
/-- **Exchanging two items of the second cell.** -/
theorem glueSum_exchange {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {x y : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)}
    (hr : IsNodal (pre ++ x :: y :: post)) :
    glueSum K d l (pre ++ x :: y :: post) =
      (((x.degree d * y.degree d).negOnePow : ℤ) : K) • glueSum K d l (pre ++ y :: x :: post) :=
  glueSum_eq_smul_of_move K d hl hr
    (hr.of_perm ((List.Perm.swap y x post).append_left pre)) (.swap pre post x y)

variable (K d) in
/-- **Rotating a disc of the second cell.** -/
theorem glueSum_rotate {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {h : ℕ × Option L} {t : List (ℕ × Option L)}
    (hr : IsNodal (pre ++ .disc (h :: t) :: post)) :
    glueSum K d l (pre ++ .disc (h :: t) :: post) =
      ((CellItem.rotationSign (h :: t) : ℤ) : K) •
        glueSum K d l (pre ++ .disc (t ++ [h]) :: post) :=
  glueSum_eq_smul_of_move K d hl hr hr.rotate (.turn pre post h t)

variable (K d) in
/-- **Reversing an edge of the second cell.** -/
theorem glueSum_reverse {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {a b : ℕ} (hr : IsNodal (pre ++ .edge a b :: post)) :
    glueSum K d l (pre ++ .edge a b :: post) =
      ((d.negOnePow : ℤ) : K) • glueSum K d l (pre ++ .edge b a :: post) :=
  glueSum_eq_smul_of_move K d hl hr hr.reverse (.flip pre post a b)

end CellList

end ChainFactorization
