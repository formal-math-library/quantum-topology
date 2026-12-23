import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence
import Canon.Lemmas.ChainFactorization.CellularUnion.GlueRightUnion

/-!
# The interchange of gluing and disjoint union

Gluing two unions has the terms of the unions of the two composites, with the Koszul sign of
moving the second part of the cell in front past the first part of the cell behind.

## Main statements

* `ChainFactorization.CellList.glueTerms_union`: the terms of a composite of unions.
* `ChainFactorization.CellList.glueSum_disjointUnion`: the interchange law on chains.
-/

universe w u

namespace ChainFactorization

open CellItem

variable {L : Type u}

namespace CellList

variable {α β γ α' β' γ' : OpenClosedBoundary L}

/-- An item of a composite inside the composite of unions, on the first part. -/
abbrev compUnionLeft (α γ α' γ' : OpenClosedBoundary L) :
    CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) →
      CellItem L (Fin (γ.union γ').numClosed) (Fin (α.union α').numClosed)
        (Fin (α.union α').numOpen) (Fin (γ.union γ').numOpen) :=
  CellItem.transport quadLeft (Fin.castAdd γ'.numClosed) (Fin.castAdd α'.numClosed)
    (Fin.castAdd α'.numOpen) (Fin.castAdd γ'.numOpen)

/-- An item of a composite inside the composite of unions, on the second part. -/
abbrev compUnionRight (α γ α' γ' : OpenClosedBoundary L) :
    CellItem L (Fin γ'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen) (Fin γ'.numOpen) →
      CellItem L (Fin (γ.union γ').numClosed) (Fin (α.union α').numClosed)
        (Fin (α.union α').numOpen) (Fin (γ.union γ').numOpen) :=
  CellItem.transport quadRight (Fin.natAdd γ.numClosed) (Fin.natAdd α.numClosed)
    (Fin.natAdd α.numOpen) (Fin.natAdd γ.numOpen)

/-- Lowering the first part of a pair of unions. -/
theorem lowerItem_pairUnionLeft (y : PairItem α β γ) :
    lowerItem (pairUnionLeft α β γ α' β' γ' y) =
      (lowerItem y).map (compUnionLeft α γ α' γ') := by
  rcases y with l | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;> rfl

/-- Lowering the second part of a pair of unions. -/
theorem lowerItem_pairUnionRight (y : PairItem α' β' γ') :
    lowerItem (pairUnionRight α β γ α' β' γ' y) =
      (lowerItem y).map (compUnionRight α γ α' γ') := by
  rcases y with l | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;> rfl

/-- The slot of a glued open boundary of the first part. -/
theorem inSlot_union_left (r : CellList β γ) (r' : CellList β' γ') (o : Fin β.numOpen) :
    inSlot (r.disjointUnion r') (Fin.castAdd β'.numOpen o) = (inSlot r o).map (2 * ·) := by
  unfold inSlot
  erw [openInIndex_disjointUnion, List.lookup_append]
  refine (congrArg₂ Option.or (lookup_map_of_beq (f := Fin.castAdd β'.numOpen) (fun a b => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact (Fin.castAdd_injective _ _).eq_iff)
    (2 * ·) _ o) (List.lookup_eq_none_iff.2 fun q hq => ?_)).trans Option.or_none
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
  have hne : Fin.castAdd β'.numOpen o ≠ Fin.natAdd β.numOpen p.1 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  exact bne_iff_ne.2 hne

/-- The slot of a glued open boundary of the second part. -/
theorem inSlot_union_right (r : CellList β γ) (r' : CellList β' γ') (o : Fin β'.numOpen) :
    inSlot (r.disjointUnion r') (Fin.natAdd β.numOpen o) = (inSlot r' o).map (2 * · + 1) := by
  unfold inSlot
  erw [openInIndex_disjointUnion, List.lookup_append]
  refine (congrArg₂ Option.or (List.lookup_eq_none_iff.2 fun q hq => ?_)
    (lookup_map_of_beq (f := Fin.natAdd β.numOpen) (fun a b => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact (Fin.natAdd_injective _ _).eq_iff)
      (2 * · + 1) _ o)).trans Option.none_or
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
  have hne : Fin.natAdd β.numOpen o ≠ Fin.castAdd β'.numOpen p.1 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  exact bne_iff_ne.2 hne

/-- The items left of the first part of the first cell. -/
theorem glueLeftItem_leftItem (r : CellList β γ) (r' : CellList β' γ')
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    glueLeftItem (inSlot (r.disjointUnion r')) (leftItem α β α' β' x) =
      (glueLeftItem (inSlot r) x).map (compUnionLeft α γ α' γ') := by
  have h₀ : ∀ a, 2 * (2 * a) = quadLeft (2 * a) := fun a => by simp only [quadLeft]; omega
  have h₁ : ∀ a, quadLeft (2 * a) + 1 = quadLeft (2 * a + 1) := fun a => by
    simp only [quadLeft]; omega
  cases x <;> simp [glueLeftItem, leftItem, compUnionLeft, transport, inSlot_union_left,
    Function.comp_def, Option.map_map, h₀, h₁, Prod.map]

/-- The items left of the second part of the first cell. -/
theorem glueLeftItem_rightItem (r : CellList β γ) (r' : CellList β' γ')
    (x : CellItem L (Fin β'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen) (Fin β'.numOpen)) :
    glueLeftItem (inSlot (r.disjointUnion r')) (rightItem α β α' β' x) =
      (glueLeftItem (inSlot r') x).map (compUnionRight α γ α' γ') := by
  have h₀ : ∀ a, 2 * (2 * a + 1) = quadRight (2 * a) := fun a => by simp only [quadRight]; omega
  have h₁ : ∀ a, quadRight (2 * a) + 1 = quadRight (2 * a + 1) := fun a => by
    simp only [quadRight]; omega
  cases x <;> simp [glueLeftItem, rightItem, compUnionRight, transport, inSlot_union_right,
    Function.comp_def, Option.map_map, h₀, h₁, Prod.map]

/-- Taking out annuli in two rounds. -/
theorem leftExponent_append (d : ℤ) (cs₂ : List (Fin β.numClosed)) :
    ∀ (cs₁ : List (Fin β.numClosed)) (l : CellList α β),
      leftExponent d (cs₁ ++ cs₂) l = leftExponent d cs₁ l + leftExponent d cs₂ (leftRest cs₁ l)
  | [], l => by simp [leftExponent, leftRest]
  | c :: cs, l => by
    rw [List.cons_append, leftExponent, leftExponent, leftExponent_append d cs₂ cs, leftRest,
      leftRest, List.foldl_cons, add_assoc]

section Transport

variable {f : ℕ → ℕ} {fW : Fin β.numClosed → Fin β'.numClosed}
  {fCI : Fin α.numClosed → Fin α'.numClosed} {fOI : Fin α.numOpen → Fin α'.numOpen}
  {fOO : Fin β.numOpen → Fin β'.numOpen}

/-- The word of an annulus inside a larger cell. -/
theorem annulusWord_transport (hW : Function.Injective fW) {X Y : CellList α' β'}
    (hXY : ∀ y ∈ X ++ Y, ∀ c, y.annulusIndex ≠ some (fW c)) (l : CellList α β)
    (c : Fin β.numClosed) :
    annulusWord (X ++ (l.map (transport f fW fCI fOI fOO) ++ Y)) (fW c) =
      (annulusWord l c).map (Prod.map f id) := by
  have hnone : ∀ Z : CellList α' β', (∀ y ∈ Z, y ∈ X ++ Y) →
      Z.find? (fun x => x.annulusIndex == some (fW c)) = none := fun Z hZ =>
    List.find?_eq_none.2 fun y hy => by simpa using hXY y (hZ y hy) c
  have hpred : ((fun x => x.annulusIndex == some (fW c)) ∘ transport f fW fCI fOI fOO) =
      fun x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) =>
        x.annulusIndex == some c := funext fun x => by
    simp only [Function.comp_apply, annulusIndex_transport]
    cases x.annulusIndex with
    | none => rfl
    | some a => simp [hW.eq_iff]
  rw [annulusWord, annulusWord, List.find?_append, hnone X fun y hy => List.mem_append_left _ hy,
    Option.none_or, List.find?_append, hnone Y fun y hy => List.mem_append_right _ hy,
    Option.or_none, List.find?_map, hpred]
  cases l.find? fun x => x.annulusIndex == some c <;> simp [word_transport]

/-- Taking out the annuli of a part of a larger cell. -/
theorem leftExponent_transport (d : ℤ) (hW : Function.Injective fW) {X Y : CellList α' β'}
    (hXY : ∀ y ∈ X ++ Y, ∀ c, y.annulusIndex ≠ some (fW c)) :
    ∀ (cs : List (Fin β.numClosed)) (l : CellList α β), cs.Nodup →
      (l.filterMap CellItem.annulusIndex).Nodup →
      (∀ c ∈ cs, c ∈ l.filterMap CellItem.annulusIndex) →
      leftExponent d (cs.map fW) (X ++ (l.map (transport f fW fCI fOI fOO) ++ Y)) =
          leftExponent d cs l + markerCount (annulusWord l) cs * X.degree d ∧
        leftRest (cs.map fW) (X ++ (l.map (transport f fW fCI fOI fOO) ++ Y)) =
          X ++ ((leftRest cs l).map (transport f fW fCI fOI fOO) ++ Y) := by
  intro cs
  induction cs with
  | nil => simp [leftExponent, leftRest, markerCount]
  | cons c cs ih =>
    intro l hn hl hcs
    rw [List.nodup_cons] at hn
    obtain ⟨A, w, C, rfl, hw, hne, htake, hfilter⟩ :=
      exists_split_annulus hl (hcs c List.mem_cons_self)
    have hT : ∀ Z : CellList α β, (∀ y ∈ Z, y ∈ A ++ C) →
        ∀ y ∈ Z.map (transport f fW fCI fOI fOO),
          (y.annulusIndex != some (fW c)) = true := fun Z hZ y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [annulusIndex_transport]
      have := hne x (hZ x hx)
      cases h : x.annulusIndex with
      | none => rfl
      | some a => simpa [h, hW.eq_iff] using this
    have hP : ∀ y ∈ X ++ Y, (y.annulusIndex != some (fW c)) = true := fun y hy => by
      simpa using hXY y hy c
    have hann : ((transport f fW fCI fOI fOO (.annulus c w) :
        CellItem L (Fin β'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen)
          (Fin β'.numOpen)).annulusIndex != some (fW c)) = false := by
      simp [transport, CellItem.annulusIndex]
    have hann' : ¬ ((transport f fW fCI fOI fOO (.annulus c w) :
        CellItem L (Fin β'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen)
          (Fin β'.numOpen)).annulusIndex != some (fW c)) = true := by rw [hann]; simp
    have e₁ : (X ++ ((A ++ .annulus c w :: C).map (transport f fW fCI fOI fOO) ++ Y)).takeWhile
        (fun x => x.annulusIndex != some (fW c)) = X ++ A.map (transport f fW fCI fOI fOO) := by
      rw [List.map_append, List.map_cons, List.append_assoc, ← List.append_assoc,
        List.takeWhile_append_of_pos fun y hy => (List.mem_append.1 hy).elim
          (fun h => hP y (List.mem_append_left _ h))
          (hT A (fun z hz => List.mem_append_left _ hz) y),
        List.cons_append, List.takeWhile_cons_of_neg (by simp [hann]), List.append_nil]
    have e₂ : (X ++ ((A ++ .annulus c w :: C).map (transport f fW fCI fOI fOO) ++ Y)).filter
        (fun x => x.annulusIndex != some (fW c)) =
          X ++ ((A ++ C).map (transport f fW fCI fOI fOO) ++ Y) := by
      simp only [List.map_append, List.map_cons, List.filter_append,
        List.filter_cons_of_neg (p := fun x : CellItem L (Fin β'.numClosed) (Fin α'.numClosed)
          (Fin α'.numOpen) (Fin β'.numOpen) => x.annulusIndex != some (fW c)) hann',
        List.filter_eq_self.2 fun y hy => hP y (List.mem_append_left _ hy),
        List.filter_eq_self.2 fun y hy => hP y (List.mem_append_right _ hy),
        List.filter_eq_self.2 (hT A fun z hz => List.mem_append_left _ hz),
        List.filter_eq_self.2 (hT C fun z hz => List.mem_append_right _ hz)]
    have hl' : ((A ++ C : CellList α β).filterMap CellItem.annulusIndex).Nodup :=
      (((List.Sublist.refl A).append (List.sublist_cons_self _ C)).filterMap _).nodup hl
    have hcs' : ∀ c' ∈ cs, c' ∈ (A ++ C : CellList α β).filterMap CellItem.annulusIndex :=
      fun c' hc' => by
        have hcc : c' ≠ c := fun h => hn.1 (h ▸ hc')
        have h := hcs c' (List.mem_cons_of_mem _ hc')
        simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
          List.mem_append, List.mem_cons] at h ⊢
        exact h.imp id fun h => h.resolve_left hcc
    obtain ⟨h₁, h₂⟩ := ih (A ++ C) hn.2 hl' hcs'
    have hcount : markerCount (annulusWord (A ++ C : CellList α β)) cs =
        markerCount (annulusWord (A ++ .annulus c w :: C)) cs := by
      refine congrArg List.sum (List.map_congr_left fun c' hc' => ?_)
      rw [← hfilter, annulusWord_filter_ne _ fun h => hn.1 (by rwa [h] at hc')]
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, leftExponent, leftExponent, e₁, e₂, h₁,
        annulusWord_transport hW hXY, htake, hfilter, hcount, List.length_map]
      simp only [markerCount, List.map_cons, List.sum_cons, degree, List.map_append,
        List.sum_append, List.map_map, Function.comp_def, degree_transport]
      ring
    · rw [List.map_cons, leftRest, leftRest, List.foldl_cons, List.foldl_cons, e₂, hfilter]
      exact h₂

end Transport

/-- Taking out the annuli lowers the degree by their markers. -/
theorem degree_leftRest (d : ℤ) : ∀ (cs : List (Fin β.numClosed)) (l : CellList α β), cs.Nodup →
    (l.filterMap CellItem.annulusIndex).Nodup →
    (∀ c ∈ cs, c ∈ l.filterMap CellItem.annulusIndex) →
    (∀ c w, CellItem.annulus c w ∈ l → w ≠ []) →
    (leftRest cs l).degree d + markerCount (annulusWord l) cs = l.degree d ∧
      ∀ x ∈ leftRest cs l, x ∈ l ∧ ∀ c ∈ cs, x.annulusIndex ≠ some c
  | [], l, _, _, _, _ => by simp [leftRest, markerCount]
  | c :: cs, l, hn, hl, hcs, hne₀ => by
    rw [List.nodup_cons] at hn
    obtain ⟨A, w, C, rfl, hw, hne, htake, hfilter⟩ :=
      exists_split_annulus hl (hcs c List.mem_cons_self)
    have hcs' : ∀ c' ∈ cs, c' ∈ (A ++ C : CellList α β).filterMap CellItem.annulusIndex :=
      fun c' hc' => by
        have hcc : c' ≠ c := fun h => hn.1 (h ▸ hc')
        have h := hcs c' (List.mem_cons_of_mem _ hc')
        simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
          List.mem_append, List.mem_cons] at h ⊢
        exact h.imp id fun h => h.resolve_left hcc
    obtain ⟨h₁, h₂⟩ := degree_leftRest d cs (A ++ C) hn.2
      ((((List.Sublist.refl A).append (List.sublist_cons_self _ C)).filterMap _).nodup hl) hcs'
      fun c' w' h => hne₀ c' w' (by
        rcases List.mem_append.1 h with h | h <;> simp [h])
    have hcount : markerCount (annulusWord (A ++ C : CellList α β)) cs =
        markerCount (annulusWord (A ++ .annulus c w :: C)) cs := by
      refine congrArg List.sum (List.map_congr_left fun c' hc' => ?_)
      rw [← hfilter, annulusWord_filter_ne _ fun h => hn.1 (by rwa [h] at hc')]
    rw [leftRest, List.foldl_cons, hfilter, ← leftRest]
    refine ⟨?_, fun x hx => ⟨?_, List.forall_mem_cons.2 ⟨hne x (h₂ x hx).1, (h₂ x hx).2⟩⟩⟩
    · obtain ⟨n, hlen⟩ := Nat.exists_eq_succ_of_ne_zero
        (mt List.eq_nil_of_length_eq_zero (hne₀ c w (by simp)))
      rw [hcount] at h₁
      simp only [markerCount, List.map_cons, List.sum_cons, hw, hlen] at h₁ ⊢
      simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount, hlen] at h₁ ⊢
      linear_combination h₁
    · rcases List.mem_append.1 (h₂ x hx).1 with h | h <;> simp [h]

/-- **The degree left of the first cell**: its own less the markers of its annuli. -/
theorem degree_filterMap_glueLeftItem (d : ℤ) {l : CellList α β} (hl : l.IsNodal)
    {r : CellList β γ} (hr : r.IsNodal) :
    CellList.degree (l.filterMap (glueLeftItem (inSlot r)) : CellList α γ) d =
      l.degree d - markerCount (annulusWord l) (List.finRange β.numClosed) := by
  obtain ⟨h₁, h₂⟩ := degree_leftRest d (List.finRange β.numClosed) l (List.nodup_finRange _)
    (hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _))
    (fun c _ => hl.annulus_perm.mem_iff.2 (List.mem_finRange c)) hl.annulus_ne_nil
  rw [← lowerItem_leftRest (List.finRange β.numClosed) l (inSlot r), List.filterMap_map, ← h₁,
    add_sub_cancel_right]
  generalize leftRest (List.finRange β.numClosed) l = Z at h₂
  induction Z with
  | nil => rfl
  | cons x Z ih =>
    have hx := (h₂ x List.mem_cons_self).2
    obtain ⟨y, hy, hd⟩ : ∃ y, glueLeftItem (γ := γ) (inSlot r) x = some y ∧
        y.degree d = x.degree d := by
      cases x with
      | annulus c w => exact absurd rfl (hx c (List.mem_finRange c))
      | openOut o b =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hr.isSome_inSlot o)
        exact ⟨_, by rw [glueLeftItem, ha]; rfl, rfl⟩
      | disc w => exact ⟨_, rfl, by simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]⟩
      | _ => exact ⟨_, rfl, rfl⟩
    rw [List.filterMap_cons_some (b := y)
      (by rw [Function.comp_apply, lowerItem_pairLeftItem]; exact hy)]
    simp only [degree, List.map_cons, List.sum_cons, hd] at ih ⊢
    rw [ih fun z hz => h₂ z (List.mem_cons_of_mem _ hz)]

/-- **The degree of the lowered side of the second cell.** -/
theorem degree_lowerItem_of_mem_glueRight (d : ℤ) {r : CellList β γ} (hr : r.IsNodal)
    (l : CellList α β) {t : ℤ × List (PairItem α β γ)}
    (ht : t ∈ glueRight d r (pairWord l) (List.finRange β.numClosed)) :
    CellList.degree (t.2.filterMap lowerItem : CellList α γ) d =
      r.degree d + markerCount (annulusWord l) (List.finRange β.numClosed) := by
  have hV := fun c z (hz : z ∈ pairWord l c) => even_of_mem_pairWord hz
  have h := degree_of_mem_glueRight d hr hV (List.nodup_finRange _) ht
  have hc : markerCount (pairWord l) (List.finRange β.numClosed) =
      markerCount (annulusWord l) (List.finRange β.numClosed) := by
    simp [markerCount, pairWord]
  rw [← hc, ← h]
  have hout := forall_mem_glueRight d (P := fun y => y.annulusIndex.bind Sum.getRight? = none ∧
      (y.openOutIndex.map Prod.fst).bind Sum.getRight? = none)
    (fun y f hy => by cases y <;> exact hy) (fun y hy => by
      obtain ⟨z, hz, hzy⟩ := List.mem_filterMap.1 hy
      simp only [pairList, List.map_nil, List.append_nil, List.mem_map] at hz
      obtain ⟨x, -, rfl⟩ := hz
      cases x <;> simp [mapSlots, mapIndex] at hzy <;> subst hzy <;>
        simp [CellItem.annulusIndex, CellItem.openOutIndex]) ht
  generalize t.2 = g at hout
  induction g with
  | nil => rfl
  | cons x g ih =>
    have hx := hout x List.mem_cons_self
    simp only [degree, itemsDegree] at ih ⊢
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    rcases x with l | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;>
      simp [lowerItem, CellItem.annulusIndex, CellItem.openOutIndex,
        ih fun y hy => hout y (List.mem_cons_of_mem _ hy), CellItem.degree, CellItem.cellDim,
        CellItem.detCount] at hx ⊢

/-- **The terms of a composite of unions.** -/
theorem glueTerms_union (d : ℤ) {l : CellList α β} (hl : l.IsNodal) {r : CellList β γ}
    (hr : r.IsNodal) {l' : CellList α' β'} (hl' : l'.IsNodal) {r' : CellList β' γ'}
    (hr' : r'.IsNodal) :
    glueTerms d (l.disjointUnion l') (r.disjointUnion r') =
      (glueRight d r (pairWord l) (List.finRange β.numClosed)).flatMap fun t =>
        (glueRight d r' (pairWord l') (List.finRange β'.numClosed)).map fun t' =>
          (t.1 + t'.1 + markerCount (annulusWord l) (List.finRange β.numClosed) * r'.degree d +
              markerCount (annulusWord l') (List.finRange β'.numClosed) * (2 * itemsDegree d t.2) +
            (leftExponent d (List.finRange β.numClosed) l +
              leftExponent d (List.finRange β'.numClosed) l' +
              markerCount (annulusWord l') (List.finRange β'.numClosed) *
                (l.degree d - markerCount (annulusWord l) (List.finRange β.numClosed))),
            (t.2.filterMap lowerItem).map (compUnionLeft α γ α' γ') ++
              (t'.2.filterMap lowerItem).map (compUnionRight α γ α' γ') ++
              ((l.filterMap (glueLeftItem (inSlot r))).map (compUnionLeft α γ α' γ') ++
                (l'.filterMap (glueLeftItem (inSlot r'))).map (compUnionRight α γ α' γ'))) := by
  have hxr : ∀ y ∈ (([] : CellList (α.union α') (β.union β')) ++
      l'.map (rightItem α β α' β')), ∀ c, y.annulusIndex ≠ some (Fin.castAdd β'.numClosed c) := by
    intro y hy c
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    erw [annulusIndex_transport]
    intro h
    obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 h
    have := congrArg Fin.val ha
    simp at this
    omega
  have hxl : ∀ y ∈ ((leftRest (List.finRange β.numClosed) l).map (leftItem α β α' β') ++
      ([] : CellList (α.union α') (β.union β'))),
      ∀ c, y.annulusIndex ≠ some (Fin.natAdd β.numClosed c) := by
    intro y hy c
    rw [List.append_nil] at hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    erw [annulusIndex_transport]
    intro h
    obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 h
    have := congrArg Fin.val ha
    simp at this
    omega
  have hn : ∀ {α β : OpenClosedBoundary L} {l : CellList α β}, l.IsNodal →
      (l.filterMap CellItem.annulusIndex).Nodup ∧
        ∀ c ∈ List.finRange β.numClosed, c ∈ l.filterMap CellItem.annulusIndex :=
    fun {α β l} hl => ⟨hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _),
      fun c _ => hl.annulus_perm.mem_iff.2 (List.mem_finRange c)⟩
  obtain ⟨eL, rL⟩ := leftExponent_transport (f := (2 * ·)) (fCI := Fin.castAdd α'.numClosed)
    (fOI := Fin.castAdd α'.numOpen) (fOO := Fin.castAdd β'.numOpen) d
    (Fin.castAdd_injective _ _) hxr (List.finRange β.numClosed) l (List.nodup_finRange _)
    (hn hl).1 (hn hl).2
  obtain ⟨eR, -⟩ := leftExponent_transport (f := (2 * · + 1)) (fCI := Fin.natAdd α.numClosed)
    (fOI := Fin.natAdd α.numOpen) (fOO := Fin.natAdd β.numOpen) d
    (Fin.natAdd_injective _ _) hxl (List.finRange β'.numClosed) l' (List.nodup_finRange _)
    (hn hl').1 (hn hl').2
  simp only [List.nil_append, List.append_nil] at eL rL eR
  have hexp : leftExponent d (List.finRange (β.union β').numClosed) (l.disjointUnion l') =
      leftExponent d (List.finRange β.numClosed) l +
        leftExponent d (List.finRange β'.numClosed) l' +
        markerCount (annulusWord l') (List.finRange β'.numClosed) *
          (l.degree d - markerCount (annulusWord l) (List.finRange β.numClosed)) := by
    rw [disjointUnion_eq, show List.finRange (β.union β').numClosed =
      _ from finRange_add β.numClosed β'.numClosed]
    erw [leftExponent_append, eL, rL, eR]
    have h := (degree_leftRest d (List.finRange β.numClosed) l (List.nodup_finRange _)
      (hn hl).1 (hn hl).2 hl.annulus_ne_nil).1
    have hd : CellList.degree ((leftRest (List.finRange β.numClosed) l).map
        (leftItem α β α' β')) d = (leftRest (List.finRange β.numClosed) l).degree d := by
      simp [degree, Function.comp_def, degree_leftItem]
    have hz : CellList.degree ([] : CellList (α.union α') (β.union β')) d = 0 := rfl
    rw [hd, hz]
    linear_combination markerCount (annulusWord l') (List.finRange β'.numClosed) * h
  have hWl : ∀ c, pairWord (l.disjointUnion l') (Fin.castAdd β'.numClosed c) =
      (pairWord l c).map (Prod.map quadLeft id) := fun c => by
    have h := annulusWord_transport (f := (2 * ·)) (fCI := Fin.castAdd α'.numClosed)
      (fOI := Fin.castAdd α'.numOpen) (fOO := Fin.castAdd β'.numOpen)
      (Fin.castAdd_injective _ _) hxr l c
    simp only [List.nil_append] at h
    rw [disjointUnion_eq]
    refine (congrArg (List.map (Prod.map (2 * ·) id)) h).trans ?_
    rw [pairWord, List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => Prod.ext ?_ rfl
    simp [quadLeft]
    omega
  have hWr : ∀ c, pairWord (l.disjointUnion l') (Fin.natAdd β.numClosed c) =
      (pairWord l' c).map (Prod.map quadRight id) := fun c => by
    have hxl' : ∀ y ∈ (l.map (leftItem α β α' β') ++
        ([] : CellList (α.union α') (β.union β'))),
        ∀ c, y.annulusIndex ≠ some (Fin.natAdd β.numClosed c) := by
      intro y hy c
      rw [List.append_nil] at hy
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      erw [annulusIndex_transport]
      intro h
      obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 h
      have := congrArg Fin.val ha
      simp at this
      omega
    have h := annulusWord_transport (f := (2 * · + 1)) (fCI := Fin.natAdd α.numClosed)
      (fOI := Fin.natAdd α.numOpen) (fOO := Fin.natAdd β.numOpen)
      (Fin.natAdd_injective _ _) hxl' l' c
    simp only [List.append_nil] at h
    rw [disjointUnion_eq]
    refine (congrArg (List.map (Prod.map (2 * ·) id)) h).trans ?_
    rw [pairWord, List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => Prod.ext ?_ rfl
    simp [quadRight]
    omega
  rw [glueTerms_eq d (hl.disjointUnion hl') (r := r.disjointUnion r') (hr := hr.disjointUnion hr'),
    glueRight_union d hr hr' (fun c z hz => even_of_mem_pairWord hz)
      (fun c z hz => even_of_mem_pairWord hz) hWl hWr, hexp, List.map_flatMap]
  refine List.flatMap_congr fun t _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun t' _ => Prod.ext ?_ ?_
  · simp [markerCount, pairWord]
  · simp only [Function.comp_apply, List.filterMap_append, List.filterMap_map]
    rw [disjointUnion_eq l l']
    erw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    simp only [Function.comp_def, lowerItem_pairUnionLeft, lowerItem_pairUnionRight,
      glueLeftItem_leftItem, glueLeftItem_rightItem, List.map_filterMap]

variable {K : Type w} [CommRing K] {d : ℤ}

/-- Exchanging two blocks in the middle of a list. -/
theorem chainClass_append_comm_middle (pre A B post : CellList α β) :
    chainClass K d (pre ++ A ++ (B ++ post)) =
      (((A.degree d * B.degree d).negOnePow : ℤ) : K) •
        chainClass K d (pre ++ B ++ (A ++ post)) := by
  rw [List.append_assoc pre A, chainClass_append_comm pre A (B ++ post),
    List.append_assoc B post A, ← List.append_assoc pre B,
    chainClass_append_comm (pre ++ B) post A, chains_smul_smul]
  congr 1
  rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
    Int.negOnePow_eq_iff _ (A.degree d * B.degree d) |>.2]
  refine ⟨A.degree d * post.degree d, ?_⟩
  simp [degree]
  ring

/-- A double sum of signed terms. -/
theorem signedSum_flatMap_map {M Y Z Z' : Type*} [AddCommGroup M] [Module K M] (g : Y → M)
    (k : ℤ) (h : Z → Z' → M) (us : List (ℤ × Z')) (F : ℤ × Z → ℤ × Z' → ℤ × Y) :
    ∀ ts : List (ℤ × Z), (∀ t ∈ ts, ∀ u ∈ us, (((F t u).1.negOnePow : ℤ) : K) • g (F t u).2 =
        (((k + t.1 + u.1).negOnePow : ℤ) : K) • h t.2 u.2) →
      signedSum K g (ts.flatMap fun t => us.map (F t)) =
        ((k.negOnePow : ℤ) : K) • signedSum K (fun z => signedSum K (h z) us) ts
  | [], _ => by simp
  | t :: ts, hF => by
    rw [List.flatMap_cons, signedSum_append, signedSum_cons,
      signedSum_flatMap_map g k h us F ts fun t ht => hF t (List.mem_cons_of_mem _ ht), smul_add]
    refine congrArg (· + _) ?_
    have : ∀ vs, (∀ u ∈ vs, u ∈ us) → signedSum K g (vs.map (F t)) =
        ((k.negOnePow : ℤ) : K) • ((t.1.negOnePow : ℤ) : K) • signedSum K (h t.2) vs := by
      intro vs hvs
      induction vs with
      | nil => simp
      | cons u vs ih =>
        rw [List.map_cons, signedSum_cons, signedSum_cons, smul_add, smul_add,
          ih fun u hu => hvs u (List.mem_cons_of_mem _ hu),
          hF t List.mem_cons_self u (hvs u List.mem_cons_self)]
        simp only [Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul]
    exact this us fun u hu => hu

/-- Shifting all exponents multiplies a sum by a sign. -/
theorem signedSum_map_shift {M Y Z : Type*} [AddCommGroup M] [Module K M] (g : Y → M) (n : ℤ)
    (φ : Z → Y) (ts : List (ℤ × Z)) :
    signedSum K g (ts.map fun t => (t.1 + n, φ t.2)) =
      ((n.negOnePow : ℤ) : K) • signedSum K (fun z => g (φ z)) ts := by
  rw [show (fun t : ℤ × Z => (t.1 + n, φ t.2)) = fun t => (n + t.1, φ t.2) from
    funext fun t => Prod.ext (add_comm t.1 n) rfl]
  exact signedSum_map_add g n φ ts

/-- A sum of scaled terms is the scaled sum. -/
theorem signedSum_smul {M Z : Type*} [AddCommGroup M] [Module K M] (c : K) (g : Z → M) :
    ∀ ts : List (ℤ × Z), signedSum K (fun z => c • g z) ts = c • signedSum K g ts
  | [] => by simp
  | t :: ts => by
    rw [signedSum_cons, signedSum_cons, signedSum_smul c g ts, smul_add, smul_comm]

/-- The permutation of slots exchanging the two lowest bits. -/
theorem exists_perm_bits : ∃ σ : Equiv.Perm ℕ,
    (∀ a, σ (2 * a) = quadLeft a) ∧ ∀ a, σ (2 * a + 1) = quadRight a :=
  ⟨{ toFun := fun n => 4 * (n / 4) + 2 * (n % 2) + n / 2 % 2
     invFun := fun n => 4 * (n / 4) + 2 * (n % 2) + n / 2 % 2
     left_inv := fun n => by
      obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 4 ∧ n = 4 * q + k := ⟨n / 4, n % 4, by omega, by omega⟩
      rcases k with _ | _ | _ | _ | k <;> dsimp only <;> omega
     right_inv := fun n => by
      obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 4 ∧ n = 4 * q + k := ⟨n / 4, n % 4, by omega, by omega⟩
      rcases k with _ | _ | _ | _ | k <;> dsimp only <;> omega },
   fun a => by simp only [Equiv.coe_fn_mk, quadLeft]; omega,
   fun a => by simp only [Equiv.coe_fn_mk, quadRight]; omega⟩

/-- **The interchange law**: gluing two unions gives the union of the composites, with the Koszul
sign. -/
theorem glueSum_disjointUnion {l : CellList α β} {r : CellList β γ} {l' : CellList α' β'}
    {r' : CellList β' γ'} (hl : l.IsNodal) (hr : r.IsNodal) (hl' : l'.IsNodal)
    (hr' : r'.IsNodal) :
    glueSum K d (l.disjointUnion l') (r.disjointUnion r') =
      (((l.degree d * r'.degree d).negOnePow : ℤ) : K) •
        unionChains K d α γ α' γ' (glueSum K d l r) (glueSum K d l' r') := by
  have hU : unionChains K d α γ α' γ' (glueSum K d l r) (glueSum K d l' r') =
      signedSum K (fun z => signedSum K (fun z' => chainClass K d (z.disjointUnion z'))
        (glueTerms d l' r')) (glueTerms d l r) := by
    rw [glueSum, glueSum, ← LinearMap.flip_apply, map_signedSum]
    refine congrArg List.sum (List.map_congr_left fun t _ => congrArg _ ?_)
    rw [Function.comp_apply, LinearMap.flip_apply, map_signedSum]
    exact congrArg List.sum (List.map_congr_left fun u _ =>
      congrArg _ (unionChains_chainClass _ _))
  rw [hU, glueSum, glueTerms_union d hl hr hl' hr', glueTerms_eq d hl (hr := hr),
    glueTerms_eq d hl' (hr := hr')]
  obtain ⟨σ, σe, σo⟩ := exists_perm_bits
  set P := markerCount (annulusWord l) (List.finRange β.numClosed)
  set P' := markerCount (annulusWord l') (List.finRange β'.numClosed)
  set eL := leftExponent d (List.finRange β.numClosed) l
  set eR := leftExponent d (List.finRange β'.numClosed) l'
  set B := l.filterMap (glueLeftItem (inSlot r))
  set B' := l'.filterMap (glueLeftItem (inSlot r'))
  rw [signedSum_flatMap_map (K := K) (k := l.degree d * r'.degree d + eL + eR) (chainClass K d)
    (fun (A : List (PairItem α β γ)) (A' : List (PairItem α' β' γ')) =>
      chainClass K d (CellList.disjointUnion (A.filterMap lowerItem ++ B : CellList α γ)
        (A'.filterMap lowerItem ++ B')))]
  · simp only [signedSum_map_shift (φ := fun A : List (PairItem α β γ) =>
        (A.filterMap lowerItem ++ B : CellList α γ)),
      signedSum_map_shift (φ := fun A : List (PairItem α' β' γ') =>
        (A.filterMap lowerItem ++ B' : CellList α' γ')), signedSum_smul, chains_smul_smul]
    congr 1
    simp only [Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    ring
  · intro t ht t' ht'
    have hA' := degree_lowerItem_of_mem_glueRight d hr' l' ht'
    have hB := degree_filterMap_glueLeftItem d hl (γ := γ) hr
    simp only
    rw [chainClass_append_comm_middle, chains_smul_smul]
    have hlist : ((t.2.filterMap lowerItem).map (compUnionLeft α γ α' γ') ++
          B.map (compUnionLeft α γ α' γ') ++
        ((t'.2.filterMap lowerItem).map (compUnionRight α γ α' γ') ++
          B'.map (compUnionRight α γ α' γ')) : CellList (α.union α') (γ.union γ')) =
        (CellList.disjointUnion (t.2.filterMap lowerItem ++ B : CellList α γ)
          (t'.2.filterMap lowerItem ++ B')).map (mapSlots σ) := by
      have e₁ : ∀ x, mapSlots σ (leftItem α γ α' γ' x) = compUnionLeft α γ α' γ' x := fun x => by
        erw [mapSlots_transport]
        exact transport_congr σe (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x
      have e₂ : ∀ x, mapSlots σ (rightItem α γ α' γ' x) = compUnionRight α γ α' γ' x := fun x => by
        erw [mapSlots_transport]
        exact transport_congr σo (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x
      simp only [disjointUnion_eq, List.map_append, List.map_map, Function.comp_def, e₁, e₂,
        List.append_assoc]
    rw [hlist, chainClass_map_mapSlots]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun u : ℤˣ => ((u : ℤ) : K)) ((Int.negOnePow_eq_iff _ _).2 ?_)
    have hmap : ∀ {X : List (CellItem L (Fin γ'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen)
        (Fin γ'.numOpen))}, CellList.degree (X.map (compUnionRight α γ α' γ')) d =
          CellList.degree (X : CellList α' γ') d := fun {X} => by
      simp only [degree, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun x _ => degree_transport _ _ _ _ _ x d)
    have hmap' : ∀ {X : List (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin γ.numOpen))}, CellList.degree (X.map (compUnionLeft α γ α' γ')) d =
          CellList.degree (X : CellList α γ) d := fun {X} => by
      simp only [degree, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun x _ => degree_transport _ _ _ _ _ x d)
    rw [hmap, hmap', hA', hB]
    exact ⟨P' * itemsDegree d t.2 + P' * (l.degree d - P), by ring⟩

end CellList

end ChainFactorization
