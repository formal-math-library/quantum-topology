/-
Gluing with a relabelling behind.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling

/-!
# Composing with a relabelling on the right renames the outgoing boundaries

In the composite of a cell with a relabelling each thin annulus takes over the word of the
annulus glued to it and each thin strip is absorbed.  The markers that an annulus loses on the
way in are those it loses on the way back to its place, so no sign remains and the composite is
the cell itself with its outgoing boundaries renamed.

* `ChainFactorization.CellList.foldl_rightStep_bare_circles`: the side of the relabelling.
* `ChainFactorization.CellList.cellClass_placeAnnuli`: annuli go back to their places.
* `ChainFactorization.CellList.glueSum_relabelling_right_of_equiv`: the composite.
* `ChainFactorization.CellList.glueSum_relabelling_iso_right`: along an identification.
* `ChainFactorization.CellList.glueSum_relabelling_right`: the identity law.
-/

universe w u

namespace ChainFactorization.CellList

open CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L} {m : ℤ}

/-- On the side of the second cell, circles that run only along annuli with one slot hand the
words of the glued annuli over to these, with an even exponent. -/
theorem foldl_rightStep_bare_circles (r : CellList β γ) (fC : Fin β.numClosed → Fin γ.numClosed)
    (slotIn : Fin β.numClosed → ℕ)
    (hs : ∀ c, ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) =
      some (slotIn c))
    (hcorners : ∀ c, circleCorners (pairList ([] : CellList α β) r) (slotIn c) = [slotIn c])
    (hroom : ∀ c, ((pairList ([] : CellList α β) r).any fun y =>
      y.isStable && y.word.any fun z => z.1 = slotIn c) = true)
    (V : Fin β.numClosed → List (ℕ × Option L)) (hV : ∀ c, V c ≠ [])
    (hVs : ∀ c c', slotIn c ∉ (V c').map Prod.fst) (hinj : Function.Injective slotIn)
    (cs : List (Fin β.numClosed)) : cs.Nodup →
    ∀ (pre : List (PairItem α β γ)) (e : ℤ),
      (∀ x ∈ pre, ∀ c ∈ cs, slotIn c ∉ x.word.map Prod.fst ∧
        x.closedInIndex.map Prod.fst ≠ some (.inr c)) →
      ∃ e' : ℤ, e'.negOnePow = e.negOnePow ∧
        cs.foldl (fun ts c => ts.flatMap (rightStep d r V c))
            [(e, pre ++ cs.flatMap fun c =>
              [annulus (.inl (fC c)) [(slotIn c, none)], closedIn (.inr c) (slotIn c)])] =
          [(e', pre ++ cs.map fun c => annulus (.inl (fC c)) (V c))] := by
  induction cs with
  | nil => exact fun _ pre e _ => ⟨e, rfl, rfl⟩
  | cons c cs ih =>
    intro hn pre e hpre
    obtain ⟨hc, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨first, rest, hVc⟩ := List.exists_cons_of_ne_nil (hV c)
    set P : List (PairItem α β γ) := cs.flatMap fun c =>
      [annulus (.inl (fC c)) [(slotIn c, none)], closedIn (.inr c) (slotIn c)] with hP
    have hne : ∀ c' ∈ cs, c' ≠ c := fun c' hc' e => hc (e ▸ hc')
    have hins := insertAnnulus_bare_circle d (pairList ([] : CellList α β) r) c (.inl (fC c))
      pre (closedIn (.inr c) (slotIn c) :: P) (slotIn c) none first rest (hs c) (hcorners c)
      (hroom c) (by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact (hpre x hx c List.mem_cons_self).1
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [word]
        obtain ⟨c', hc', hxc⟩ := List.mem_flatMap.1 hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
        rcases hxc with rfl | rfl
        · simpa [word] using fun e => hne c' hc' (hinj e).symm
        · simp [word])
      (fun h => hVs c c (hVc ▸ List.mem_cons_of_mem _ h))
    have hkeep : ∀ x ∈ pre ++ annulus (.inl (fC c)) (first :: rest) :: P,
        ((x : PairItem α β γ).closedInIndex.map Prod.fst != some (.inr c)) = true := by
      intro x hx
      rw [bne_some_inr]
      rcases List.mem_append.1 hx with hx | hx
      · exact (hpre x hx c List.mem_cons_self).2
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [closedInIndex]
      obtain ⟨c', hc', hxc⟩ := List.mem_flatMap.1 hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
      rcases hxc with rfl | rfl
      · simp [closedInIndex]
      · simpa [closedInIndex] using hne c' hc'
    have hfil : ((pre ++ annulus (.inl (fC c)) (first :: rest) ::
        closedIn (.inr c) (slotIn c) :: P).filter fun x =>
          (x.closedInIndex.map Prod.fst) != some (.inr c)) =
        pre ++ annulus (.inl (fC c)) (first :: rest) :: P := by
      have hdrop : ((closedIn (.inr c) (slotIn c) : PairItem α β γ).closedInIndex.map Prod.fst !=
          some (.inr c)) = false := (bne_some_inr_false _ _).2 (by simp [closedInIndex])
      rw [List.filter_append, List.filter_cons, List.filter_cons, hdrop,
        List.filter_eq_self.2 fun x hx => hkeep x (List.mem_append_left _ hx),
        List.filter_eq_self.2 fun x hx =>
          hkeep x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))]
      rw [if_pos (hkeep _ (List.mem_append_right _ List.mem_cons_self)), if_neg (by simp)]
    rw [List.foldl_cons, List.flatMap_singleton, List.flatMap_cons, List.cons_append,
      List.singleton_append, rightStep, hVc, ← hP, hins, hfil]
    simp only [List.map_cons, List.map_nil]
    obtain ⟨e', he', h⟩ := ih hn (pre ++ [annulus (.inl (fC c)) (first :: rest)])
      (e + (((first :: rest).length - 1 : ℕ) : ℤ) *
          (itemsDegree d (pre ++ annulus (.inl (fC c)) [(slotIn c, none)] ::
            closedIn (.inr c) (slotIn c) :: P) + 1) +
        ((rest.length : ℤ) * itemsDegree d pre + rest.length))
      (by
        intro x hx c' hc'
        rcases List.mem_append.1 hx with hx | hx
        · exact hpre x hx c' (List.mem_cons_of_mem _ hc')
        · obtain rfl := List.mem_singleton.1 hx
          exact ⟨by simpa [word, hVc] using hVs c' c, by simp [closedInIndex]⟩)
    refine ⟨e', he'.trans ?_, ?_⟩
    · have hz : itemsDegree d (closedIn (.inr c) (slotIn c) :: P) = 0 := by
        simp only [hP]
        clear * -
        induction cs with
        | nil => simp [itemsDegree, CellItem.degree, cellDim, detCount]
        | cons c cs ih =>
          simp [itemsDegree, CellItem.degree, cellDim, detCount] at ih ⊢
          exact ih
      have hsum : itemsDegree d (pre ++ annulus (.inl (fC c)) [(slotIn c, none)] ::
          closedIn (.inr c) (slotIn c) :: P) = itemsDegree d pre := by
        simp only [itemsDegree, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at hz ⊢
        rw [hz]
        simp [CellItem.degree, cellDim, detCount]
      rw [hsum, List.length_cons, Nat.add_sub_cancel, Int.negOnePow_eq_iff]
      exact ⟨(rest.length : ℤ) * (itemsDegree d pre + 1), by ring⟩
    · simp only [List.append_assoc, List.singleton_append] at h ⊢
      rw [h, hVc]

/-- An item of the first cell in the composite with a relabelling, annuli kept. -/
def keepAnnulusItem (fC : Fin β.numClosed → Fin γ.numClosed) (s : Fin β.numOpen → Option ℕ) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | .annulus c w => some (.annulus (fC c) (w.map (Prod.map (2 * ·) id)))
  | x => glueLeftItem s x

/-- The items that stay keep their degrees. -/
theorem itemsDegree_keepAnnulusItem (fC : Fin β.numClosed → Fin γ.numClosed)
    {s : Fin β.numOpen → Option ℕ} (hs : ∀ o, (s o).isSome) (l : CellList α β) :
    itemsDegree d (l.filterMap (keepAnnulusItem fC s)) = l.degree d := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [itemsDegree, CellList.degree] at ih ⊢
    have hx : ∃ y, keepAnnulusItem fC s x = some y ∧ y.degree d = x.degree d := by
      cases x with
      | openOut o b =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs o)
        exact ⟨.edge (2 * a + 1) (2 * b), by simp [keepAnnulusItem, glueLeftItem, ha],
          by simp [CellItem.degree, cellDim, detCount]⟩
      | _ => exact ⟨_, rfl, by simp [CellItem.degree, cellDim, detCount]⟩
    obtain ⟨y, hy, hd⟩ := hx
    rw [List.filterMap_cons_some hy, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih, hd]

/-- Annuli standing in front go back to their places, with the exponent of taking them out. -/
theorem cellClass_placeAnnuli (fC : Fin β.numClosed → Fin γ.numClosed)
    {s : Fin β.numOpen → Option ℕ} (hs : ∀ o, (s o).isSome) (cs : List (Fin β.numClosed)) :
    cs.Nodup → ∀ (l : CellList α β) (pre : CellList α γ),
      (l.filterMap annulusIndex).Perm cs → (∀ c w, annulus c w ∈ l → w ≠ []) →
      let first : CellList α γ := pre ++ (cs.map fun c => annulus (fC c) (pairWord l c)) ++
        l.filterMap (glueLeftItem s)
      let placed : CellList α γ := pre ++ l.filterMap (keepAnnulusItem fC s)
      first.IsNodal ∧ first.degree d = m →
        (placed.IsNodal ∧ placed.degree d = m) ∧
          cellClass K d m first =
            (((leftExponent d cs l).negOnePow : ℤ) : K) • cellClass K d m placed := by
  induction cs with
  | nil =>
    intro _ l pre hp _ first placed h
    have heq : first = placed := by
      simp only [first, placed, List.map_nil, List.append_nil]
      refine congrArg (pre ++ ·) (List.filterMap_congr fun x hx => ?_)
      cases x with
      | annulus c w =>
        have := hp.subset (List.mem_filterMap.2 ⟨_, hx, rfl⟩ : c ∈ _)
        simp at this
      | _ => rfl
    rw [← heq]
    exact ⟨h, by simp [leftExponent]⟩
  | cons c cs ih =>
    intro hn l pre hp hne first placed h
    obtain ⟨hc, hn⟩ := List.nodup_cons.1 hn
    have hnd : (l.filterMap annulusIndex).Nodup :=
      hp.nodup_iff.2 (List.nodup_cons.2 ⟨hc, hn⟩)
    obtain ⟨A, w, C, rfl, hw, hAC, htake, hfilter⟩ :=
      exists_split_annulus hnd (hp.mem_iff.2 List.mem_cons_self)
    have hp' : ((A ++ C).filterMap annulusIndex).Perm cs := by
      refine List.Perm.cons_inv (a := c) (List.Perm.trans ?_ hp)
      rw [List.filterMap_append, List.filterMap_append,
        List.filterMap_cons_some (f := annulusIndex) (b := c) rfl]
      exact List.perm_middle.symm
    have hwd : ∀ c' ∈ cs, pairWord (A ++ .annulus c w :: C : CellList α β) c' =
        pairWord (A ++ C) c' := fun c' hc' => by
      rw [pairWord, pairWord, ← hfilter, annulusWord_filter_ne _ fun e => hc (by rwa [← e])]
    have hlow : (A ++ .annulus c w :: C : CellList α β).filterMap (glueLeftItem (γ := γ) s) =
        (A ++ C).filterMap (glueLeftItem s) := by
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons_none rfl]
    have hfirst : first = (pre ++ [annulus (fC c) (w.map (Prod.map (2 * ·) id))]) ++
        (cs.map fun c' => annulus (fC c') (pairWord (A ++ C) c')) ++
          (A ++ C).filterMap (glueLeftItem s) := by
      simp only [first, hlow, List.map_cons, List.append_assoc,
        List.cons_append, pairWord, hw]
      refine congrArg (fun t => pre ++ _ :: (t ++ _)) (List.map_congr_left fun c' hc' => ?_)
      exact congrArg _ (hwd c' hc')
    obtain ⟨h₁, e₁⟩ := ih hn (A ++ C) (pre ++ [annulus (fC c) (w.map (Prod.map (2 * ·) id))]) hp'
      (fun c' w' hm => hne c' w' (by simp at hm ⊢; tauto)) (hfirst ▸ h)
    obtain ⟨h₂, e₂⟩ := cellClass_moveRight (K := K) (annulus (fC c) (w.map (Prod.map (2 * ·) id)))
      (A.filterMap (keepAnnulusItem fC s)) pre (C.filterMap (keepAnnulusItem fC s))
      (by simpa [List.filterMap_append] using h₁)
    have hplaced : placed = pre ++ A.filterMap (keepAnnulusItem fC s) ++
        annulus (fC c) (w.map (Prod.map (2 * ·) id)) ::
          C.filterMap (keepAnnulusItem fC s) := by
      simp only [placed, List.filterMap_append, List.filterMap_cons, keepAnnulusItem,
        List.append_assoc]
    rw [hplaced]
    refine ⟨h₂, ?_⟩
    simp only [List.filterMap_append, List.append_assoc, List.singleton_append] at e₁ e₂ hfirst ⊢
    rw [hfirst, e₁, e₂, smul_smul, itemsDegree_keepAnnulusItem fC hs, ← Int.cast_mul,
      ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun e : ℤ => ((e.negOnePow : ℤ) : K) • _) ?_
    have hlen : ((annulus (fC c) (w.map (Prod.map (2 * ·) id)) :
        CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))).degree d =
        ((w.length - 1 : ℕ) : ℤ) := by
      have := List.length_pos_iff.2 (hne c w (by simp))
      simp [CellItem.degree, cellDim, detCount]
      omega
    rw [leftExponent, htake, hfilter, hw, hlen]
    ring

/-- Composing a cell with a relabelling renames the outgoing boundaries of the cell. -/
theorem glueSum_relabelling_right_of_equiv {eC : Fin β.numClosed ≃ Fin γ.numClosed}
    {eO : Fin β.numOpen ≃ Fin γ.numOpen} {l : CellList α β} (hl : l.IsNodal)
    (hrel : (relabelling β γ eC eO).IsNodal) :
    glueSum K d l (relabelling β γ eC eO) =
      chainClass K d (l.map (CellItem.mapIndex eC id id eO) : CellList α γ) := by
  classical
  set r := relabelling β γ eC eO with hrdef
  let u : Fin β.numClosed → ℕ := fun c => 2 * c.val + 1
  let slotIn : Fin β.numClosed → ℕ := fun c => 2 * u c + 1
  have hpair : ∀ c, annulus (eC c) [(u c, none)] ∈ r ∧ closedIn c (u c) ∈ r := fun c => by
    constructor <;>
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, List.mem_finRange _, by simp [u]⟩)
  have hstrip : ∀ o : Fin β.numOpen, openIn o (2 * (2 * o.val)) ∈ r := fun o =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_finRange _, by simp⟩)
  have hs : ∀ c, ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) =
      some (slotIn c) := by
    intro c
    rw [lookup_closedInIndex_pairList, lookup_eq_some_of_mem (p := (c, u c))
      (hrel.closedIn_perm.nodup_iff.2 (List.nodup_finRange _))
      (List.mem_filterMap.2 ⟨_, (hpair c).2, rfl⟩)]
    rfl
  have hfix : ∀ c, r.faceStep (u c) = u c := fun c => by
    have hnext : r.next (u c) = u c := by
      rw [next_eq, prod_formPerm_apply_of_mem (slots_eq_flatten r ▸ hrel.nodup_slots)
        (List.mem_map.2 ⟨_, (hpair c).1, rfl⟩) (List.mem_cons_self)]
      simp [word]
    rw [faceStep, Equiv.Perm.mul_apply, hnext, hrel.opposite_eq_self (hpair c).2 rfl]
  have hcorners : ∀ c, circleCorners (pairList ([] : CellList α β) r) (slotIn c) = [slotIn c] := by
    intro c
    refine congrArg (List.cons _) (List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_)
    have hxs := List.mem_takeWhile_imp hx
    have : x ∈ ({slotIn c} : Set ℕ) := mem_of_mem_circleCorners (S := {slotIn c}) rfl (by
      rintro _ rfl
      rw [Set.mem_singleton_iff, Equiv.Perm.mul_apply, nextSlot_pairList_odd,
        oppositeEnd_pairList_odd]
      exact congrArg (2 * · + 1) (hfix c))
      (show x ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) from
        List.mem_cons_of_mem _ hx)
    simp at this hxs
    exact hxs this
  have hroom : ∀ c, ((pairList ([] : CellList α β) r).any fun y =>
      y.isStable && y.word.any fun z => z.1 = slotIn c) = true := fun c => by
    refine List.any_eq_true.2
      ⟨annulus (.inl (eC c)) [(slotIn c, none)], ?_, by simp [isStable, word]⟩
    refine List.mem_append_left _ (List.mem_map.2 ⟨_, (hpair c).1, ?_⟩)
    simp [mapSlots, mapIndex, slotIn]
  have hidx := hl.annulus_perm
  have hVne : ∀ c, pairWord l c ≠ [] := fun c => by
    obtain ⟨A, w, C, hsplit, hw, -⟩ := exists_split_annulus
      (hidx.nodup_iff.2 (List.nodup_finRange _)) (hidx.mem_iff.2 (List.mem_finRange c))
    simpa [pairWord, hw] using
      hl.annulus_ne_nil c w (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
  have hVs : ∀ c c', slotIn c ∉ (pairWord l c').map Prod.fst := fun c c' h => by
    obtain ⟨z, hz, hzc⟩ := List.mem_map.1 h
    obtain ⟨k, hk⟩ := even_of_mem_pairWord hz
    simp only [slotIn] at hzc
    omega
  set S : List ((ℕ × Option L) × (ℕ × Option L) × Fin γ.numOpen) :=
    (List.finRange β.numOpen).map fun o =>
      ((2 * (2 * (2 * o.val)) + 1, some (β.tgt o)),
        (2 * (2 * (2 * o.val + 1)) + 1, some (β.src o)), eO o) with hS
  set pre : List (PairItem α β γ) :=
    S.flatMap fun s => [disc [s.1, s.2.1], openOut (.inl s.2.2) s.2.1.1] with hpre
  have hJ : joinOpen (pairList ([] : CellList α β) r) = pre ++ (List.finRange β.numClosed).flatMap
      fun c => [annulus (.inl (eC c)) [(slotIn c, none)], closedIn (.inr c) (slotIn c)] := by
    rw [joinOpen_pairList_nil, hrdef, relabelling, List.filterMap_append, hpre, hS]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · simp only [List.flatMap_map]
      induction List.finRange β.numOpen with
      | nil => rfl
      | cons o os ih =>
        simp only [List.flatMap_cons, List.filterMap_append, ih]
        simp [joinRightItem, mapSlots, mapIndex]
    · induction List.finRange β.numClosed with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.filterMap_append, ih]
        simp [joinRightItem, mapSlots, mapIndex, slotIn, u]
  obtain ⟨e', he', hfold⟩ := foldl_rightStep_bare_circles (d := d) r eC slotIn hs hcorners hroom
    (pairWord l) hVne hVs (fun c c' h => Fin.ext (by simp only [slotIn, u] at h; omega))
    (List.finRange β.numClosed) (List.nodup_finRange _) pre 0 (by
      intro x hx c _
      simp only [hpre, hS, List.flatMap_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      obtain ⟨o, -, rfl | rfl⟩ := hx
      · simp [word, closedInIndex, slotIn, u]
        omega
      · simp [word, closedInIndex])
  set strips : CellList α γ := S.flatMap fun s => [disc [s.1, s.2.1], openOut s.2.2 s.2.1.1]
    with hstrips
  set W : CellList α γ :=
    (List.finRange β.numClosed).map fun c => annulus (eC c) (pairWord l c) with hW
  set F : CellList α γ := strips ++ W ++ l.filterMap (glueLeftItem (inSlot r)) with hF
  have hterms : glueTerms d l r =
      [(e' + leftExponent d (List.finRange β.numClosed) l, F)] := by
    rw [glueTerms_eq d hl hrel, glueRight, hJ, hfold]
    simp only [List.map_cons, List.map_nil, hF]
    refine congrArg (fun t : CellList α γ =>
      [(e' + leftExponent d (List.finRange β.numClosed) l,
        t ++ l.filterMap (glueLeftItem (inSlot r)))]) ?_
    rw [List.filterMap_append, hstrips, hpre, hW, List.filterMap_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · induction S with
      | nil => rfl
      | cons s S ih => simp [List.flatMap_cons, ih, lowerItem]
    · rw [← List.filterMap_eq_map]
      exact List.filterMap_congr fun c _ => rfl
  obtain ⟨hFs, hFd⟩ := isNodal_degree_glueTerms hl hrel d
    (t := (e' + leftExponent d (List.finRange β.numClosed) l, F))
    (by rw [hterms]; exact List.mem_singleton_self _)
  set m := F.degree d with hm
  have hin : ∀ o, inSlot r o = some (2 * (2 * o.val)) := fun o => hrel.inSlot_eq (hstrip o)
  have hsome : ∀ o, (inSlot r o).isSome := fun o => by simp [hin o]
  obtain ⟨h₁, e₁⟩ := cellClass_placeAnnuli (K := K) (d := d) (m := m) (fun c => eC c) hsome
    (List.finRange β.numClosed) (List.nodup_finRange _) l strips hidx hl.annulus_ne_nil
    ⟨hFs, hm.symm⟩
  -- absorbing the strips
  let f : CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) →
      CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) := fun x =>
    match x with
    | .edge y c =>
      match (List.finRange β.numOpen).find? fun o => decide (y = 2 * (2 * (2 * o.val)) + 1) with
      | some o => .openOut (eO o) c
      | none => x
    | _ => x
  have hf : ∀ o c, f (edge (2 * (2 * (2 * o.val)) + 1) c) = openOut (eO o) c := fun o c => by
    simp only [f]
    cases hfd : (List.finRange β.numOpen).find?
        fun o' => decide (2 * (2 * (2 * o.val)) + 1 = 2 * (2 * (2 * o'.val)) + 1) with
    | none => simpa using List.find?_eq_none.1 hfd o (List.mem_finRange o)
    | some o' =>
      have he := List.find?_some hfd
      simp only [decide_eq_true_eq] at he
      rw [Fin.ext (by omega : o.val = o'.val)]
  have hfid : ∀ y c, (∀ o : Fin β.numOpen, y ≠ 2 * (2 * (2 * o.val)) + 1) →
      f (edge y c) = edge y c := fun y c hy => by
    simp only [f]
    rw [List.find?_eq_none.2 fun o _ => by simpa using hy o]
  obtain ⟨h₂, e₂⟩ := cellClass_absorb_outgoings (K := K) S []
    (l.filterMap (keepAnnulusItem (fun c => eC c) (inSlot r))) f
    (fun s hs' => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hs'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hl.openOut_perm.mem_iff.2 (List.mem_finRange o))
      obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
      cases x <;> simp [openOutIndex] at hxp
      subst hxp
      exact ⟨_, List.mem_filterMap.2 ⟨_, hx, by simp [keepAnnulusItem, glueLeftItem, hin]; rfl⟩,
        hf _ _⟩)
    (fun x _ hne => by
      cases x with
      | edge y c =>
        refine hfid y c fun o e => hne _ (List.mem_map_of_mem (List.mem_finRange o)) c (by rw [e])
      | _ => rfl)
    (by simpa using h₁)
  simp only [List.nil_append] at h₂ e₂
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn (f := fun a => 2 * a) l.slots.finite_toSet
    fun a _ b _ h => by simp only at h; omega
  have htarget : (l.map (mapIndex eC id id eO) : CellList α γ).map (mapSlots τ) =
      (l.filterMap (keepAnnulusItem (fun c => eC c) (inSlot r))).map f := by
    rw [List.map_map, List.map_filterMap, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun x hx => ?_
    have hends : ∀ a ∈ x.ends, τ a = 2 * a := fun a ha => hτ a (hl.end_mem_slots hx ha)
    have hwd : x.word.map (Prod.map τ id) = x.word.map (Prod.map (2 * ·) id) :=
      List.map_congr_left fun z hz => Prod.ext (hτ _ (hl.labelAfter_of_mem hx hz).1) rfl
    cases x with
    | disc w => simp only [keepAnnulusItem, glueLeftItem, Option.map_some, f, Function.comp_apply,
        mapIndex, mapSlots]; exact congrArg (fun v => some (disc v)) hwd
    | annulus c w => simp only [keepAnnulusItem, Option.map_some, f, Function.comp_apply,
        mapIndex, mapSlots]; exact congrArg (fun v => some (annulus (eC c) v)) hwd
    | edge p q =>
      simp only [keepAnnulusItem, glueLeftItem, Option.map_some, Function.comp_apply, mapIndex,
        mapSlots, hends p (by simp [ends]), hends q (by simp [ends])]
      rw [hfid _ _ fun o => by omega]
    | openOut o b =>
      simp only [keepAnnulusItem, glueLeftItem, hin, Option.map_some, Function.comp_apply,
        mapIndex, mapSlots, hends b (by simp [ends]), hf]
    | closedIn c a => simp [keepAnnulusItem, glueLeftItem, f, mapIndex, mapSlots,
        hends a (by simp [ends])]
    | openIn o a => simp [keepAnnulusItem, glueLeftItem, f, mapIndex, mapSlots,
        hends a (by simp [ends])]
    | freeDisc b => rfl
  rw [← chainClass_map_mapSlots τ (l.map (mapIndex eC id id eO) : CellList α γ), htarget,
    chainClass_eq_lof h₂.2, ← e₂]
  have e₁' : cellClass K d m F =
      (((leftExponent d (List.finRange β.numClosed) l).negOnePow : ℤ) : K) •
        cellClass K d m (strips ++
          l.filterMap (keepAnnulusItem (fun c => eC c) (inSlot r))) := e₁
  simp only [glueSum, hterms, signedSum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, chainClass_eq_lof hm.symm, e₁', map_smul]
  rw [Int.negOnePow_add, he', Int.negOnePow_zero, one_mul, ← map_smul, ← map_smul, smul_smul,
    ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨_, rfl⟩,
    Units.val_one, Int.cast_one, one_smul]

/-- Composing with the relabelling of an identification renames the outgoing boundaries. -/
theorem glueSum_relabelling_iso_right (e : BoundaryIso β γ) {l : CellList α β}
    (hl : l.IsNodal) :
    glueSum K d l (relabelling β γ e.closed e.intervals) =
      chainClass K d (l.reindex (BoundaryIso.refl α) e) := by
  rw [glueSum_relabelling_right_of_equiv hl (isNodal_relabelling β γ _ _ e.src_eq e.tgt_eq)]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  cases x <;> simp [mapIndex, transport, BoundaryIso.refl]

/-- The identity is a right unit for gluing. -/
theorem glueSum_relabelling_right {l : CellList α β} (hl : l.IsNodal) :
    glueSum K d l (relabelling β β (Equiv.refl _) (Equiv.refl _)) = chainClass K d l := by
  rw [glueSum_relabelling_right_of_equiv hl
    (isNodal_relabelling β β _ _ (fun _ => rfl) fun _ => rfl)]
  refine congrArg _ ((List.map_congr_left fun x _ => ?_).trans (List.map_id l))
  cases x <;> rfl

end CellList

end ChainFactorization
