/-
Gluing with a relabelling in front.
-/
import Canon.Lemmas.ChainFactorization.Cellular.AbsorbStrip
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueBare
import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Composing with a relabelling on the left renames the incoming boundaries

In the composite of a relabelling with a cell each thin annulus hands its slot over to the
incoming closed boundary glued to it and each thin strip is absorbed, so that the composite is the
cell itself with its incoming boundaries renamed.

* `ChainFactorization.CellList.glueSum_relabelling_left_of_equiv`: the composite.
* `ChainFactorization.CellList.glueSum_relabelling_iso_left`: along an identification.
* `ChainFactorization.CellList.glueSum_relabelling_left`: the identity law.
-/

universe w u

namespace ChainFactorization

/-- An injection of a finite set of natural numbers extends to a permutation. -/
theorem exists_perm_eqOn {s : Set ℕ} (hs : s.Finite) {f : ℕ → ℕ} (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm ℕ, ∀ a ∈ s, σ a = f a := by
  obtain ⟨σ, hσ⟩ := Cardinal.extend_function_of_lt
    (⟨fun a => f a.1, fun a b h => Subtype.ext (hf a.2 b.2 h)⟩ : s ↪ ℕ)
    (by rw [Cardinal.mk_nat]; exact hs.lt_aleph0) ⟨Equiv.refl ℕ⟩
  exact ⟨σ, fun a ha => hσ ⟨a, ha⟩⟩

namespace CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- Whether an item is an incoming boundary. -/
def isIncoming : CellItem L W CI OI OO → Bool
  | openIn _ _ => true
  | closedIn _ _ => true
  | _ => false

end CellItem

namespace CellList

open CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

/-- An item of the second cell in a pair with nothing in front, open boundaries joined. -/
def joinRightItem :
    CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      Option (PairItem α β γ)
  | .openIn _ _ => none
  | x => some ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl)

/-- The second cell alone, open boundaries joined. -/
theorem joinOpen_pairList_nil (r : CellList β γ) :
    joinOpen (pairList ([] : CellList α β) r) = r.filterMap joinRightItem := by
  unfold joinOpen
  generalize (pairList ([] : CellList α β) r).filterMap openInIndex = k
  simp only [pairList, List.map_nil, List.append_nil, List.filterMap_map]
  exact List.filterMap_congr fun x _ => by cases x <;> rfl

/-- A circle stays in every set of slots that contains its start and is stable under the step. -/
theorem mem_of_mem_circleCorners {g : List (PairItem α β γ)} {s : ℕ} {S : Set ℕ} (hs : s ∈ S)
    (hS : ∀ a ∈ S, (oppositeEnd g * nextSlot g : Equiv.Perm ℕ) a ∈ S) {x : ℕ}
    (hx : x ∈ circleCorners g s) : x ∈ S := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hs
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ((List.takeWhile_sublist _).mem hx)
  exact (Set.MapsTo.iterate (fun a ha => hS a ha) (k + 1)) hs

/-- On the side of the second cell, annuli with only the slots at their marked points just rename
the slots of the incoming boundaries glued to them: `slotIn c` becomes `slotOut c`. -/
theorem foldl_rightStep_single (r : CellList β γ) (slotIn slotOut : Fin β.numClosed → ℕ)
    (hs : ∀ c, ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) =
      some (slotIn c))
    (hne : ∀ c c', slotIn c ≠ slotOut c')
    (hout : ∀ c c', slotOut c ∉ circleCorners (pairList ([] : CellList α β) r) (slotIn c'))
    (cs : List (Fin β.numClosed)) : ∀ (e : ℤ) (G : List (PairItem α β γ)),
    (∀ x ∈ G, ∀ z ∈ x.word, ∀ c,
      z.1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) → z.2 = none) →
    cs.foldl (fun ts c => ts.flatMap (rightStep d r (fun c => [(slotOut c, none)]) c)) [(e, G)] =
      [(e, (G.filter fun x => cs.all fun c =>
          (x.closedInIndex.map Prod.fst) != some (.inr c)).map
        (modifyWord (List.map (Prod.map
          (fun v => ((cs.find? fun c => slotIn c == v).map slotOut).getD v) id))))] := by
  induction cs with
  | nil =>
    intro e G _
    simp only [List.foldl_nil, List.find?_nil, Option.map_none, Option.getD_none, List.all_nil,
      List.filter_true]
    refine congrArg (fun l => [(e, l)]) ((List.map_id G).symm.trans (List.map_congr_left ?_))
    intro x _
    cases x <;> simp only [modifyWord, id_eq] <;>
      exact congrArg _ ((List.map_id _).symm.trans (List.map_congr_left fun z _ => rfl))
  | cons c cs ih =>
    intro e G hlab
    have hexp : ((([(slotOut c, none)] : List (ℕ × Option L)).length - 1 : ℕ) : ℤ) = 0 := by simp
    rw [List.foldl_cons, List.flatMap_singleton, rightStep,
      insertAnnulus_single d _ c G (slotIn c) (slotOut c) (hs c) fun x hx z hz => hlab x hx z hz c]
    simp only [List.map_cons, List.map_nil, hexp, zero_mul, add_zero]
    set ren : PairItem α β γ → PairItem α β γ :=
      modifyWord (List.map (Prod.map (fun v => if v = slotIn c then slotOut c else v) id))
    have hlab' : ∀ x ∈ (G.filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c)).map ren,
        ∀ z ∈ x.word, ∀ c',
          z.1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c') → z.2 = none := by
      intro x hx z hz c' hzc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨w, hw, rfl⟩ : ∃ w ∈ y.word, Prod.map
          (fun v => if v = slotIn c then slotOut c else v) id w = z := by
        cases y <;> simp [ren, modifyWord, word] at hz ⊢ <;> exact hz
      simp only [Prod.map_fst, Prod.map_snd, id_eq] at hzc ⊢
      by_cases hwc : w.1 = slotIn c
      · rw [if_pos hwc] at hzc
        exact absurd hzc (hout c c')
      · rw [if_neg hwc] at hzc
        exact hlab y (List.mem_filter.1 hy).1 w hw c' hzc
    rw [ih e _ hlab']
    refine congrArg (fun l => [(e, l)]) ?_
    rw [List.filter_map, List.filter_filter, List.map_map]
    refine congrArg₂ List.map (funext fun x => ?_) (List.filter_congr fun x _ => ?_)
    · simp only [ren, Function.comp_apply, modifyWord_modifyWord]
      rw [modifyWord_eq_const, modifyWord_eq_const x (List.map _)]
      congr 1
      funext _
      simp only [Function.comp_apply, List.map_map]
      refine List.map_congr_left fun z _ => Prod.ext ?_ rfl
      simp only [Function.comp_apply, Prod.map_fst, List.find?_cons]
      by_cases hz : z.1 = slotIn c
      · have hnone : cs.find? (fun c' => slotIn c' == slotOut c) = none :=
          List.find?_eq_none.2 fun c' _ => by simp [hne c' c]
        simp [hz, hnone]
      · simp [hz, beq_eq_false_iff_ne.2 (Ne.symm hz)]
    · simp only [ren, Function.comp_apply, List.all_cons]
      cases x <;> simp [closedInIndex, modifyWord, Bool.and_comm]

/-- A list is duplicate-free if its images are non-empty and have no common letter. -/
theorem nodup_of_nodup_flatten_map {A B : Type*} {l : List A} {f : A → List B}
    (h : (l.map f).flatten.Nodup) (hf : ∀ x ∈ l, f x ≠ []) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.map_cons, List.flatten_cons, List.nodup_append] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, ih h.2.1 fun y hy => hf y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hf x List.mem_cons_self)
    exact h.2.2 b hb b (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hx, hb⟩) rfl

/-- A slot listed with a brane carries that brane. -/
theorem IsNodal.labelAfter_of_mem {l : CellList α β} (hl : l.IsNodal) {x} (hx : x ∈ l)
    {z : ℕ × Option L} (hz : z ∈ x.word) : z.1 ∈ l.slots ∧ l.labelAfter z.1 = z.2 := by
  have hm : z ∈ l.flatMap CellItem.word := List.mem_flatMap.2 ⟨x, hx, hz⟩
  refine ⟨List.mem_map.2 ⟨z, hm, rfl⟩, ?_⟩
  rw [labelAfter, lookup_eq_some_of_mem hl.nodup_slots hm]
  rfl

/-- Composing a relabelling with a cell renames the incoming boundaries of the cell. -/
theorem glueSum_relabelling_left_of_equiv {eC : Fin α.numClosed ≃ Fin β.numClosed}
    {eO : Fin α.numOpen ≃ Fin β.numOpen} (hrel : (relabelling α β eC eO).IsNodal)
    {r : CellList β γ} (hr : r.IsNodal) :
    glueSum K d (relabelling α β eC eO) r =
      chainClass K d (r.map (CellItem.mapIndex id eC.symm eO.symm id) : CellList α γ) := by
  classical
  set l := relabelling α β eC eO with hldef
  -- the slots of the glued closed boundaries
  have hcin : ∀ c : Fin β.numClosed, ∃ a, closedIn c a ∈ r := fun c => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr.closedIn_perm.mem_iff.2 (List.mem_finRange c))
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    cases x <;> simp [closedInIndex] at hxp
    subst hxp
    exact ⟨_, hx⟩
  choose sa hsa using hcin
  let slotIn : Fin β.numClosed → ℕ := fun c => 2 * sa c + 1
  let slotOut : Fin β.numClosed → ℕ := fun c => 2 * (2 * (eC.symm c).val + 1)
  have hs : ∀ c, ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) =
      some (slotIn c) := by
    intro c
    rw [lookup_closedInIndex_pairList, lookup_eq_some_of_mem (p := (c, sa c))
      (hr.closedIn_perm.nodup_iff.2 (List.nodup_finRange _))
      (List.mem_filterMap.2 ⟨_, hsa c, rfl⟩)]
    rfl
  have hinj : Function.Injective slotIn := fun c c' h => (CellItem.closedIn.inj
    (hr.eq_of_mem_ends (hsa c) (hsa c') (a := sa c) (by simp [ends])
      (by simp [ends]; simpa [slotIn] using h))).1
  have hne : ∀ c c', slotIn c ≠ slotOut c' := fun c c' => by simp only [slotIn, slotOut]; omega
  have hcor : ∀ c x, x ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) →
      x ∈ {x | ∃ a, x = 2 * a + 1 ∧ a ∈ r.slots ∧ r.labelAfter a = none} := fun c x hx =>
    mem_of_mem_circleCorners
      (S := {x | ∃ a, x = 2 * a + 1 ∧ a ∈ r.slots ∧ r.labelAfter a = none})
      ⟨sa c, rfl, hr.end_mem_slots (hsa c) (by simp [ends]), (hr.closedIn_labels c _ (hsa c)).2⟩
      (by
        rintro _ ⟨a, rfl, ha, hn⟩
        refine ⟨r.faceStep a, ?_, (hr.faceStep_mem_of_labelAfter_eq_none ha hn).1⟩
        rw [Equiv.Perm.mul_apply, nextSlot_pairList_odd, oppositeEnd_pairList_odd]
        rfl) hx
  have hout : ∀ c c',
      slotOut c ∉ circleCorners (pairList ([] : CellList α β) r) (slotIn c') := fun c c' hx => by
    obtain ⟨a, ha, -⟩ := hcor c' _ hx
    simp only [slotOut] at ha
    omega
  have hlab : ∀ x ∈ joinOpen (pairList ([] : CellList α β) r), ∀ z ∈ x.word, ∀ c,
      z.1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) → z.2 = none := by
    intro x hx z hz c hzc
    obtain ⟨a, ha, -, hn⟩ := hcor c _ hzc
    rw [joinOpen_pairList_nil, List.mem_filterMap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ y.word, Prod.map (2 * · + 1) id w = z := by
      cases y <;> simp [joinRightItem] at hyx <;> subst hyx <;>
        simp [mapSlots, mapIndex, word] at hz ⊢ <;> exact hz
    obtain rfl : w.1 = a := by simp only [Prod.map_fst] at ha; omega
    simpa [(hr.labelAfter_of_mem hy hw).2] using hn
  have hV : ∀ c, pairWord l c = [(slotOut c, none)] := fun c => by
    obtain ⟨A, w, C, hsplit, hw, -⟩ := exists_split_annulus
      (hrel.annulus_perm.nodup_iff.2 (List.nodup_finRange _))
      (hrel.annulus_perm.mem_iff.2 (List.mem_finRange c))
    have hmem : annulus c w ∈ l := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    rw [hldef, relabelling, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hmem
    rcases hmem with ⟨o, -, ho⟩ | ⟨c', -, hc'⟩
    · simp at ho
    · simp only [List.mem_cons, CellItem.annulus.injEq, List.not_mem_nil, or_false,
        reduceCtorEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      simp [pairWord, hw, slotOut]
  have hexp : ∀ (cs : List (Fin β.numClosed)) (l' : CellList α β),
      (∀ c ∈ cs, (annulusWord l' c).length = 1) → cs.Nodup → leftExponent d cs l' = 0 := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih =>
      intro l' h hn
      obtain ⟨hc, hn⟩ := List.nodup_cons.1 hn
      rw [leftExponent, h c List.mem_cons_self, ih _ (fun c' hc' => ?_) hn]
      · simp
      · rw [annulusWord_filter_ne _ fun e => hc (by rwa [← e])]
        exact h c' (List.mem_cons_of_mem _ hc')
  have hfold := foldl_rightStep_single (d := d) r slotIn slotOut hs hne hout
    (List.finRange β.numClosed) 0 _ hlab
  set ρ : ℕ → ℕ := fun v =>
    (((List.finRange β.numClosed).find? fun c => slotIn c == v).map slotOut).getD v with hρ
  set F : CellList α γ := ((joinOpen (pairList ([] : CellList α β) r)).map
    (modifyWord (List.map (Prod.map ρ id)))).filterMap lowerItem ++
      l.filterMap (glueLeftItem (inSlot r)) with hF
  have hterms : glueTerms d l r = [(0, F)] := by
    rw [glueTerms_eq d hrel hr, glueRight, show pairWord l = _ from funext hV, hfold,
      hexp _ l (fun c _ => ?_) (List.nodup_finRange _)]
    · refine congrArg (fun t => [((0 : ℤ), t)]) ?_
      rw [hF, List.filterMap_map, List.filterMap_map, List.filterMap_filter]
      refine congrArg (· ++ _) (List.filterMap_congr fun x _ => ?_)
      split_ifs with h
      · rfl
      · simp only [List.all_eq_true, List.mem_finRange, true_implies, not_forall, bne_some_inr,
          not_not] at h
        obtain ⟨c, hc⟩ := h
        cases x <;> simp [closedInIndex] at hc
        subst hc
        rfl
    · simpa [pairWord] using congrArg List.length (hV c)
  obtain ⟨hFs, hFd⟩ := isNodal_degree_glueTerms hrel hr d
    (t := (0, F)) (by rw [hterms]; exact List.mem_singleton_self _)
  have hglue : glueSum K d l r = chainClass K d F := by
    simp [glueSum, hterms, signedSum]
  -- the renaming of the slots of the second cell
  let σ : ℕ → ℕ := fun a => ρ (2 * a + 1)
  have hσin : ∀ c, σ (sa c) = slotOut c := fun c => by
    have h : (List.finRange β.numClosed).find? (fun c' => slotIn c' == 2 * sa c + 1) = some c := by
      cases hf : (List.finRange β.numClosed).find? (fun c' => slotIn c' == 2 * sa c + 1) with
      | none => simpa [slotIn] using List.find?_eq_none.1 hf c (List.mem_finRange c)
      | some c' =>
        have he := List.find?_some hf
        rw [beq_iff_eq] at he
        rw [hinj (a₁ := c') (a₂ := c) he]
    simp [σ, hρ, h]
  have hσ : ∀ a, (∀ c, a ≠ sa c) → σ a = 2 * a + 1 := fun a ha => by
    have h : (List.finRange β.numClosed).find? (fun c' => slotIn c' == 2 * a + 1) = none :=
      List.find?_eq_none.2 fun c _ => by simp [slotIn]; exact fun e => ha c (by omega)
    simp [σ, hρ, h]
  let T : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) :=
    CellItem.transport σ id eC.symm eO.symm id
  have hTin : ∀ x, (T x).isIncoming = x.isIncoming := fun x => by cases x <;> rfl
  set S : List ((ℕ × Option L) × (ℕ × Option L) × Fin α.numOpen × ℕ) :=
    (List.finRange α.numOpen).map fun o =>
      ((2 * (2 * (2 * o.val)), some (α.tgt o)), (2 * (2 * (2 * o.val + 1)), some (α.src o)), o,
        2 * (inSlot r (eO o)).getD 0 + 1)
  set Cl : CellList α γ :=
    (List.finRange α.numClosed).map fun c => closedIn c (2 * (2 * c.val + 1))
  have hFeq : F = ((r.map T).filter fun x => !x.isIncoming) ++
      (S.flatMap fun s => [disc [s.1, s.2.1], edge s.2.2.2 s.2.1.1, openIn s.2.2.1 s.1.1]) ++
        Cl := by
    rw [hF, joinOpen_pairList_nil, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [List.filterMap_map, List.filterMap_filterMap, List.filter_map,
        ← List.filterMap_eq_map (f := T), List.filterMap_filter]
      refine List.filterMap_congr fun x hx => ?_
      simp only [Function.comp_apply, hTin]
      have hend : ∀ a ∈ x.ends, (∀ c b, x ≠ closedIn c b) → σ a = 2 * a + 1 := fun a ha hc =>
        hσ a fun c e => hc c (sa c)
          (hr.eq_of_mem_ends hx (hsa c) ha (by simp [ends, e]))
      cases x with
      | edge p q =>
        simp only [joinRightItem, transport, mapSlots, mapIndex, Option.bind_some, modifyWord,
          lowerItem, isIncoming,
          T, Bool.not_false, if_true, hend p (by simp [ends]) (by simp),
          hend q (by simp [ends]) (by simp)]
      | openOut o p =>
        simp only [joinRightItem, transport, mapSlots, mapIndex, Option.bind_some, modifyWord,
          lowerItem, isIncoming,
          T, Bool.not_false, if_true, hend p (by simp [ends]) (by simp)]
        rfl
      | disc w =>
        simp [joinRightItem, transport, mapSlots, mapIndex, modifyWord, lowerItem, isIncoming, T, σ,
          Function.comp_def, Prod.map]
      | annulus c w =>
        simp [joinRightItem, transport, mapSlots, mapIndex, modifyWord, lowerItem, isIncoming, T, σ,
          Function.comp_def, Prod.map]
      | _ => rfl
    · rw [hldef, relabelling, List.filterMap_append]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · simp only [S, List.flatMap_map]
        induction List.finRange α.numOpen with
        | nil => rfl
        | cons o os ih =>
          obtain ⟨a, ha, -⟩ := hr.exists_inSlot (eO o)
          simp only [List.flatMap_cons, List.filterMap_append, ih]
          simp [glueLeftItem, ha, Prod.map]
      · simp only [Cl]
        induction List.finRange α.numClosed with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.flatMap_cons, List.filterMap_append, ih]
          rfl
  set m := F.degree d with hm
  obtain ⟨h₁, e₁⟩ := cellClass_absorb_incomings (K := K) (m := m) S
    ((r.map T).filter fun x => !x.isIncoming) Cl (by rw [← hFeq]; exact ⟨hFs, hm.symm⟩)
  rw [← hFeq] at e₁
  -- the incoming boundaries go back to their places
  have hclosed : ∀ c a, closedIn c a ∈ r → a = sa c := fun c a ha => by
    have hn := hr.closedIn_perm.nodup_iff.2 (List.nodup_finRange _)
    exact Option.some.inj ((lookup_eq_some_of_mem (p := (c, a)) hn
      (List.mem_filterMap.2 ⟨_, ha, rfl⟩)).symm.trans (lookup_eq_some_of_mem (p := (c, sa c)) hn
      (List.mem_filterMap.2 ⟨_, hsa c, rfl⟩)))
  have hopen : ∀ o a, openIn o a ∈ r → σ a = 2 * (inSlot r o).getD 0 + 1 := fun o a ha => by
    rw [hr.inSlot_eq ha, Option.getD_some]
    refine hσ a fun c e => ?_
    cases hr.eq_of_mem_ends ha (hsa c) (a := a) (by simp [ends]) (by simp [ends, e])
  have hperm : ((S.map fun s => openIn s.2.2.1 s.2.2.2) ++ Cl : CellList α γ).Perm
      ((r.map T).filter CellItem.isIncoming) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun y => ?_
    · refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
      · rw [List.map_map]
        exact (List.nodup_finRange _).map fun o o' h => (CellItem.openIn.inj h).1
      · exact (List.nodup_finRange _).map fun c c' h => (CellItem.closedIn.inj h).1
      · intro a ha b hb
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
        exact fun e => nomatch e
    · rw [List.filter_map, List.filter_congr (p := CellItem.isIncoming ∘ T) fun x _ => hTin x]
      refine List.Nodup.map_on ?_ ?_
      · intro x hx y hy h
        obtain ⟨hx, hxi⟩ := List.mem_filter.1 hx
        obtain ⟨hy, hyi⟩ := List.mem_filter.1 hy
        cases x <;> simp [isIncoming] at hxi <;> cases y <;> simp [isIncoming] at hyi <;>
          simp [T, transport] at h
        · obtain ⟨rfl, -⟩ := h
          rw [hclosed _ _ hx, hclosed _ _ hy]
        · obtain ⟨rfl, -⟩ := h
          rw [Option.some.inj ((hr.inSlot_eq hx).symm.trans (hr.inSlot_eq hy))]
      · refine nodup_of_nodup_flatten_map (f := CellItem.ends) ?_ fun x hx => ?_
        · exact hr.nodup_ends.sublist ((List.filter_sublist.map _).flatten)
        · obtain ⟨-, hxi⟩ := List.mem_filter.1 hx
          cases x <;> simp [isIncoming] at hxi <;> simp [ends]
    · simp only [S, Cl, List.map_map, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_filter, Function.comp_apply]
      constructor
      · rintro (⟨o, rfl⟩ | ⟨c, rfl⟩)
        · obtain ⟨a, -, ha⟩ := hr.exists_inSlot (eO o)
          exact ⟨⟨_, ha, by simp [T, transport, hopen _ _ ha]⟩, rfl⟩
        · refine ⟨⟨_, hsa (eC c), ?_⟩, rfl⟩
          simp [T, transport, hσin, slotOut]
      · rintro ⟨⟨x, hx, rfl⟩, hi⟩
        rw [hTin] at hi
        cases x <;> simp [isIncoming] at hi
        case closedIn c a =>
          exact Or.inr ⟨eC.symm c, by simp [T, transport, hclosed c a hx, hσin, slotOut]⟩
        case openIn o a =>
          exact Or.inl ⟨eO.symm o, by simp [T, transport, hopen o a hx]⟩
  obtain ⟨h₂, e₂⟩ := cellClass_perm_zero (K := K) hperm (fun x hx => by
      simp only [List.mem_append, List.mem_map, Cl] at hx
      rcases hx with ⟨s, -, rfl⟩ | ⟨c, -, rfl⟩ <;>
        simp [CellItem.degree, cellDim, detCount])
    ((r.map T).filter fun x => !x.isIncoming) [] (by simpa using h₁)
  obtain ⟨h₃, e₃⟩ := cellClass_unsort (K := K) CellItem.isIncoming (r.map T) (fun x _ hi => by
      cases x <;> simp [isIncoming] at hi <;> simp [CellItem.degree, cellDim, detCount])
    [] (by simpa using h₂)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at e₁ e₂ e₃
  have hσinj : Set.InjOn σ {a | a ∈ r.slots} := by
    intro a _ b _ h
    by_cases ha : ∃ c, a = sa c <;> by_cases hb : ∃ c, b = sa c
    · obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', rfl⟩ := hb
      rw [hσin, hσin] at h
      rw [eC.symm.injective (Fin.ext (by simp only [slotOut] at h; omega) : eC.symm c = eC.symm c')]
    · obtain ⟨c, rfl⟩ := ha
      rw [hσin, hσ b fun c e => hb ⟨c, e⟩] at h
      simp only [slotOut] at h
      omega
    · obtain ⟨c, rfl⟩ := hb
      rw [hσin, hσ a fun c e => ha ⟨c, e⟩] at h
      simp only [slotOut] at h
      omega
    · rw [hσ a fun c e => ha ⟨c, e⟩, hσ b fun c e => hb ⟨c, e⟩] at h
      omega
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn (r.slots.finite_toSet) hσinj
  rw [hglue, ← chainClass_map_mapSlots τ (r.map (mapIndex id eC.symm eO.symm id) : CellList α γ)]
  have hT : (r.map (mapIndex id eC.symm eO.symm id) : CellList α γ).map (mapSlots τ) =
      r.map T := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hends : ∀ a ∈ x.ends, τ a = σ a := fun a ha => hτ a (hr.end_mem_slots hx ha)
    have hwd : ∀ z ∈ x.word, τ z.1 = σ z.1 := fun z hz => hτ _ (hr.labelAfter_of_mem hx hz).1
    cases x <;> simp only [Function.comp_apply, mapIndex, mapSlots, T, transport, id_eq]
    case disc w => exact congrArg _ (List.map_congr_left fun z hz => Prod.ext (hwd z hz) rfl)
    case annulus c w => exact congrArg _ (List.map_congr_left fun z hz => Prod.ext (hwd z hz) rfl)
    case edge p q => exact congrArg₂ _ (hends p (by simp [ends])) (hends q (by simp [ends]))
    case closedIn c a => exact congrArg _ (hends a (by simp [ends]))
    case openIn o a => exact congrArg _ (hends a (by simp [ends]))
    case openOut o a => exact congrArg _ (hends a (by simp [ends]))
  simp only [List.nil_append] at h₃
  rw [hT, chainClass_eq_lof hm.symm, chainClass_eq_lof h₃.2, e₁, e₂, e₃]

/-- Composing with the relabelling of an identification renames the incoming boundaries. -/
theorem glueSum_relabelling_iso_left (e : BoundaryIso α β) {r : CellList β γ}
    (hr : r.IsNodal) :
    glueSum K d (relabelling α β e.closed e.intervals) r =
      chainClass K d (r.reindex e.symm (BoundaryIso.refl γ)) := by
  rw [glueSum_relabelling_left_of_equiv (isNodal_relabelling α β _ _ e.src_eq e.tgt_eq) hr]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  cases x <;> simp [mapIndex, transport, BoundaryIso.refl, BoundaryIso.symm]

/-- The identity is a left unit for gluing. -/
theorem glueSum_relabelling_left {r : CellList α β} (hr : r.IsNodal) :
    glueSum K d (relabelling α α (Equiv.refl _) (Equiv.refl _)) r = chainClass K d r := by
  rw [glueSum_relabelling_left_of_equiv
    (isNodal_relabelling α α _ _ (fun _ => rfl) fun _ => rfl) hr]
  refine congrArg _ ((List.map_congr_left fun x _ => ?_).trans (List.map_id r))
  cases x <;> rfl

end CellList

end ChainFactorization
