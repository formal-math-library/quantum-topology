/-
Cutting annuli off respects the relations between cells.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutSign
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueDegree
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface

/-!
# Cutting annuli off is well defined on chains

For words `w`, a cell whose circles carry `w` goes to the chain of its open part, with the sign
of moving the annuli to the front, modulo the cells with a unit at a corner other than the first
one of a word.  All relations between cells are respected: a unit at an annulus away from its
marked point becomes such a unit at a corner.

* `ChainFactorization.CellList.unitCells`: the chains with a unit at a corner off the base.
* `ChainFactorization.CellList.cutChain`: cutting, on chains.
* `ChainFactorization.CellList.cutChain_chainClass`: its value on a cell.
-/

universe w u

namespace ChainFactorization.CellList

open CellItem

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β : OpenClosedBoundary L}
  (w : Fin β.numClosed → List L)

/-- The chains of open parts with a disc with one slot at a corner other than the first one of a
word. -/
noncomputable def unitCells : Submodule K (SurfaceChains K d α (cutBoundary β w)) :=
  Submodule.span K {x | ∃ (pre post : CellList α (cutBoundary β w)) (b : ℕ) (lb : Option L)
    (c : Fin β.numClosed) (k : Fin (w c).length), k.val ≠ 0 ∧ x = chainClass K d
      (pre ++ .disc [(b, lb)] :: .openOut (cutSlot β w (.inr ⟨c, k⟩)) b :: post)}

open Classical in
/-- The open part of a cell with the sign of moving its annuli to the front, modulo units; `0`
unless the circles carry the words `w`. -/
noncomputable def cutValue (l : CellList α β) :
    SurfaceChains K d α (cutBoundary β w) ⧸ unitCells K d w :=
  if HasWords w l then
    (((cutSign d l).negOnePow : ℤ) : K) • (unitCells K d w).mkQ (chainClass K d (cut w l))
  else 0

variable {K d w}

/-- Cutting a cell whose circles carry the words. -/
theorem cutValue_of_hasWords {l : CellList α β} (h : HasWords w l) :
    cutValue K d w l =
      (((cutSign d l).negOnePow : ℤ) : K) • (unitCells K d w).mkQ (chainClass K d (cut w l)) := by
  rw [cutValue, if_pos h]

/-- The words of the circles do not depend on the names of the slots or on the other items. -/
theorem hasWords_congr {l l' : CellList α β}
    (h : l.filterMap (fun x => x.annulusIndex.map fun c => (c, x.word.map Prod.snd)) =
      l'.filterMap (fun x => x.annulusIndex.map fun c => (c, x.word.map Prod.snd))) :
    HasWords w l ↔ HasWords w l' := by
  have key : ∀ m : CellList α β, HasWords w m ↔ ∀ q ∈ m.filterMap
      (fun x => x.annulusIndex.map fun c => (c, x.word.map Prod.snd)),
      q.2 = (w q.1).map some := by
    refine fun m => ⟨fun hm q hq => ?_, fun hm c v hv => ?_⟩
    · obtain ⟨x, hx, hq⟩ := List.mem_filterMap.1 hq
      cases x <;> simp [CellItem.annulusIndex] at hq
      subst hq
      exact hm _ _ hx
    · exact hm (c, v.map Prod.snd) (List.mem_filterMap.2 ⟨_, hv, rfl⟩)
  rw [key, key, h]

/-- A relation with coefficient zero kills the chain of a cell. -/
theorem chainClass_eq_zero_of_relation_zero {γ : OpenClosedBoundary L} {l l' : CellList α γ}
    (hl : l.IsNodal) (h : CellRelation d l 0 l') : chainClass K d l = 0 := by
  rw [chainClass, cellClass_eq_of_relation ⟨hl, rfl⟩ h, Int.cast_zero, zero_smul, map_zero]

/-- Related cells with equal exponents, whose open parts are related, have proportional values. -/
theorem cutValue_eq_smul (hα : α.numClosed = 0) {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal)
    (hw : HasWords w l ↔ HasWords w l') (hs : cutSign d l = cutSign d l')
    (h : CellRelation d (cut w l) c (cut w l'))
    (hd : (cut w l').degree d = (cut w l).degree d) :
    cutValue K d w l = (c : K) • cutValue K d w l' := by
  unfold cutValue
  by_cases hl' : HasWords w l
  · rw [if_pos hl', if_pos (hw.1 hl'), chainClass_eq_smul (hl.cut hl' hα) hd h, map_smul, hs,
      smul_comm]
  · rw [if_neg hl', if_neg fun h => hl' (hw.2 h), smul_zero]

/-- The degree of the part of an annulus is zero. -/
theorem degree_flatMap_cornerStrip (c : Fin β.numClosed) (S : List (Fin (w c).length))
    (f : Fin (w c).length → ℕ) :
    CellList.degree (S.flatMap fun k => cornerStrip (α := α) w c k (f k)) d = 0 := by
  induction S with
  | nil => rfl
  | cons k S ih =>
    have h := degree_cornerStrip (α := α) d w c k (f k)
    simp only [CellList.degree, List.flatMap_cons, List.map_append, List.sum_append] at ih h ⊢
    rw [ih, h, add_zero]

/-- A permutation of the doubled slots carries doubled slots and the new ones along. -/
theorem exists_perm_doubled (f : Equiv.Perm ℕ) :
    ∃ g : Equiv.Perm ℕ, ∀ a, g (2 * a) = 2 * f a ∧ g (2 * a + 1) = 2 * f a + 1 := by
  refine ⟨Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr f f), fun a => ⟨?_, ?_⟩⟩
  · rw [show 2 * a = Equiv.natSumNatEquivNat (.inl a) by simp, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    simp
  · rw [show 2 * a + 1 = Equiv.natSumNatEquivNat (.inr a) by simp, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    simp

variable (hα : α.numClosed = 0)
include hα

/-- Renaming the slots. -/
theorem cutValue_rename {l : CellList α β} (hl : l.IsNodal) (f : Equiv.Perm ℕ) :
    cutValue K d w l = ((1 : ℤ) : K) • cutValue K d w (l.map (mapSlots f)) := by
  obtain ⟨g, hg⟩ := exists_perm_doubled f
  have hcut : cut w (l.map (mapSlots f)) = (cut w l).map (mapSlots g) := by
    rw [cut, cut, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    cases x with
    | annulus c v =>
      simp only [mapSlots, cutItem, List.map_flatMap]
      refine List.flatMap_congr fun k _ => ?_
      rw [List.getElem?_map]
      cases v[k.val]? <;> simp [cornerStrip, mapSlots, (hg _).1, (hg _).2]
    | disc v => simp [mapSlots, cutItem, Function.comp_def, Prod.map, (hg _).1]
    | _ => simp [mapSlots, cutItem, (hg _).1]
  refine cutValue_eq_smul hα hl (hasWords_congr ?_) ?_ (hcut ▸ CellRelation.rename _ g)
    ?_
  · rw [List.filterMap_map]
    exact List.filterMap_congr fun x _ => by
      cases x <;> simp [mapSlots, CellItem.annulusIndex, CellItem.word, Function.comp_def, Prod.map]
  · exact (cutSign_map (fun x => by cases x <;> rfl) (fun x => CellItem.degree_mapSlots _ _ _)
      l).symm
  · rw [hcut]
    simp [CellList.degree, Function.comp_def, CellItem.degree_mapSlots]

omit hα in
/-- Exchanging neighbours. -/
theorem cutValue_exchange (pre post : CellList α β) (x y : CellItem L (Fin β.numClosed)
    (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))
    (hl : (CellList.IsNodal (pre ++ x :: y :: post))) :
    cutValue K d w (pre ++ x :: y :: post) =
      (((x.degree d * y.degree d).negOnePow : ℤ) : K) •
        cutValue K d w (pre ++ y :: x :: post) := by
  have hp : (pre ++ x :: y :: post).Perm (pre ++ y :: x :: post) :=
    (List.Perm.swap y x post).append_left pre
  by_cases hw : HasWords w (pre ++ x :: y :: post)
  · have hw' : HasWords w (pre ++ y :: x :: post) := fun c v hv => hw c v (hp.mem_iff.2 hv)
    rw [cutValue_of_hasWords hw, cutValue_of_hasWords hw']
    have hc : ∀ u v, cut (α := α) w (pre ++ u :: v :: post) =
        cut w pre ++ (cutItem w u ++ (cutItem w v ++ cut w post)) := fun u v => by
      simp [cut, List.flatMap_append]
    rw [hc, hc, chainClass_block_swap, map_smul, smul_smul, smul_smul]
    congr 1
    rw [negOnePow_cutSign_exchange pre post x y, degree_cutItem, degree_cutItem]
    by_cases hxy : cutRank x = cutRank y
    · rw [if_pos hxy]
      cases x with
      | annulus c v =>
        cases y with
        | annulus c' v' =>
          exfalso
          have hnd := hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _)
          simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex] at hnd
          obtain rfl : c = c' := Fin.ext hxy
          exact absurd (List.mem_cons_self (a := c))
            (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
        | _ => exact absurd hxy c.isLt.ne
      | _ =>
        cases y with
        | annulus c' v' => exact absurd hxy.symm c'.isLt.ne
        | _ =>
          simp only [CellItem.annulusIndex, Option.isSome_none, Bool.false_eq_true, if_false,
            mul_one]
          exact mul_comm _ _
    · rw [if_neg hxy]
      have h0 : (if x.annulusIndex.isSome then 0 else x.degree d) *
          (if y.annulusIndex.isSome then 0 else y.degree d) = 0 := by
        cases x <;> cases y <;> simp_all [cutRank, CellItem.annulusIndex]
      rw [h0, Int.negOnePow_zero, Units.val_one, Int.cast_one, mul_one]
      rcases Int.units_eq_one_or (x.degree d * y.degree d).negOnePow with e | e <;> simp [e]
  · have hw' : ¬HasWords w (pre ++ y :: x :: post) :=
      fun h => hw fun c v hv => h c v (hp.mem_iff.1 hv)
    rw [cutValue, if_neg hw, cutValue, if_neg hw', smul_zero]

/-- Moving the first slot of a disc. -/
theorem cutValue_rotate (pre post : CellList α β) (h : ℕ × Option L) (t : List (ℕ × Option L))
    (hl : CellList.IsNodal (pre ++ .disc (h :: t) :: post)) :
    cutValue K d w (pre ++ .disc (h :: t) :: post) =
      ((rotationSign (h :: t) : ℤ) : K) • cutValue K d w (pre ++ .disc (t ++ [h]) :: post) := by
  refine cutValue_eq_smul hα hl (hasWords_congr (by simp [CellItem.annulusIndex])) ?_ ?_ ?_
  · exact cutSign_replace (u := [.disc (h :: t)]) (u' := [.disc (t ++ [h])]) pre post (by simp
      [cutRank])
      (by simp [cutRank]) (by simp [CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount])
  · simpa [cut, cutItem, rotationSign] using CellRelation.rotate (d := d) (cut w pre) (cut w post)
      (Prod.map (2 * ·) id h) (t.map (Prod.map (2 * ·) id))
  · simp [cut, cutItem, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
      List.flatMap_append]

/-- Reversing an edge. -/
theorem cutValue_reverse (pre post : CellList α β) (a b : ℕ)
    (hl : CellList.IsNodal (pre ++ .edge a b :: post)) :
    cutValue K d w (pre ++ .edge a b :: post) =
      ((d.negOnePow : ℤ) : K) • cutValue K d w (pre ++ .edge b a :: post) := by
  refine cutValue_eq_smul hα hl (hasWords_congr (by simp [CellItem.annulusIndex])) ?_ ?_ ?_
  · exact cutSign_replace (u := [.edge a b]) (u' := [.edge b a]) pre post (by simp [cutRank])
      (by simp [cutRank]) (by simp [CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount])
  · simpa [cut, cutItem] using CellRelation.reverse (d := d) (cut w pre) (cut w post)
      (2 * a) (2 * b)
  · simp [cut, cutItem, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
      List.flatMap_append]

/-- Absorbing a disc with two slots. -/
theorem cutValue_absorbBivalent (pre post : CellList α β) (a b y : ℕ) (la lb : Option L)
    (h : y ≠ b)
    (hl : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post)) :
    cutValue K d w (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) =
      ((1 : ℤ) : K) •
        cutValue K d w ((pre ++ post).map (mapEnds fun x => if x = b then y else x)) := by
  have hcut : cut w ((pre ++ post).map (mapEnds fun x => if x = b then y else x)) =
      (cut w pre ++ cut w post).map (mapEnds fun x => if x = 2 * b then 2 * y else x) := by
    rw [show cut w pre ++ cut w post = cut w (pre ++ post) from (List.flatMap_append ..).symm,
      cut, cut, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    cases x with
    | annulus c v =>
      simp only [mapEnds, cutItem, List.map_flatMap]
      refine List.flatMap_congr fun k _ => ?_
      cases v[k.val]? <;> simp [cornerStrip, mapEnds]
      omega
    | _ => simp [mapEnds, cutItem]
  refine cutValue_eq_smul hα hl (hasWords_congr ?_) ?_ ?_ ?_
  · rw [List.filterMap_map]
    simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex, Option.map_none]
    congr 1 <;> exact List.filterMap_congr fun x _ => by cases x <;> rfl
  · rw [cutSign_map (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)]
    exact cutSign_replace (u := [.disc [(a, la), (b, lb)], .edge y a]) (u' := []) pre post
      (by simp [cutRank]) (by simp) (by simp [CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount])
  · rw [hcut]
    simpa [cut, cutItem] using CellRelation.absorbBivalent (d := d) (cut w pre) (cut w post)
      (2 * a) (2 * b) (2 * y) la lb (by omega)
  · rw [hcut]
    have e : ∀ (g : ℕ → ℕ) (x : CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (cutBoundary β w).numOpen)), (x.mapEnds g).degree d = x.degree d := fun g x => by
      cases x <;> rfl
    have e' : ∀ g (m : CellList α (cutBoundary β w)),
        CellList.degree (m.map (mapEnds g)) d = m.degree d := fun g m => by
      simp [CellList.degree, Function.comp_def, e]
    rw [e']
    simp [cut, cutItem, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
      List.flatMap_append]

/-- The rules for a unit at a disc. -/
theorem cutValue_discRules {c : ℤ} (pre post : CellList α β)
    (u u' : CellList α β) (hu : ∀ x ∈ u, cutRank x = β.numClosed ∧ x.annulusIndex = none)
    (hu' : ∀ x ∈ u', cutRank x = β.numClosed ∧ x.annulusIndex = none)
    (hd : c = 0 ∨ u'.degree d = u.degree d)
    (hl : CellList.IsNodal (pre ++ (u ++ post)))
    (h : CellRelation d (cut w pre ++ (cut w u ++ cut w post)) c
      (cut w pre ++ (cut w u' ++ cut w post))) :
    cutValue K d w (pre ++ (u ++ post)) = (c : K) • cutValue K d w (pre ++ (u' ++ post)) := by
  have hnil : ∀ v : CellList α β, (∀ x ∈ v, cutRank x = β.numClosed ∧ x.annulusIndex = none) →
      v.filterMap (fun x => x.annulusIndex.map fun c => (c, x.word.map Prod.snd)) = [] :=
    fun v hv => List.filterMap_eq_nil_iff.2 fun x hx => by simp [(hv x hx).2]
  have hwu : HasWords w (pre ++ (u ++ post)) ↔ HasWords w (pre ++ (u' ++ post)) :=
    hasWords_congr (by simp [List.filterMap_append, hnil u hu, hnil u' hu'])
  have hdeg : ∀ v : CellList α β, (∀ x ∈ v, cutRank x = β.numClosed ∧ x.annulusIndex = none) →
      (cut w v).degree d = v.degree d := by
    intro v hv
    induction v with
    | nil => rfl
    | cons x v ih =>
      have hx := degree_cutItem (α := α) d w x
      rw [(hv x List.mem_cons_self).2] at hx
      have e := ih fun z hz => hv z (List.mem_cons_of_mem _ hz)
      simp [CellList.degree, cut] at hx e ⊢
      rw [hx, e]
  rcases hd with rfl | hd
  · unfold cutValue
    split_ifs with h₁ h₂ h₂
    · rw [chainClass_eq_zero_of_relation_zero (hl.cut h₁ hα)
        (l' := cut w (pre ++ (u' ++ post))) (by simpa [cut, List.flatMap_append] using h)]
      simp
    · exact absurd (hwu.1 h₁) h₂
    · simp
    · simp
  · refine cutValue_eq_smul hα hl hwu ?_ (by simpa [cut, List.flatMap_append] using h) ?_
    · exact cutSign_replace pre post (fun x hx => (hu x hx).1) (fun x hx => (hu' x hx).1) hd.symm
    · have e₁ := hdeg u hu
      have e₂ := hdeg u' hu'
      simp [cut, CellList.degree, List.flatMap_append] at e₁ e₂ hd ⊢
      linarith

/-- A unit at an annulus away from the marked point becomes a unit at a corner. -/
theorem cutValue_unitAtAnnulus (pre post : CellList α β) (a b : ℕ) (la lb : Option L)
    (c : Fin β.numClosed) (v v' : List (ℕ × Option L)) (hv : v ≠ [])
    (hl : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: v') :: post)) :
    cutValue K d w
      (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: v') :: post) = 0 := by
  unfold cutValue
  split_ifs with hw
  swap
  · rfl
  have hlen : (v ++ (a, la) :: v').length = (w c).length := by
    simpa using congrArg List.length (hw c _ (by simp : CellItem.annulus c (v ++ (a,
        la) :: v') ∈ _))
  let k : Fin (w c).length := ⟨v.length, by rw [← hlen]; simp⟩
  have hk : k.val ≠ 0 := fun h => hv (List.length_eq_zero_iff.1 h)
  obtain ⟨S, S', hS⟩ := List.append_of_mem (List.mem_finRange k)
  let f : Fin (w c).length → ℕ := fun i => ((v ++ (a,
      la) :: v')[i.val]'(i.isLt.trans_eq hlen.symm)).1
  have hf : f k = a := by simp [f, k]
  have hcut : cut w (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: v') :: post)
      = (cut w pre ++ [.disc [(2 * b, lb)], .edge (2 * a) (2 * b)]) ++
        ((S.flatMap fun i => cornerStrip w c i (f i)) ++ (cornerStrip w c k a ++
          ((S'.flatMap fun i => cornerStrip w c i (f i)) ++ cut w post))) := by
    rw [show cut w (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a,
        la) :: v') :: post) =
        cut w pre ++ .disc [(2 * b, lb)] :: .edge (2 * a) (2 * b) ::
          (cutItem w (.annulus c (v ++ (a, la) :: v')) ++ cut w post) by
      simp [cut, cutItem], cutItem_annulus w hlen, hS]
    simp [List.flatMap_append, f, k]
  set R := (S.flatMap fun i => cornerStrip (α := α) w c i (f i)) ++
    ((S'.flatMap fun i => cornerStrip (α := α) w c i (f i)) ++ cut w post) with hR
  set p := some ((w c).get (prevCorner k))
  set q := some ((w c).get k)
  set j : Fin (cutBoundary β w).numOpen := cutSlot β w (.inr ⟨c, k⟩) with hj
  -- bring the strip at the corner to the edge
  have e₁ : chainClass K d (cut w
      (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: v') :: post)) =
      chainClass K d (cut w pre ++ [.disc [(2 * b, lb)], .edge (2 * a) (2 * b)] ++
        (cornerStrip w c k a ++ R)) := by
    rw [hcut, chainClass_block_swap, degree_flatMap_cornerStrip, zero_mul, Int.negOnePow_zero,
      Units.val_one, Int.cast_one]
    exact one_smul K (α := SurfaceChains K d α (cutBoundary β w)) _
  have e₂ := chainClass_block_swap (K := K) (d := d) (cut w pre ++ [.disc [(2 * b, lb)]])
    [.edge (2 * a) (2 * b)] [.disc [(2 * a + 1, p), (2 * a, q)]] (.openOut j (2 * a + 1) :: R)
  simp only [cornerStrip, List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂
  rw [e₁, e₂]
  set l₁ := cut w pre ++ .disc [(2 * b, lb)] :: .disc [(2 * a + 1, p), (2 * a, q)] ::
    .edge (2 * a) (2 * b) :: .openOut j (2 * a + 1) :: R
  set l₂ := cut w pre ++ .disc [(2 * b, lb)] :: .disc [(2 * a, q), (2 * a + 1, p)] ::
    .edge (2 * a) (2 * b) :: .openOut j (2 * a + 1) :: R with hl₂
  set l₃ := cut w pre ++ .disc [(2 * b, lb)] :: .disc [(2 * a, q), (2 * a + 1, p)] ::
    .edge (2 * b) (2 * a) :: .openOut j (2 * a + 1) :: R with hl₃
  have hs₁ : l₁.IsNodal := by
    refine (hl.cut hw hα).of_perm ?_
    rw [hcut]
    simp only [cornerStrip, List.append_assoc, List.cons_append, List.nil_append, l₁]
    refine List.Perm.append_left _ (List.Perm.cons _ ?_)
    refine (List.Perm.cons _ ((List.perm_append_comm_assoc _
      ([.disc [(2 * a + 1, p), (2 * a, q)], .openOut j (2 * a + 1)] :
        CellList α (cutBoundary β w)) _).trans (List.Perm.of_eq ?_))).trans (List.Perm.swap _ _ _)
    rfl
  have r₁ : CellRelation d l₁ 1 l₂ := by
    convert CellRelation.rotate (d := d)
      (cut w pre ++ [.disc [(2 * b, lb)]]) (.edge (2 * a) (2 * b) :: .openOut j (2 * a + 1) :: R)
      (2 * a + 1, p) [(2 * a, q)] using 1
    all_goals first
      | (simp [rotationSign]; done)
      | (simp only [l₁, l₂]; erw [List.append_assoc]; rfl)
  have hs₂ := (⟨r₁.isNodal hs₁ one_ne_zero,
      r₁.degree_eq one_ne_zero⟩ : l₂.IsNodal ∧ l₂.degree d = l₁.degree d)
  have r₂ : CellRelation d l₂ (d.negOnePow : ℤ) l₃ := by
    convert CellRelation.reverse (d := d)
      (cut w pre ++ [.disc [(2 * b, lb)], .disc [(2 * a, q), (2 * a + 1, p)]])
      (.openOut j (2 * a + 1) :: R) (2 * a) (2 * b) using 1
    all_goals (simp only [l₂, l₃]; erw [List.append_assoc]; rfl)
  have hs₃ := (⟨r₂.isNodal hs₂.1 (Units.ne_zero _), r₂.degree_eq (Units.ne_zero _)⟩ :
    l₃.IsNodal ∧ l₃.degree d = l₂.degree d)
  have r₃ := CellRelation.absorbBivalent (d := d) (cut w pre ++ [.disc [(2 * b, lb)]])
    (.openOut j (2 * a + 1) :: R) (2 * a) (2 * a + 1) (2 * b) q p (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, ← hl₃] at r₃
  have hs₄ := And.intro (r₃.isNodal hs₃.1 one_ne_zero) (r₃.degree_eq one_ne_zero)
  rw [chainClass_eq_smul hs₁ hs₂.2 r₁, chainClass_eq_smul hs₂.1 hs₃.2 r₂,
    chainClass_eq_smul hs₃.1 hs₄.2 r₃]
  have hmem : chainClass K d ((cut w pre ++ .disc [(2 * b, lb)] :: .openOut j (2 * a + 1) :: R).map
      (mapEnds fun x => if x = 2 * a + 1 then 2 * b else x)) ∈ unitCells K d w := by
    refine Submodule.subset_span ⟨(cut w pre).map (mapEnds fun x => if x = 2 * a + 1 then 2 * b
        else x),
      R.map (mapEnds fun x => if x = 2 * a + 1 then 2 * b else x), 2 * b, lb, c, k, hk, ?_⟩
    simp [mapEnds, j]
  simp only [Submodule.mkQ_apply, map_smul, (Submodule.Quotient.mk_eq_zero _).2 hmem, smul_zero]

variable (K d w)

/-- **Cutting respects the relations between cells.** -/
theorem respectsRelations_cutValue :
    RespectsRelations K d (cutValue K d w : CellList α β → _) := by
  intro l c l' hl h
  have key : cutValue K d w l = (c : K) • cutValue K d w l' := by
    cases h with
    | rename l f => exact cutValue_rename hα hl f
    | exchange pre post x y => exact cutValue_exchange pre post x y hl
    | rotate pre post a t => exact cutValue_rotate hα pre post a t hl
    | reverse pre post a b => exact cutValue_reverse hα pre post a b hl
    | absorbBivalent pre post a b y la lb h =>
      exact cutValue_absorbBivalent hα pre post a b y la lb h hl
    | absorbUnit pre post a b la lb q r hla hlast =>
      exact cutValue_discRules hα pre post [.disc [(b, lb)], .edge a b, .disc [(a, la), q, r]]
        [.disc [q, r]] (by simp [cutRank, CellItem.annulusIndex])
        (by simp [cutRank, CellItem.annulusIndex])
        (Or.inr (by simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]))
        hl (by
          simpa [cut, cutItem] using CellRelation.absorbUnit (d := d) (cut w pre) (cut w post)
            (2 * a) (2 * b) la lb (Prod.map (2 * ·) id q) (Prod.map (2 * ·) id r) hla hlast)
    | absorbUnitPair pre post a b m lb hlb =>
      exact cutValue_discRules hα pre post [.disc [(b, lb)], .edge a b, .disc [(a, some m)]]
        [.freeDisc m] (by simp [cutRank, CellItem.annulusIndex])
        (by simp [cutRank, CellItem.annulusIndex])
        (Or.inr (by simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]))
        hl (by
          simpa [cut, cutItem] using
            CellRelation.absorbUnitPair (d := d) (cut w pre) (cut w post) (2 * a) (2 * b) m lb hlb)
    | unitAtDisc pre post a b la lb v hv hla hlast =>
      exact cutValue_discRules hα pre post [.disc [(b, lb)], .edge a b, .disc ((a, la) :: v)]
        [] (by simp [cutRank, CellItem.annulusIndex]) (by simp) (Or.inl rfl)
        hl (by
          simpa [cut, cutItem] using CellRelation.unitAtDisc (d := d) (cut w pre) (cut w post)
            (2 * a) (2 * b) la lb (v.map (Prod.map (2 * ·) id)) (by simpa using hv) hla
            (by simpa using hlast))
    | unitAtAnnulus pre post a b la lb c v v' hv hla hlast =>
      rw [cutValue_unitAtAnnulus hα pre post a b la lb c v v' hv hl, Int.cast_zero, zero_smul]
  refine ⟨fun _ _ => key, fun hn => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [key, Int.cast_zero, zero_smul]
  · exact absurd ⟨h.isNodal hl hc, h.degree_eq hc⟩ hn

/-- Cutting, on chains. -/
noncomputable def cutChain :
    SurfaceChains K d α β →ₗ[K] SurfaceChains K d α (cutBoundary β w) ⧸ unitCells K d w :=
  liftChains (cutValue K d w) (respectsRelations_cutValue K d w hα)

/-- Cutting a cell. -/
theorem cutChain_chainClass {l : CellList α β} (hl : l.IsNodal) :
    cutChain K d w hα (chainClass K d l) = cutValue K d w l :=
  liftChains_chainClass _ hl

end ChainFactorization.CellList
