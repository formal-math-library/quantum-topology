/-
Units at a disc while closed boundaries are glued.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.ChainRules
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueTerm
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.GlueNormal
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Marked

/-!
# Units away from the circles still to be glued

While closed boundaries are glued, items whose slots are off their circles stay as they are.  So a
disc with a unit at it is absorbed before the gluings as after them: a unit at a disc with at least
four slots gives zero and one at a disc with three slots leaves the disc with two.

* `ChainFactorization.CellList.IsFrozen`: slots off the circles still to be glued.
* `ChainFactorization.CellList.IsFrozen.of_mem_selfGlue`: a gluing keeps this.
* `ChainFactorization.CellList.glueValue_append_left`: relations between frozen items pass through
  a series of gluings.
* `ChainFactorization.CellList.chainClass_unit_three`: forgetting a unit.
* `ChainFactorization.CellList.IsGlueState.isFrozen`: the circles of a state.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- The boundary step at a slot off some items in front does not see them. -/
theorem boundaryStep_append_left {D Q : List (CellItem L W CI OI OO)}
    (hn : (itemSlots (D ++ Q)).Nodup) (he : ((D ++ Q).flatMap ends).Nodup)
    (hD : ∀ a ∈ D.flatMap ends, a ∈ itemSlots D) {x : ℕ} (hx : x ∉ itemSlots D) :
    boundaryStep (D ++ Q) x = boundaryStep Q x := by
  have hs : itemSlots (D ++ Q) = itemSlots D ++ itemSlots Q := itemSlots_append_eq D Q
  rw [hs] at hn
  obtain ⟨-, -, hdis⟩ := List.nodup_append.1 hn
  rw [List.flatMap_append] at he
  obtain ⟨-, -, hdis'⟩ := List.nodup_append.1 he
  set y := nextSlot Q x with hy
  have hyD : y ∉ itemSlots D := fun hm => by
    by_cases hyQ : y ∈ itemSlots Q
    · exact hdis y hm y hyQ rfl
    · exact hx ((nextSlot Q).injective (nextSlot_of_notMem hyQ) ▸ hm)
  have hz : oppositeEnd Q y ∉ D.flatMap ends := fun hm => by
    by_cases hzQ : oppositeEnd Q y ∈ Q.flatMap ends
    · exact hdis' _ hm _ hzQ rfl
    · have hfix : oppositeEnd Q (oppositeEnd Q y) = oppositeEnd Q y := by
        rw [oppositeEnd_eq (g := Q)]
        exact prod_formPerm_apply_of_notMem
          (by rwa [← oppositeEnd_eq, ← List.flatMap_def])
      exact hyD ((oppositeEnd Q).injective hfix ▸ hD _ hm)
  have hnext : nextSlot (D ++ Q) = nextSlot D * nextSlot Q := by simp [nextSlot]
  have hopp : oppositeEnd (D ++ Q) = oppositeEnd D * oppositeEnd Q := by simp [oppositeEnd]
  rw [boundaryStep_apply, boundaryStep_apply, hnext, hopp, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, nextSlot_of_notMem (g := D) (a := y) hyD, oppositeEnd_eq (g := D),
    prod_formPerm_apply_of_notMem (by rwa [← List.flatMap_def])]

/-- A slot that is the one end of an item is its own opposite. -/
theorem oppositeEnd_of_ends_eq {g : List (CellItem L W CI OI OO)} (he : (g.flatMap ends).Nodup)
    {x : CellItem L W CI OI OO} (hx : x ∈ g) {a : ℕ} (ha : x.ends = [a]) :
    oppositeEnd g a = a := by
  rw [oppositeEnd_eq, prod_formPerm_apply_of_mem (by rwa [← List.flatMap_def])
    (List.mem_map.2 ⟨x, hx, ha⟩) List.mem_cons_self, List.formPerm_singleton,
    Equiv.Perm.one_apply]

/-- Items without ends do not move them. -/
theorem oppositeEnd_filter (p : CellItem L W CI OI OO → Bool)
    (hp : ∀ x, p x = false → x.flip = 1) (l : List (CellItem L W CI OI OO)) :
    oppositeEnd (l.filter p) = oppositeEnd l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [oppositeEnd] at ih ⊢
    cases hx : p x <;> simp [hx, ih, hp x]

/-- The new name of the head of an expanded slot. -/
theorem cornerRelabel_fst_of_ne {s : ℕ} {first : ℕ × Option L}
    {bl : List (ℕ × List (ℕ × Option L))} {z : ℕ × Option L} (hz : z.1 ≠ s) :
    (cornerRelabel s first bl z).1 = z.1 := by
  unfold cornerRelabel
  split <;> simp [hz]

/-- A slot that is no corner keeps its next slot when that is not the mark. -/
theorem nextSlot_insertCircle {s : ℕ} {first : ℕ × Option L}
    {bl : List (ℕ × List (ℕ × Option L))} {R : List (CellItem L W CI OI OO)}
    (hn : (itemSlots (insertCircle s first bl R)).Nodup) (hR : (itemSlots R).Nodup) {a : ℕ}
    (ha : a ∈ itemSlots R) (has : a ≠ s) (hc : a ∉ bl.map Prod.fst)
    (hnext : nextSlot R a ≠ s) :
    nextSlot (insertCircle s first bl R) a = nextSlot R a := by
  obtain ⟨x, hx, hax⟩ := mem_itemSlots.1 ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hax
  have hx' : (x.modifyWord fun w => w.flatMap (expandSlot s first bl)) ∈
      insertCircle s first bl R := List.mem_map_of_mem hx
  obtain ⟨z', hz', p, q, hpq⟩ := exists_infix_pair hz
  have hnz : nextSlot R z.1 = z'.1 := by
    rw [nextSlot_of_mem hR hx hax]
    refine formPerm_eq_of_infix (nodup_word hR hx) ⟨p.map Prod.fst, q.map Prod.fst, ?_⟩
    simpa using congrArg (List.map Prod.fst) hpq
  obtain ⟨t, ht⟩ : ∃ t, (expandSlot s first bl z').map Prod.fst = z'.1 :: t :=
    ⟨_, by rw [expandSlot, List.map_cons, cornerRelabel_fst_of_ne (hnz ▸ hnext)]⟩
  have hez : (expandSlot s first bl z).map Prod.fst = [z.1] := by
    rw [expandSlot, List.map_cons, cornerRelabel_fst_of_ne has,
      IsCircleInsertion.blockAt_of_notMem hc, List.map_nil]
  rw [hnz, nextSlot_of_mem hn hx' (by
    rw [word_modifyWord_flatMap, List.map_flatMap]
    exact List.mem_flatMap.2 ⟨z, hz, by simp [hez]⟩), word_modifyWord_flatMap]
  refine formPerm_eq_of_infix
    (by rw [← word_modifyWord_flatMap]; exact nodup_word hn hx') ?_
  refine ⟨(p.flatMap (expandSlot s first bl)).map Prod.fst,
    t ++ (q.flatMap (expandSlot s first bl)).map Prod.fst, ?_⟩
  rw [← List.map_append, ← List.flatMap_append, ← hpq]
  simp [List.flatMap_append, hez, ht]

/-- Two lists with the same word at a slot and the same ends at the next one step alike there. -/
theorem boundaryStep_eq_of_mem {g g' : List (CellItem L W CI OI OO)}
    (he : (g.flatMap ends).Nodup) (he' : (g'.flatMap ends).Nodup)
    {y : ℕ} (hnext : nextSlot g' y = nextSlot g y) (hy : y ∈ itemSlots g)
    (hends : ∀ e ∈ g, nextSlot g y ∈ e.ends → ∃ e' ∈ g', e'.ends = e.ends)
    (hperm : (g.flatMap ends).Perm (itemSlots g)) :
    boundaryStep g' y = boundaryStep g y := by
  have hz : nextSlot g y ∈ itemSlots g := by
    by_contra hc
    exact hc (by rwa [(nextSlot g).injective (nextSlot_of_notMem hc)])
  obtain ⟨e, hm, hze⟩ := List.mem_flatMap.1 (hperm.mem_iff.2 hz)
  obtain ⟨e', hm', ee⟩ := hends e hm hze
  rw [boundaryStep_apply, boundaryStep_apply, hnext, oppositeEnd_eq, oppositeEnd_eq,
    prod_formPerm_apply_of_mem (by rwa [← List.flatMap_def]) (List.mem_map.2 ⟨e', hm', ee⟩) hze,
    prod_formPerm_apply_of_mem (by rwa [← List.flatMap_def]) (List.mem_map.2 ⟨e, hm, rfl⟩) hze]

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- A closed boundary that is found is an item. -/
theorem closedIn_mem_of_lookup {g : List (PairItem α β γ)} {c : Fin α.numClosed ⊕ Fin β.numClosed}
    {s : ℕ} (h : (g.filterMap CellItem.closedInIndex).lookup c = some s) :
    CellItem.closedIn c s ∈ g := by
  have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
  obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 h
  obtain ⟨y, hy, hys⟩ := List.mem_filterMap.1
    (show (c, s) ∈ g.filterMap CellItem.closedInIndex by simp [hl])
  cases y <;> simp [CellItem.closedInIndex] at hys
  obtain ⟨rfl, rfl⟩ := hys
  exact hy

/-- The circle through a slot is what gluing reads. -/
theorem circleCorners_eq_of_ends_perm {g : List (PairItem α β γ)}
    (he : (g.flatMap CellItem.ends).Perm (itemSlots g)) {s : ℕ} {C : List ℕ}
    (hC : IsCircleList (boundaryStep g) s C) (hs : s ∈ itemSlots g) :
    circleCorners g s = C := by
  have h := isCircleList_takeWhile (f := boundaryStep g) hs
    fun a ha => boundaryStep_mem_of_ends_perm he ha
  have hlen : (itemSlots g).length = (g.flatMap CellItem.word).length := by simp [itemSlots]
  rw [hlen] at h
  exact IsCircleList.eq h hC

/-- **The slots `X` are frozen** while the boundaries `cs` are glued: their circles avoid `X`, the
annuli of `cs` and each other. -/
structure IsFrozen (cs : List (Fin β.numClosed)) (g : List (PairItem α β γ)) (X : List ℕ) :
    Prop where
  nodup_slots : (itemSlots g).Nodup
  circles : ∀ c ∈ cs, ∀ s, CellItem.closedIn (.inr c) s ∈ g →
    ∃ C, IsCircleList (boundaryStep g) s C ∧ ∀ y ∈ C, y ∈ itemSlots g ∧ y ∉ X ∧
      ∀ c' ∈ cs, (∀ w, CellItem.annulus (.inr c') w ∈ g → y ∉ w.map Prod.fst) ∧
        (CellItem.closedIn (.inr c') y ∈ g → c' = c)

/-- **A gluing keeps frozen slots frozen.** -/
theorem IsFrozen.of_mem_selfGlue {d : ℤ} {c : Fin β.numClosed} {cs : List (Fin β.numClosed)}
    {g : List (PairItem α β γ)} {X : List ℕ} (h : IsFrozen (c :: cs) g X)
    {t : ℤ × List (PairItem α β γ)} (ht : t ∈ selfGlue d c g) : IsFrozen cs t.2 X := by
  have hr : IsGlueReady c g := by
    by_contra hr
    simp [selfGlue, hr] at ht
  rw [selfGlue, if_pos hr] at ht
  by_cases hc : ∀ y ∈ g, y.annulusIndex ≠ some (.inr c)
  · simp [glueClosed_eq_nil d g hc] at ht
  obtain ⟨A, w, B, hg, hAB⟩ := exists_eq_append_annulus hr.nodup_annulus hc
  have hA : ∀ y ∈ A, y.annulusIndex ≠ some (.inr c) := fun y hy => hAB y (by simp [hy])
  cases hs : (g.filterMap CellItem.closedInIndex).lookup (Sum.inr c) with
  | none => simp [glueClosed, hs] at ht
  | some s =>
  rcases w with _ | ⟨first, rest⟩
  · rw [hg, glueClosed_eq_insertAnnulus d _ hA] at ht
    obtain ⟨u, hu, -⟩ := List.mem_map.1 ht
    simp [insertAnnulus] at hu
  have hclosed := closedIn_mem_of_lookup hs
  obtain ⟨C, hC, hCoff⟩ := h.circles c List.mem_cons_self s hclosed
  have hsg : s ∈ itemSlots g := (hCoff s hC.self_mem).1
  have hCeq := hr.circleCorners_eq_of_isCircleList hsg hC
  have hperm : (itemSlots g).Perm ((first :: rest).map Prod.fst ++ itemSlots (A ++ B)) := by
    have e : g.Perm (.annulus (.inr c) (first :: rest) :: (A ++ B)) :=
      hg ▸ List.perm_middle
    simpa [itemSlots, CellItem.word] using (e.flatMap_right CellItem.word).map Prod.fst
  obtain ⟨hwn, hABn, hdis⟩ := List.nodup_append.1 (hperm.nodup_iff.1 h.nodup_slots)
  have hCw : ∀ x ∈ C, x ∉ (first :: rest).map Prod.fst := fun x hx =>
    ((hCoff x hx).2.2 c List.mem_cons_self).1 _ (hg ▸ by simp)
  have hmem := List.mem_map_of_mem (f := Prod.snd) ht
  rw [show glueClosed d g c (0, g) =
      glueClosed d g c (0, A ++ .annulus (.inr c) (first :: rest) :: B) by rw [← hg],
    map_snd_glueClosed d hs hA (hCeq.symm ▸ hC.nodup)
      (fun x hx hm => hCw x (hCeq ▸ hx) (List.mem_cons_of_mem _ hm)) hABn] at hmem
  obtain ⟨pieces, hp, hterm⟩ := List.mem_map.1 hmem
  have hlen : pieces.length = (circleCorners g s).length := by
    rw [length_of_mem_distributions hp, List.length_map]
  set bl := (circleCorners g s).zip pieces with hbl
  set R := (A ++ B).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c) with hRdef
  have hkeys : bl.map Prod.fst = C := (List.map_fst_zip hlen.ge).trans hCeq
  have hflat : bl.flatMap Prod.snd = rest := by
    rw [hbl, List.flatMap, List.map_snd_zip hlen.le, (mem_distributions.1 hp).2]
  have hRsub : R.Sublist (A ++ B) := List.filter_sublist
  have hRn : (itemSlots R).Nodup := hABn.sublist ((hRsub.flatMap _).map _)
  have hRg : ∀ y ∈ R, y ∈ g := fun y hy => hg ▸ (List.perm_middle.mem_iff.2
    (List.mem_cons_of_mem _ (hRsub.mem hy)))
  have hRdis : ∀ a ∈ (first :: rest).map Prod.fst, a ∉ itemSlots R :=
    fun a ha hm => hdis a ha a (((hRsub.flatMap _).map _).mem hm) rfl
  have hCR : ∀ x ∈ C, x ∈ itemSlots R := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_itemSlots.1
      ((List.mem_append.1 (hperm.mem_iff.1 (hCoff x hx).1)).resolve_left (hCw x hx))
    refine mem_itemSlots.2 ⟨y, List.mem_filter.2 ⟨hy, ?_⟩, hxy⟩
    cases y <;> simp [CellItem.word] at hxy <;> simp [CellItem.closedInIndex, bne]
  have hn' : (itemSlots t.2).Nodup := by
    rw [← hterm]
    refine (itemSlots_insertCircle_perm (hkeys ▸ hC.nodup) hRn (fun x hx => hCR x (hkeys ▸ hx))
      (hkeys ▸ hC.self_mem)).nodup_iff.2 ?_
    obtain ⟨hfirst, hrestn⟩ := List.nodup_cons.1 (List.map_cons ▸ hwn)
    rw [hflat, List.nodup_append]
    refine ⟨hRn.map_on fun a ha b hb e => ?_, hrestn, fun a ha b hb e => ?_⟩
    · unfold renameMark at e
      have hne : ∀ v ∈ itemSlots R, v ≠ first.1 := fun v hv e => hRdis v (by simp [e]) hv
      split_ifs at e with h₁ h₂ h₂
      · rw [h₁, h₂]
      · exact absurd e.symm (hne b hb)
      · exact absurd e (hne a ha)
      · exact e
    · subst e
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      unfold renameMark at hb
      split_ifs at hb
      · exact hfirst hb
      · exact hRdis v (List.mem_cons_of_mem _ hb) hv
  refine ⟨hn', fun c' hc' s' hs' => ?_⟩
  rw [← hterm] at hs' ⊢
  obtain ⟨y₀, hy₀, e₀⟩ := List.mem_map.1 hs'
  cases y₀ <;> simp [CellItem.modifyWord] at e₀
  obtain ⟨rfl, rfl⟩ := e₀
  rename_i s'
  have hne : c' ≠ c := fun e => by
    have := (List.mem_filter.1 hy₀).2
    subst e
    simp [CellItem.closedInIndex, (bne_some_inr_false _ _).2] at this
  obtain ⟨C', hC', hC'off⟩ := h.circles c' (List.mem_cons_of_mem _ hc') s' (hRg _ hy₀)
  have hsC' : s ∉ C' := fun hm =>
    hne (((hC'off s hm).2.2 c List.mem_cons_self).2 hclosed).symm
  have hends : (g.flatMap CellItem.ends).Nodup := hr.ends_perm.nodup_iff.2 h.nodup_slots
  have hfacts : ∀ y ∈ C', y ∈ itemSlots R ∧ y ∉ C ∧ y ∉ (first :: rest).map Prod.fst := by
    intro y hy
    have hyw : y ∉ (first :: rest).map Prod.fst :=
      ((hC'off y hy).2.2 c List.mem_cons_self).1 _ (hg ▸ by simp)
    refine ⟨?_, fun hyC => hsC' ?_, hyw⟩
    · have hyAB := (List.mem_append.1 (hperm.mem_iff.1 (hC'off y hy).1)).resolve_left hyw
      obtain ⟨x, hx, hxy⟩ := mem_itemSlots.1 hyAB
      refine mem_itemSlots.2 ⟨x, List.mem_filter.2 ⟨hx, ?_⟩, hxy⟩
      cases x <;> simp [CellItem.word] at hxy <;> simp [CellItem.closedInIndex, bne]
    · exact (hC.forall_mem (P := fun z => z ∈ C' ↔ s ∈ C') Iff.rfl (fun z hz =>
        ⟨fun hm => hz.1 (hC'.mem_of_apply_mem hm), fun hm => hC'.apply_mem (hz.2 hm)⟩) y hyC).1 hy
  have hopp : oppositeEnd R = oppositeEnd g := by
    rw [hRdef, oppositeEnd_filter _ (fun x hx => ?_), hg]
    · simp [oppositeEnd, CellItem.flip]
    · cases x <;> first
        | rfl
        | exact absurd hx (by simp [CellItem.closedInIndex, bne])
  have hstep : ∀ y ∈ C', boundaryStep (insertCircle s first bl R) y = boundaryStep g y := by
    intro y hy
    obtain ⟨hyR, hyC, -⟩ := hfacts y hy
    obtain ⟨x, hx, hxy⟩ := mem_itemSlots.1 hyR
    have hnext : nextSlot R y = nextSlot g y := by
      rw [nextSlot_of_mem hRn hx hxy, nextSlot_of_mem h.nodup_slots (hRg x hx) hxy]
    have hns : nextSlot R y ≠ s := fun e => hsC' <| by
      have := hC'.apply_mem hy
      rwa [boundaryStep_apply, ← hnext, e, oppositeEnd_of_ends_eq hends hclosed rfl] at this
    rw [boundaryStep_apply, boundaryStep_apply, IsCircleInsertion.oppositeEnd_insertCircle
        (e := Sum.inr c) (rest := rest) (ci := Sum.inr c), IsSplitGlue.oppositeEnd_eq, hopp,
      nextSlot_insertCircle (hterm ▸ hn') hRn hyR (fun e : y = s => hsC' (e ▸ hy))
        (by rwa [hkeys]) hns, hnext]
  refine ⟨C', hC'.congr hstep, fun y hy => ?_⟩
  obtain ⟨hyR, hyC, hyw⟩ := hfacts y hy
  have hys : y ≠ s := fun e => hsC' (e ▸ hy)
  refine ⟨?_, (hC'off y hy).2.1, fun c'' hc'' => ⟨fun u hu hyu => ?_, fun hm => ?_⟩⟩
  · obtain ⟨x, hx, hxy⟩ := mem_itemSlots.1 hyR
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxy
    refine mem_itemSlots.2 ⟨_, List.mem_map_of_mem hx, ?_⟩
    rw [word_modifyWord_flatMap, List.map_flatMap]
    exact List.mem_flatMap.2 ⟨z, hz, by simp [expandSlot, cornerRelabel_fst_of_ne hys]⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hu
    cases x <;> simp [CellItem.modifyWord] at e
    obtain ⟨rfl, rfl⟩ := e
    rename_i w₀
    rw [List.map_flatMap] at hyu
    obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.1 hyu
    rw [expandSlot, List.map_cons, List.mem_cons] at hyz
    rcases hyz with e | hyz
    · by_cases hzs : z.1 = s
      · unfold cornerRelabel at e
        split at e
        · exact hyw (by simp [e, hzs])
        · exact hys (e.trans hzs)
      · rw [cornerRelabel_fst_of_ne hzs] at e
        exact ((hC'off y hy).2.2 c'' (List.mem_cons_of_mem _ hc'')).1 _ (hRg _ hx)
          (e ▸ List.mem_map_of_mem hz)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hyz
      exact hyw (List.mem_cons_of_mem _
        (List.mem_map_of_mem (hflat ▸ mem_flatMap_of_mem_blockAt hv)))
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    cases x <;> simp [CellItem.modifyWord] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ((hC'off _ hy).2.2 c'' (List.mem_cons_of_mem _ hc'')).2 (hRg _ hx)

/-- An insertion off some items in front leaves them, with the degree of the block and theirs in
the exponent. -/
theorem insertAnnulus_append_left (d : ℤ) {g₀ : List (PairItem α β γ)} {c : Fin β.numClosed}
    {w : List (ℕ × Option L)} {D Q : List (PairItem α β γ)}
    (hD : ∀ y ∈ D, y.closedInIndex = none)
    (hoff : ∀ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ x ∈ circleCorners g₀ s, x ∉ itemSlots D) :
    insertAnnulus d g₀ c w (D ++ Q) = (insertAnnulus d g₀ c w Q).map fun t =>
      (((w.length : ℤ) - 1) * itemsDegree d D + t.1, D ++ t.2) := by
  unfold insertAnnulus
  cases hl : (g₀.filterMap CellItem.closedInIndex).lookup (Sum.inr c) with
  | none => rfl
  | some s =>
  cases w with
  | nil => rfl
  | cons first rest =>
  simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun pieces hp => ?_
  obtain ⟨-, hflat⟩ := mem_distributions.1 hp
  have hlen : pieces.length = (circleCorners g₀ s).length := by
    rw [length_of_mem_distributions hp, List.length_map]
  set bl := (circleCorners g₀ s).zip pieces with hbl
  have hkey : ∀ b ∈ bl, b.1 ∈ circleCorners g₀ s := fun b hb => (List.of_mem_zip hb).1
  have hfold : ∀ bs : List (ℕ × List (ℕ × Option L)), (∀ b ∈ bs, b.1 ∉ itemSlots D) →
      bs.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, D ++ Q) =
        (((bs.flatMap Prod.snd).length : ℤ) * itemsDegree d D +
            (bs.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
              (0, Q)).1,
          D ++ (bs.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
            (0, Q)).2) := fun bs hbs => by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldr_cons, ih fun a ha => hbs a (List.mem_cons_of_mem _ ha), List.foldr_cons]
      simp only
      rw [insertAfter_append_right d b.2 fun y hy hm => hbs b List.mem_cons_self
        (mem_itemSlots.2 ⟨y, hy, hm⟩)]
      simp only [List.flatMap_cons, List.length_append, Nat.cast_add]
      exact Prod.ext (by ring) rfl
  have hb : ∀ b ∈ bl, b.1 ∉ itemSlots D := fun b hb => hoff s hl _ (hkey b hb)
  rw [hfold bl hb, show bl.flatMap Prod.snd = rest by
    rw [hbl, List.flatMap, List.map_snd_zip hlen.le, hflat]]
  refine Prod.ext (by simp) ?_
  simp only [List.filter_append, List.map_append]
  refine congrArg (· ++ _) ?_
  rw [List.filter_eq_self.2 fun y hy => by simp [hD y hy]; rfl]
  refine (List.map_congr_left fun y hy => y.modifyWord_eq_self ?_).trans (List.map_id D)
  refine (List.map_congr_left fun z hz => ?_).trans (List.map_id _)
  have hk : z.1 ∉ bl.map Prod.fst := fun hm => by
    obtain ⟨b, hbm, e⟩ := List.mem_map.1 hm
    exact hb b hbm (e ▸ mem_itemSlots.2 ⟨y, hy, List.mem_map_of_mem hz⟩)
  rw [cornerLabels_lookup_eq_none hk]
  rfl

section Front

variable {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M] {d : ℤ}
  {F₀ : List (PairItem α β γ) → M} {D D' : List (PairItem α β γ)} {a : K}

/-- **A relation between frozen items passes through gluing.** -/
theorem glueValue_append_left (hdeg : itemsDegree d D' = itemsDegree d D)
    (hidx : ∀ y ∈ D ++ D', y.closedInIndex = none ∧ y.annulusIndex = none)
    (hsub : ∀ x ∈ itemSlots D', x ∈ itemSlots D) (hn' : (itemSlots D').Nodup)
    (he : ∀ x ∈ D.flatMap CellItem.ends, x ∈ itemSlots D)
    (he' : ∀ x ∈ D'.flatMap CellItem.ends, x ∈ itemSlots D')
    (hperm : (itemSlots D ++ D'.flatMap CellItem.ends).Perm
      (D.flatMap CellItem.ends ++ itemSlots D'))
    (hF : ∀ Q, (itemSlots (D ++ Q)).Nodup → F₀ (D ++ Q) = a • F₀ (D' ++ Q)) :
    ∀ (cs : List (Fin β.numClosed)) (Q : List (PairItem α β γ)),
      IsFrozen cs (D ++ Q) (itemSlots D) →
      glueValue K d F₀ cs (D ++ Q) = a • glueValue K d F₀ cs (D' ++ Q) := by
  intro cs
  induction cs with
  | nil => exact fun Q h => hF Q h.nodup_slots
  | cons c cs ih =>
  intro Q h
  have hn := h.nodup_slots
  rw [itemSlots_append_eq, List.nodup_append] at hn
  obtain ⟨hnD, hnQ, hdisj⟩ := hn
  have hn₂ : (itemSlots (D' ++ Q)).Nodup := by
    rw [itemSlots_append_eq, List.nodup_append]
    exact ⟨hn', hnQ, fun x hx y hy => hdisj x (hsub x hx) y hy⟩
  have hends : ((D ++ Q).flatMap CellItem.ends).Perm (itemSlots (D ++ Q)) ↔
      ((D' ++ Q).flatMap CellItem.ends).Perm (itemSlots (D' ++ Q)) := by
    simp only [List.perm_iff_count, List.flatMap_append, itemSlots_append_eq, List.count_append]
    have hc := hperm.count_eq
    simp only [List.count_append] at hc
    constructor <;> intro hq x <;> have h₁ := hq x <;> have h₂ := hc x <;> omega
  have hfm : ∀ {B : Type} (φ : PairItem α β γ → Option B), (∀ y ∈ D ++ D', φ y = none) →
      (D ++ Q).filterMap φ = Q.filterMap φ ∧ (D' ++ Q).filterMap φ = Q.filterMap φ :=
    fun φ hφ => ⟨by rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 fun y hy =>
      hφ y (List.mem_append_left _ hy), List.nil_append], by
      rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 fun y hy =>
        hφ y (List.mem_append_right _ hy), List.nil_append]⟩
  obtain ⟨hann, hann'⟩ := hfm CellItem.annulusIndex fun y hy => (hidx y hy).2
  obtain ⟨hclo, hclo'⟩ := hfm CellItem.closedInIndex fun y hy => (hidx y hy).1
  -- both lists read the same circles
  have hcirc : ((D ++ Q).flatMap CellItem.ends).Perm (itemSlots (D ++ Q)) →
      ∀ s, (Q.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
        circleCorners (D' ++ Q) s = circleCorners (D ++ Q) s ∧
          ∀ x ∈ circleCorners (D ++ Q) s, x ∉ itemSlots D := by
    intro hp s hs
    obtain ⟨C, hC, hCoff⟩ := h.circles c List.mem_cons_self s
      (closedIn_mem_of_lookup (hclo.symm ▸ hs))
    have hCD : ∀ x ∈ C, x ∉ itemSlots D := fun x hx => (hCoff x hx).2.1
    have hsQ : s ∈ itemSlots Q := by
      have := (hCoff s hC.self_mem).1
      rw [itemSlots_append_eq, List.mem_append] at this
      exact this.resolve_left (hCD s hC.self_mem)
    have e : ∀ x ∈ C, boundaryStep (D' ++ Q) x = boundaryStep (D ++ Q) x := fun x hx => by
      rw [boundaryStep_append_left hn₂ ((hends.1 hp).nodup_iff.2 hn₂) he'
          (fun hm => hCD x hx (hsub x hm)),
        boundaryStep_append_left h.nodup_slots (hp.nodup_iff.2 h.nodup_slots) he (hCD x hx)]
    rw [circleCorners_eq_of_ends_perm hp hC (by simp [itemSlots_append_eq, hsQ]),
      circleCorners_eq_of_ends_perm (hends.1 hp) (hC.congr e)
        (by simp [itemSlots_append_eq, hsQ])]
    exact ⟨rfl, hCD⟩
  have hmem : ∀ {i : Fin γ.numClosed ⊕ Fin β.numClosed} {w} {E : List (PairItem α β γ)},
      (∀ y ∈ E, y ∈ D ++ D') → CellItem.annulus i w ∈ E ++ Q → CellItem.annulus i w ∈ Q :=
    fun hE hm => (List.mem_append.1 hm).resolve_left fun hm' => by
      simpa [CellItem.annulusIndex] using (hidx _ (hE _ hm')).2
  have hready : IsGlueReady c (D ++ Q) ↔ IsGlueReady c (D' ++ Q) := by
    constructor <;> intro hr
    · refine ⟨hn₂, hends.1 hr.ends_perm, by rw [hann', ← hann]; exact hr.nodup_annulus,
        by rw [hclo', ← hclo]; exact hr.nodup_closedIn, fun s w hs hw => ?_⟩
      rw [hclo'] at hs
      rw [(hcirc hr.ends_perm s hs).1]
      exact hr.disjoint s w (by rwa [hclo]) (List.mem_append_right _
        (hmem (fun y hy => List.mem_append_right _ hy) hw))
    · have hp := hends.2 hr.ends_perm
      refine ⟨h.nodup_slots, hp, by rw [hann, ← hann']; exact hr.nodup_annulus,
        by rw [hclo, ← hclo']; exact hr.nodup_closedIn, fun s w hs hw => ?_⟩
      rw [hclo] at hs
      rw [← (hcirc hp s hs).1]
      exact hr.disjoint s w (by rwa [hclo']) (List.mem_append_right _
        (hmem (fun y hy => List.mem_append_left _ hy) hw))
  rw [glueValue_cons, glueValue_cons]
  by_cases hr : IsGlueReady c (D ++ Q)
  swap
  · rw [selfGlue, selfGlue, if_neg hr, if_neg fun h' => hr (hready.2 h')]
    simp
  have hDann : ∀ {E : List (PairItem α β γ)}, (∀ y ∈ E, y ∈ D ++ D') →
      ∀ y ∈ E, y.annulusIndex ≠ some (.inr c) := fun hE y hy e => by
    simp [(hidx y (hE y hy)).2] at e
  by_cases hc : ∀ y ∈ Q, y.annulusIndex ≠ some (.inr c)
  · rw [selfGlue, selfGlue, if_pos hr, if_pos (hready.1 hr), glueClosed_eq_nil,
      glueClosed_eq_nil]
    · simp
    · intro y hy
      exact (List.mem_append.1 hy).elim (hDann (fun z hz => List.mem_append_right _ hz) y) (hc y)
    · intro y hy
      exact (List.mem_append.1 hy).elim (hDann (fun z hz => List.mem_append_left _ hz) y) (hc y)
  obtain ⟨A, w, B, hQ, hAB⟩ := exists_eq_append_annulus (hann ▸ hr.nodup_annulus) hc
  subst hQ
  have hA : ∀ y ∈ A, y.annulusIndex ≠ some (.inr c) := fun y hy =>
    hAB y (List.mem_append_left _ hy)
  set T := insertAnnulus d (D ++ (A ++ .annulus (.inr c) w :: B)) c w (A ++ B) with hT
  set k := ((w.length : ℤ) - 1) * (itemsDegree d D + itemsDegree d A + 1) +
    ((w.length : ℤ) - 1) * itemsDegree d D with hk
  have hexp : ∀ E : List (PairItem α β γ), itemsDegree d (E ++ A) =
      itemsDegree d E + itemsDegree d A := fun E => by simp [itemsDegree]
  have hdis : ∀ s, ((D ++ (A ++ .annulus (.inr c) w :: B)).filterMap
      CellItem.closedInIndex).lookup (.inr c) = some s →
        ∀ x ∈ circleCorners (D ++ (A ++ .annulus (.inr c) w :: B)) s, x ∉ itemSlots D :=
    fun s hs => (hcirc hr.ends_perm s (hclo ▸ hs)).2
  have e₁ : selfGlue d c (D ++ (A ++ .annulus (.inr c) w :: B)) =
      T.map fun t => (k + t.1, D ++ t.2) := by
    rw [selfGlue, if_pos hr]
    conv_lhs => arg 4; rw [← List.append_assoc]
    rw [glueClosed_eq_insertAnnulus d _ (fun y hy => (List.mem_append.1 hy).elim
        (hDann (fun z hz => List.mem_append_left _ hz) y) (hA y)), List.append_assoc,
      insertAnnulus_append_left d (fun y hy => (hidx y (List.mem_append_left _ hy)).1) hdis,
      List.map_map]
    exact List.map_congr_left fun t _ => Prod.ext (by simp [hk, hexp]; ring) rfl
  have e₂ : selfGlue d c (D' ++ (A ++ .annulus (.inr c) w :: B)) =
      T.map fun t => (k + t.1, D' ++ t.2) := by
    have hg₀ : ∀ g, insertAnnulus d (D' ++ (A ++ .annulus (.inr c) w :: B)) c w g =
        insertAnnulus d (D ++ (A ++ .annulus (.inr c) w :: B)) c w g := fun g => by
      unfold insertAnnulus
      rw [hclo, hclo']
      cases hl : ((A ++ CellItem.annulus (Sum.inr c) w :: B).filterMap
          CellItem.closedInIndex).lookup (Sum.inr c) with
      | none => rfl
      | some s =>
      cases w with
      | nil => rfl
      | cons first rest =>
      obtain ⟨hCeq, hoff⟩ := hcirc hr.ends_perm s hl
      have hroom : ∀ x ∈ circleCorners (D ++ (A ++ .annulus (.inr c) (first :: rest) :: B)) s,
          ∀ E : List (PairItem α β γ), (∀ z ∈ itemSlots E, z ∈ itemSlots D) →
            (E ++ (A ++ .annulus (.inr c) (first :: rest) :: B)).any
                (fun y => y.isStable && y.word.any fun z => z.1 = x) =
              (A ++ .annulus (.inr c) (first :: rest) :: B).any
                fun y => y.isStable && y.word.any fun z => z.1 = x := fun x hx E hE => by
        rw [List.any_append, List.any_eq_false.2 fun y hy => ?_, Bool.false_or]
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, not_and, not_exists]
        exact fun _ z hz e => hoff x hx
          (hE x (mem_itemSlots.2 ⟨y, hy, e ▸ List.mem_map_of_mem hz⟩))
      simp only [hCeq]
      rw [List.map_congr_left fun x hx =>
        (hroom x hx D' hsub).trans (hroom x hx D fun z hz => hz).symm]
    rw [selfGlue, if_pos (hready.1 hr)]
    conv_lhs => arg 4; rw [← List.append_assoc]
    rw [glueClosed_eq_insertAnnulus d _ (fun y hy => (List.mem_append.1 hy).elim
        (hDann (fun z hz => List.mem_append_right _ hz) y) (hA y)), List.append_assoc, hg₀,
      insertAnnulus_append_left d (fun y hy => (hidx y (List.mem_append_right _ hy)).1)
        (fun s hs x hx hm => hdis s hs x hx (hsub x hm)), List.map_map]
    exact List.map_congr_left fun t _ => Prod.ext (by simp [hk, hexp, hdeg]; ring) rfl
  rw [e₁, e₂]
  refine signedSum_forall₂ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun t ht => ?_)))
  dsimp only
  rw [ih t.2 (h.of_mem_selfGlue (t := (k + t.1, D ++ t.2))
    (e₁ ▸ List.mem_map.2 ⟨t, ht, rfl⟩)), smul_comm]

end Front

/-- A surface stays one when a unit is put at a disc with two slots. -/
theorem IsNodal.unit_front {q r : ℕ × Option L} {rest : CellList α β} {a b : ℕ}
    (h : IsNodal (.disc [q, r] :: rest : CellList α β)) (hab : a ≠ b)
    (ha : a ∉ slots (.disc [q, r] :: rest : CellList α β))
    (hb : b ∉ slots (.disc [q, r] :: rest : CellList α β)) :
    IsNodal (.disc [(b, r.2)] :: .edge a b :: .disc [(a, r.2), q, r] :: rest :
      CellList α β) := by
  obtain ⟨q, lq⟩ := q
  obtain ⟨r, lr⟩ := r
  set l : CellList α β := .disc [(q, lq), (r, lr)] :: rest with hl
  have h2 := h.map_shift
  have hs := h2.split_front (mk := CellItem.disc) (.inl fun _ => rfl)
    (w := [(q + 2, lq), (r + 2, lr)]) (v := [(0, lr)])
    (V := [(q + 2, lq), (r + 2, lr)]) (U := []) (by simp)
    (by rw [List.append_nil])
    (by simp [lastBrane]) (rest := rest.map (CellItem.mapSlots (· + 2)))
    (by
      intro x hx
      simp only [slots, List.flatMap_cons, CellItem.word, List.map_append, List.mem_append] at hx
      rcases hx with hx | hx
      · simp at hx
        omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
        obtain ⟨y₀, -, rfl⟩ := List.mem_map.1 hy
        cases y₀ <;> simp [CellItem.mapSlots, CellItem.word] at hzy <;>
          obtain ⟨u, v, -, rfl⟩ := hzy <;> exact Nat.le_add_left 2 u)
  have hinj : Set.InjOn (fun n => if n = 0 then b else if n = 1 then a else n - 2)
      {n | n ∈ 0 :: 1 :: l.slots.map (· + 2)} := by
    intro x hx y hy e
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_map] at hx hy
    rcases hx with rfl | rfl | ⟨x, hx, rfl⟩ <;> rcases hy with rfl | rfl | ⟨y, hy, rfl⟩ <;>
      simp at e <;> (try rfl) <;> (try subst e) <;>
      first
        | exact absurd rfl hab
        | exact absurd hx hb
        | exact absurd hy hb
        | exact absurd hx ha
        | exact absurd hy ha
        | omega
  obtain ⟨f, hf⟩ := exists_perm_eqOn (List.finite_toSet _) hinj
  have hf0 : f 0 = b := by simpa using hf 0 (by simp)
  have hf1 : f 1 = a := by simpa using hf 1 (by simp)
  have hfn : ∀ n ∈ l.slots, f (n + 2) = n := fun n hn => by
    simpa using hf (n + 2)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨n, hn, rfl⟩)))
  have hrest : (rest.map (CellItem.mapSlots (· + 2))).map (CellItem.mapSlots f) = rest := by
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id rest)
    rw [Function.comp_apply, CellItem.mapSlots_mapSlots]
    refine (CellItem.mapSlots_eq_of_eq (g := id) x (fun z hz => ?_) fun e he => ?_).trans
      (by cases x <;> simp [CellItem.mapSlots])
    · exact hfn _ (List.mem_map_of_mem (List.mem_flatMap.2
        ⟨x, by simp [hl, hx], hz⟩))
    · exact hfn _ (h.end_mem_slots (x := x) (by simp [hl, hx]) he)
  have hfq : f (q + 2) = q ∧ f (r + 2) = r :=
    ⟨hfn _ (by simp [hl, slots, CellItem.word]), hfn _ (by simp [hl, slots, CellItem.word])⟩
  have h3 := hs.map_slots f
  simp only [List.map_cons, CellItem.mapSlots, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil, Prod.map_apply, id_eq, lastBrane, List.getLast?_cons_cons,
    List.getLast?_singleton, Option.bind_some, hf0, hf1, hfq.1, hfq.2, hrest] at h3
  have h4 : IsNodal (([.disc [(b, lr)]] : CellList α β) ++
      .edge b a :: .disc ([(q, lq), (r, lr)] ++ [(a, lr)]) :: rest) :=
    h3.of_perm ((List.Perm.swap _ _ _).cons _)
  have h5 := h4.reverse
  exact IsNodal.rotate_append (pre := [.disc [(b, lr)], .edge a b]) (u := [(q, lq), (r, lr)])
    (v := [(a, lr)]) h5

/-- **Forgetting a unit at a disc with three slots** in the chain of any list whose new slots are
fresh. -/
theorem chainClass_unit_three {K : Type v} [CommRing K] {d : ℤ} {rest : CellList α β} {a b : ℕ}
    {q r : ℕ × Option L} (hab : a ≠ b) (ha : a ∉ slots (.disc [q, r] :: rest : CellList α β))
    (hb : b ∉ slots (.disc [q, r] :: rest : CellList α β)) :
    chainClass K d
        (.disc [(b, r.2)] :: .edge a b :: .disc [(a, r.2), q, r] :: rest : CellList α β) =
      chainClass K d (.disc [q, r] :: rest : CellList α β) := by
  have rel := CellRelation.absorbUnit (d := d) ([] : CellList α β) rest a b r.2 r.2 q r
    rfl rfl
  rw [List.nil_append, List.nil_append] at rel
  by_cases hS : IsNodal (.disc [q, r] :: rest : CellList α β)
  · have e := chainClass_eq_of_relation K d (hS.unit_front hab ha hb) rel
    rw [Int.cast_one] at e
    exact e.trans (one_smul K (α := SurfaceChains K d α β) _)
  · rw [chainClass_eq_zero hS,
      chainClass_eq_zero fun hL => hS (rel.isNodal hL one_ne_zero)]

/-- The order of the items does not matter to being frozen. -/
theorem IsFrozen.perm {cs : List (Fin β.numClosed)} {g g' : List (PairItem α β γ)} {X : List ℕ}
    (h : IsFrozen cs g X) (hp : g.Perm g') (he : (g.flatMap CellItem.ends).Nodup) :
    IsFrozen cs g' X := by
  have hs := (hp.flatMap_right CellItem.word).map Prod.fst
  refine ⟨hs.nodup_iff.1 h.nodup_slots, fun c hc s hcs => ?_⟩
  obtain ⟨C, hC, hoff⟩ := h.circles c hc s (hp.mem_iff.2 hcs)
  refine ⟨C, hC.congr fun x _ => by rw [boundaryStep_eq_of_perm hp h.nodup_slots he],
    fun y hy => ⟨hs.mem_iff.1 (hoff y hy).1, (hoff y hy).2.1, fun c' hc' => ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := (hoff y hy).2.2 c' hc'
  exact ⟨fun w hw => h₁ w (hp.mem_iff.2 hw), fun hm => h₂ (hp.mem_iff.2 hm)⟩

/-- **The circles still to be glued** in a state, moved up by two, keep off their annuli and each
other. -/
theorem IsGlueState.isFrozen {l : CellList α β} {r : CellList β γ} (hr : r.IsNodal)
    {cs : List (Fin β.numClosed)} {G : List (PairItem α β γ)} (h : IsGlueState l r cs G) :
    IsFrozen cs (G.map (mapSlots (· + 2))) [] := by
  set f : ℕ → ℕ := (· + 2) with hfdef
  have hf : Function.Injective f := fun a b e => by simpa [hfdef] using e
  have hmap : G.map (fun x => (x.mapSlots f).mapIndex id id id id) = G.map (mapSlots f) :=
    List.map_congr_left fun x _ => by cases x <;> rfl
  have hslots : itemSlots (G.map (mapSlots f)) = (itemSlots G).map f := by
    rw [← hmap, itemSlots_map]
  refine ⟨hslots ▸ h.wellFormed.nodup_slots.map hf, fun c hc s' hs' => ?_⟩
  obtain ⟨y₀, hy₀, e⟩ := List.mem_map.1 hs'
  cases y₀ <;> simp [CellItem.mapSlots] at e
  obtain ⟨rfl, rfl⟩ := e
  rename_i s
  have hs := lookup_of_mem_closedIn hr (h.closedIn_mem _ _ hy₀)
  have hC := h.circle c hc s hs
  have hstep : ∀ a, boundaryStep (G.map (mapSlots f)) (f a) = f (boundaryStep G a) := fun a => by
    rw [← hmap, boundaryStep_apply, nextSlot_map hf, oppositeEnd_map hf]
    rfl
  refine ⟨(circleCorners (pairList l r) s).map f, ⟨?_, hC.nodup.map hf, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hC.head
    exact ⟨C₁.map f, by rw [hC₁, List.map_cons]⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [hstep, hC.step a ha, formPerm_map_apply hf]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  refine ⟨hslots ▸ List.mem_map_of_mem (h.corner_mem_slots hr hc hs ha), List.not_mem_nil,
    fun c' _ => ⟨fun w hw hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
    cases y <;> simp [CellItem.mapSlots] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [List.map_map] at hm
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    exact Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs ha)
      (even_of_annulus_pairList (h.annulus_mem _ _ hy) (hf e ▸ List.mem_map_of_mem hz))
  · obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
    cases v <;> simp [CellItem.mapSlots] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := hf e
    have hs' := lookup_of_mem_closedIn hr (h.closedIn_mem _ _ hv)
    exact eq_of_mem_circleCorners l hr hs' hs List.mem_cons_self ha

end CellList

end ChainFactorization
