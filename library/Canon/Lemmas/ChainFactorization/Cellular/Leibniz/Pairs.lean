/-
The nodes at the two ends of a node cancel.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Marked
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.SplitHead
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nodes at the two ends of a node

A node that takes along the slot `x` and one that takes along the slot `x'` at the other end of
the node at `x` give, glued, the same lists up to the names `x`, `x'`, `0`, `1` of the slots,
which change cyclically; so their normalised values cancel.

* `ChainFactorization.fillSum_pairTerm_eq_zero`.
-/

universe u v w

namespace ChainFactorization

open CellItem

section General

/-- Slots with the place of `x'` before `x` and of `x` after. -/
def pairPlaces (x x' y : ℕ) : List ℕ :=
  if y = x then [y, 0] else if y = x' then [1, y] else [y]

/-- The places of a slot are the slot and the new slots `0`, `1`. -/
theorem mem_pairPlaces {x x' y a : ℕ} (ha : a ∈ pairPlaces x x' y) : a < 2 ∨ a = y := by
  rw [pairPlaces] at ha
  split_ifs at ha <;> simp at ha <;> omega

/-- The cyclic change of names `x' → 1 → x → 0 → x'`. -/
def pairShift (x x' : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap x' 0 * (Equiv.swap x' x * Equiv.swap x' 1)

/-- The change of names moves only `x'`, `1`, `x` and `0`. -/
theorem pairShift_apply {x x' : ℕ} (hx : 2 ≤ x) (hx' : 2 ≤ x') (hne : x' ≠ x) :
    pairShift x x' x' = 1 ∧ pairShift x x' 1 = x ∧ pairShift x x' x = 0 ∧
      pairShift x x' 0 = x' ∧
      ∀ v, v ≠ x → v ≠ x' → v ≠ 0 → v ≠ 1 → pairShift x x' v = v := by
  refine ⟨?_, ?_, ?_, ?_, fun v h₁ h₂ h₃ h₄ => ?_⟩ <;> simp only [pairShift, Equiv.Perm.mul_apply]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (a := x') (b := x) (x := 1) (by omega)
      (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.symm (by omega)]
  · rw [Equiv.swap_apply_of_ne_of_ne (a := x') (b := 1) hne.symm (by omega), Equiv.swap_apply_right,
      Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne (a := x') (b := 1) (x := 0) (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (a := x') (b := x) (x := 0) (by omega) (by omega),
      Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h₂ h₄, Equiv.swap_apply_of_ne_of_ne h₂ h₁,
      Equiv.swap_apply_of_ne_of_ne h₂ h₃]

end General

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {F : List (CellItem L W CI OI OO) → M} {e : W} {first : ℕ × Option L}
  {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)} {C : List ℕ}

namespace IsSplitGlue

variable (h : IsSplitGlue e first rest ci s R C)
include h

/-- A corner off the mark is met by a node. -/
theorem exists_edge_of_corner {x : ℕ} (hx : x ∈ C) (hxs : x ≠ s) :
    oppositeEnd R x ≠ x := by
  obtain ⟨bl, hk, hb⟩ := h.exists_insertion
  obtain ⟨q, hq, hqC⟩ : ∃ q, boundaryStep (withCircle e first rest ci s R) q = x ∧ q ∈ C :=
    ⟨(boundaryStep (withCircle e first rest ci s R)).symm x, Equiv.apply_symm_apply _ _,
      h.circle.mem_of_apply_mem (by rwa [Equiv.apply_symm_apply])⟩
  obtain ⟨hm, hno⟩ := hb.corner_spec (hk ▸ hqC)
  rw [← IsSplitGlue.oppositeEnd_eq (e := e) (first := first) (rest := rest) (ci := ci) (s := s)]
  rcases (h.wellFormed.step_of_none hm hno).2 with ⟨a, b, hab, hn⟩ | ⟨c, hc⟩
  · obtain ⟨ha, hb'⟩ := h.wellFormed.oppositeEnd_edge hab
    have hne : a ≠ b := by
      have := h.wellFormed.nodup_ends
      exact fun e' => by
        have := (List.nodup_flatten.1 this).1 _ (List.mem_map_of_mem hab)
        simp [CellItem.ends, e'] at this
    rw [boundaryStep_apply] at hq
    rcases hn with hn | hn <;> rw [hn] at hq <;> rw [← hq]
    · rw [ha, hb']
      exact hne
    · rw [hb', ha]
      exact hne.symm
  · exfalso
    rw [boundaryStep_apply, h.wellFormed.oppositeEnd_eq_self hc rfl] at hq
    rw [hq] at hc
    exact hxs (h.wellFormed.closed_face_unique ci s (by simp) c x hc (h.circle.sameCycle hx)).symm

/-- A slot that is not its own opposite is joined to it by a node. -/
theorem exists_edge {x : ℕ} (hx : x ∈ itemSlots R) (hne : oppositeEnd R x ≠ x) :
    ∃ a b, CellItem.edge a b ∈ R ∧
      ((a = x ∧ b = oppositeEnd R x) ∨ (a = oppositeEnd R x ∧ b = x)) := by
  have hxG : x ∈ itemSlots (withCircle e first rest ci s R) := by
    rw [IsCircleInsertion.itemSlots_before]
    exact List.mem_append_right _ hx
  obtain ⟨i, hi, hxi⟩ := h.wellFormed.exists_end hxG
  rw [← IsSplitGlue.oppositeEnd_eq (e := e) (first := first) (rest := rest) (ci := ci) (s := s)]
    at hne ⊢
  cases i with
  | edge a b =>
    have hR : CellItem.edge a b ∈ R := by simpa using hi
    obtain ⟨ha, hb⟩ := h.wellFormed.oppositeEnd_edge hi
    rcases List.mem_pair.1 hxi with rfl | rfl
    · exact ⟨_, _, hR, .inl ⟨rfl, ha.symm⟩⟩
    · exact ⟨_, _, hR, .inr ⟨hb.symm, rfl⟩⟩
  | closedIn c a =>
    obtain rfl := List.mem_singleton.1 hxi
    exact absurd (h.wellFormed.oppositeEnd_eq_self hi rfl) hne
  | openIn o a =>
    obtain rfl := List.mem_singleton.1 hxi
    exact absurd (h.wellFormed.oppositeEnd_eq_self hi rfl) hne
  | openOut o a =>
    obtain rfl := List.mem_singleton.1 hxi
    exact absurd (h.wellFormed.oppositeEnd_eq_self hi rfl) hne
  | freeDisc l => simp [CellItem.ends] at hxi
  | disc w => simp [CellItem.ends] at hxi
  | annulus c w => simp [CellItem.ends] at hxi

/-- The opposite of the opposite slot. -/
theorem oppositeEnd_oppositeEnd {x : ℕ} (hx : x ∈ itemSlots R) :
    oppositeEnd R (oppositeEnd R x) = x := by
  by_cases hne : oppositeEnd R x = x
  · rw [hne, hne]
  obtain ⟨a, b, hab, hx'⟩ := h.exists_edge hx hne
  have ho := h.wellFormed.oppositeEnd_edge (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hab))
  rw [IsSplitGlue.oppositeEnd_eq] at ho
  rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [ho.2, ho.1]

/-- The branes on the two sides of a node between slots of the items. -/
theorem brane_edge {a b : ℕ} (hab : CellItem.edge a b ∈ R) (ha : a ∈ itemSlots R)
    (hb : b ∈ itemSlots R) :
    braneAfter R a = braneBefore R b ∧ braneAfter R b = braneBefore R a := by
  have haft : ∀ v ∈ itemSlots R,
      braneAfter (withCircle e first rest ci s R) v = braneAfter R v := by
    intro v hv
    obtain ⟨y, hy, hvy⟩ := CellItem.mem_itemSlots.1 hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hvy
    rw [braneAfter_of_mem h.wellFormed.nodup_slots (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hy)) hz, braneAfter_of_mem h.nodup.2.1 hy hz]
  have hbef : ∀ v ∈ itemSlots R,
      braneBefore (withCircle e first rest ci s R) v = braneBefore R v := by
    intro v hv
    obtain ⟨hp, -⟩ := h.prev_spec hv
    have : (nextSlot (withCircle e first rest ci s R)).symm v = (nextSlot R).symm v := by
      rw [Equiv.symm_apply_eq, h.nextSlot_eq hp, Equiv.apply_symm_apply]
    rw [braneBefore, braneBefore, this, haft _ hp]
  have := h.wellFormed.edge_labels a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hab))
  rwa [haft a ha, haft b hb, hbef a ha, hbef b hb] at this

/-- The place after the slot before `x` is the place before the opposite of `x`. -/
theorem refineAfter_prev {x : ℕ} (hx : x ∈ itemSlots R) (hxs : oppositeEnd R x ≠ s) :
    refineAfter ((nextSlot R).symm x) 1 C =
      C.flatMap fun y => if y = oppositeEnd R x then [1, y] else [y] := by
  set p := (nextSlot R).symm x with hp
  set x' := oppositeEnd R x with hx'
  have hstep : boundaryStep (withCircle e first rest ci s R) p = x' := h.step_prev hx
  have hkeep : ∀ v : List ℕ, x' ∉ v → (v.flatMap fun y => if y = x' then [1, y] else [y]) = v :=
    fun v hv => by
      refine Eq.trans ?_ (List.flatMap_singleton' v)
      exact List.flatMap_congr fun y hy => if_neg fun e : y = x' => hv (e ▸ hy)
  by_cases hxC : x' ∈ C
  swap
  · rw [hkeep C hxC, refineAfter_of_notMem fun hpC => hxC (hstep ▸ h.circle.apply_mem hpC)]
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hxC
  obtain ⟨C', hC'⟩ := h.circle.head
  obtain ⟨P', q, rfl⟩ : ∃ P' q, P = P' ++ [q] := by
    refine ⟨_, _, (List.dropLast_append_getLast (l := P) fun hP => hxs ?_).symm⟩
    rw [hP, hC'] at hPQ
    exact (List.cons.inj hPQ).1.symm
  have hq : q = p := (boundaryStep (withCircle e first rest ci s R)).injective <| by
    rw [hstep]
    exact h.circle.apply_next (P := P') (Q := Q) (x := q) (y := x') (by simpa using hPQ)
  subst hq
  have hn := h.circle.nodup
  rw [hPQ] at hn ⊢
  obtain ⟨hP, hQ⟩ : x' ∉ P' ++ [p] ∧ x' ∉ Q := by
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hn
    exact hn.1
  rw [List.flatMap_append, List.flatMap_cons, if_pos rfl, hkeep _ hP, hkeep _ hQ,
    show P' ++ [p] ++ x' :: Q = P' ++ p :: x' :: Q by simp,
    refineAfter_split (by simpa using hn)]
  simp

/-- The places after taking a slot along. -/
theorem refineAfter_pair {x : ℕ} (hx : x ∈ itemSlots R) (hxs : oppositeEnd R x ≠ s)
    (hne : oppositeEnd R x ≠ x) :
    refineAfter x 0 (refineAfter ((nextSlot R).symm x) 1 C) =
      C.flatMap (pairPlaces x (oppositeEnd R x)) := by
  have h2 := h.two_le_of_mem (List.mem_append_right _ hx)
  rw [h.refineAfter_prev hx hxs, refineAfter, List.flatMap_assoc]
  refine List.flatMap_congr fun y _ => ?_
  unfold pairPlaces
  by_cases hy' : y = oppositeEnd R x
  · rw [if_pos hy', if_neg (hy' ▸ hne)]
    simp [hy', hne, show (1 : ℕ) ≠ x by omega]
  · rw [if_neg hy']
    by_cases hy : y = x <;> simp [hy]

end IsSplitGlue

/-- A list with slots in new names, one exchange after the other. -/
theorem normalValue_pairShift (hren : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)
    {g : List (CellItem L W CI OI OO)} (hn : (itemSlots g).Nodup) {x x' : ℕ} (hx : 2 ≤ x)
    (hx' : 2 ≤ x') (hne : x' ≠ x) (h0 : 0 ∈ itemSlots g) (h1 : 1 ∈ itemSlots g)
    (hm : x ∈ itemSlots g) (hm' : x' ∈ itemSlots g) :
    normalValue K d F (g.map (mapSlots (pairShift x x'))) = -normalValue K d F g := by
  have hsl : ∀ (l : List (CellItem L W CI OI OO)) (f : Equiv.Perm ℕ),
      itemSlots (l.map (mapSlots f)) = (itemSlots l).map f := fun l f => by
    simp only [itemSlots, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun y _ => by
      cases y <;> simp [CellItem.word, CellItem.mapSlots, List.map_map, Function.comp_def]
  have hmem : ∀ (l : List (CellItem L W CI OI OO)) (f : Equiv.Perm ℕ) (v : ℕ),
      f.symm v ∈ itemSlots l → v ∈ itemSlots (l.map (mapSlots f)) := fun l f v hv => by
    rw [hsl]
    exact List.mem_map.2 ⟨_, hv, f.apply_symm_apply v⟩
  set g₁ := g.map (mapSlots (Equiv.swap x' 1)) with hg₁
  set g₂ := g₁.map (mapSlots (Equiv.swap x' x)) with hg₂
  have e : g.map (mapSlots (pairShift x x')) = g₂.map (mapSlots (Equiv.swap x' 0)) := by
    simp only [hg₂, hg₁, List.map_map]
    refine List.map_congr_left fun y _ => ?_
    cases y <;> simp [CellItem.mapSlots, pairShift, List.map_map, Function.comp_def]
  have hn₁ : (itemSlots g₁).Nodup := by rw [hg₁, hsl]; exact hn.map (Equiv.injective _)
  have hn₂ : (itemSlots g₂).Nodup := by rw [hg₂, hsl]; exact hn₁.map (Equiv.injective _)
  rw [e, normalValue_rename hren hn₂ (by omega)
      (hmem _ _ _ (hmem _ _ _ (by
        simpa [Equiv.swap_apply_of_ne_of_ne hne.symm (show x ≠ 1 by omega)]
        using hm)))
      (hmem _ _ _ (hmem _ _ _ (by
        simpa [Equiv.swap_apply_of_ne_of_ne (show (0 : ℕ) ≠ x' by omega) (show 0 ≠ x by omega),
          Equiv.swap_apply_of_ne_of_ne (show (0 : ℕ) ≠ x' by omega) (show 0 ≠ 1 by omega)]
          using h0))),
    normalValue_rename hren hn₁ hne
      (hmem _ _ _ (by simpa using h1))
      (hmem _ _ _ (by
        simpa [Equiv.swap_apply_of_ne_of_ne hne.symm (show x ≠ 1 by omega)] using hm)),
    normalValue_rename hren hn (by omega) hm' h1, neg_neg]

/-- The glued values at the two ends of a node differ by the sign. -/
theorem classValue_pairShift (h : IsSplitGlue e first rest ci s R C)
    (hF : IsLocalInvariant (K := K) d F)
    (hren : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)
    {x x' : ℕ} (hx : x ∈ itemSlots R) (hx' : x' ∈ itemSlots R) (hxs : x ≠ s) (hxs' : x' ≠ s)
    (hne : x' ≠ x) {a b : ℕ} (hab : CellItem.edge a b ∈ R)
    (hor : (a = x ∧ b = x') ∨ (a = x' ∧ b = x)) {room : ℕ → Bool}
    {bl : List (ℕ × List (ℕ × Option L))}
    (hbl : bl ∈ fillings room (C.flatMap (pairPlaces x' x)) rest)
    (hd : (C.flatMap (pairPlaces x' x)).Nodup) :
    classValue K d F s first (pairDisc R x) (pairItems R x)
        (bl.map (Prod.map (pairShift x x') id)) =
      -classValue K d F s first (pairDisc R x') (pairItems R x') bl := by
  obtain ⟨hkeys, hflat, -⟩ := mem_fillings.1 hbl
  have h2 : ∀ {v}, v ∈ itemSlots R → 2 ≤ v :=
    fun {v} hv => h.two_le_of_mem (List.mem_append_right _ hv)
  obtain ⟨hσx', hσ1, hσx, hσ0, hσ⟩ := pairShift_apply (h2 hx) (h2 hx') hne
  set σ := pairShift x x' with hσdef
  have hann : ∀ z ∈ first :: rest, σ z.1 = z.1 := fun z hz => by
    have hm := List.mem_map_of_mem (f := Prod.fst) hz
    have := h.two_le_of_mem (List.mem_append_left (itemSlots R) hm)
    exact hσ _ (fun e => h.nodup.2.2 _ hm (e ▸ hx)) (fun e => h.nodup.2.2 _ hm (e ▸ hx'))
      (by omega) (by omega)
  have hs2 : 2 ≤ s := h.two_le_corner h.circle.self_mem
  have hσs : σ s = s := hσ s hxs.symm hxs'.symm (by omega) (by omega)
  have hσf : σ first.1 = first.1 := hann first List.mem_cons_self
  have hσb : ∀ p ∈ bl, ∀ z ∈ p.2, σ z.1 = z.1 := fun p hp z hz =>
    hann z (List.mem_cons_of_mem _ (by rw [← hflat]; exact List.mem_flatMap.2 ⟨p, hp, hz⟩))
  obtain ⟨hax, hbx⟩ : braneAfter R x = braneBefore R x' ∧ braneAfter R x' = braneBefore R x := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.brane_edge hab hx hx', (h.brane_edge hab hx' hx).symm]
  set bl' := bl.map (Prod.map σ id) with hbl'
  set P₁ := expandSlot s first bl' (x, braneAfter R x) with hP₁
  set P₂ := expandSlot s first bl' (1, braneBefore R x) with hP₂
  have hmap : ∀ z, expandSlot s first bl' (Prod.map σ id z) =
      (expandSlot s first bl z).map (Prod.map σ id) :=
    fun z => expandSlot_map σ.injective hσs hσf hσb z
  have hD' : ((pairDisc R x').flatMap (expandSlot s first bl)).map (Prod.map σ id) = P₂ ++ P₁ := by
    rw [pairDisc, List.flatMap_cons, List.flatMap_singleton, List.map_append, ← hmap, ← hmap]
    simp [hP₁, hP₂, hσx', hσ1, hbx, hax]
  have hD : (pairDisc R x).flatMap (expandSlot s first bl') = P₁ ++ P₂ := by
    rw [pairDisc, List.flatMap_cons, List.flatMap_singleton]
  have hlen : ((pairDisc R x').flatMap (expandSlot s first bl)).length = (P₁ ++ P₂).length := by
    have := congrArg List.length hD'
    rw [List.length_map] at this
    rw [this, List.length_append, List.length_append, add_comm]
  rw [classValue, classValue, hD, hlen]
  by_cases h3 : 3 ≤ (P₁ ++ P₂).length
  swap
  · rw [if_neg h3, if_neg h3, neg_zero]
  rw [if_pos h3, if_pos h3]
  set g := insertCircle s first bl (pairItems R x') with hg
  have hsubk : ∀ v ∈ bl.map Prod.fst, v < 2 ∨ v ∈ C := fun v hv => by
    rw [hkeys, List.mem_flatMap] at hv
    obtain ⟨y, hy, hvy⟩ := hv
    exact (mem_pairPlaces hvy).imp id fun e : v = y => e ▸ hy
  have hsk : s ∈ bl.map Prod.fst := by
    rw [hkeys]
    exact List.mem_flatMap.2 ⟨s, h.circle.self_mem, by simp [pairPlaces, hxs.symm, hxs'.symm]⟩
  have hgn : (itemSlots g).Nodup :=
    h.nodup_insertCircle (h.itemSlots_pairItems hx') (hkeys ▸ hd) hsubk hsk hflat
  have hgm : ∀ v, v ≠ s → (v = 0 ∨ v = 1 ∨ v ∈ itemSlots R) → v ∈ itemSlots g := by
    intro v hvs hv
    have hX := h.itemSlots_pairItems hx'
    have hn : (itemSlots (pairItems R x')).Nodup := hX.nodup_iff.2 (List.nodup_cons.2
      ⟨fun hm => by
        rcases List.mem_cons.1 hm with e | hm
        exacts [absurd e (by omega), absurd (h2 hm) (by omega)],
      List.nodup_cons.2 ⟨fun hm => absurd (h2 hm) (by omega), h.nodup.2.1⟩⟩)
    refine (itemSlots_insertCircle_perm (hkeys ▸ hd) hn (fun u hu => ?_) hsk).mem_iff.2
      (List.mem_append_left _ (List.mem_map.2 ⟨v, hX.mem_iff.2 ?_, if_neg hvs⟩))
    · refine hX.mem_iff.2 ?_
      rcases hsubk u hu with h' | h'
      · interval_cases u <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.mem_others h'))
    · rcases hv with rfl | rfl | hv <;> simp [*]
  have hneg := normalValue_pairShift (K := K) (d := d) hren hgn (h2 hx) (h2 hx') hne
    (hgm 0 (by omega) (.inl rfl)) (hgm 1 (by omega) (.inr (.inl rfl)))
    (hgm x hxs (.inr (.inr hx))) (hgm x' hxs' (.inr (.inr hx')))
  rw [← hσdef] at hneg
  rw [← hneg]
  -- the other ends
  obtain ⟨A, B, hR⟩ := List.append_of_mem hab
  have hother : ∀ i ∈ A ++ B, ∀ v ∈ i.ends, σ v = v := by
    intro i hi v hv
    have hiG : i ∈ withCircle e first rest ci s R := by
      simp only [hR, List.mem_cons, List.mem_append] at hi ⊢
      tauto
    have hv2 : 2 ≤ v := h.two_le v (h.wellFormed.end_mem_slots hiG hv)
    have hnd := h.wellFormed.nodup_ends
    rw [hR] at hnd
    simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
      CellItem.ends, List.nil_append, List.cons_append, List.nodup_cons] at hnd
    have hdis : v ≠ a ∧ v ≠ b := by
      rcases List.mem_append.1 hi with hi | hi
      · have hm : v ∈ (A.map CellItem.ends).flatten :=
          List.mem_flatten.2 ⟨_, List.mem_map_of_mem hi, hv⟩
        exact ⟨(List.nodup_append.1 hnd.2).2.2 v hm a (by simp),
          (List.nodup_append.1 hnd.2).2.2 v hm b (by simp)⟩
      · have hm : v ∈ (B.map CellItem.ends).flatten :=
          List.mem_flatten.2 ⟨_, List.mem_map_of_mem hi, hv⟩
        have h₂ := (List.nodup_append.1 hnd.2).2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at h₂
        exact ⟨fun e => h₂.1.2 (e ▸ hm), fun e => h₂.2.1 (e ▸ hm)⟩
    refine hσ v ?_ ?_ (by omega) (by omega) <;> rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hdis.1, hdis.2, hdis.2, hdis.1]
  have hitem : ∀ i ∈ R, (∀ v ∈ i.ends, σ v = v) →
      (i.modifyWord (List.map fun z => if z.1 = x' then (0, z.2) else z)).mapSlots σ =
        i.modifyWord (List.map fun z => if z.1 = x then (0, z.2) else z) := by
    intro i hi he
    have hw : ∀ w : List (ℕ × Option L), i.word = w →
        (w.map fun z => if z.1 = x' then (0, z.2) else z).map (Prod.map σ id) =
          w.map fun z => if z.1 = x then (0, z.2) else z := by
      rintro w rfl
      rw [List.map_map]
      refine List.map_congr_left fun z hz => ?_
      have hz2 := h2 (CellItem.mem_itemSlots.2 ⟨i, hi, List.mem_map_of_mem hz⟩)
      simp only [Function.comp_apply]
      by_cases hzx' : z.1 = x'
      · rw [if_pos hzx', if_neg (hzx' ▸ hne)]
        exact Prod.ext (by simp [hσ0, hzx']) rfl
      · rw [if_neg hzx']
        by_cases hzx : z.1 = x
        · rw [if_pos hzx]
          exact Prod.ext (by simp [hzx, hσx]) rfl
        · rw [if_neg hzx]
          exact Prod.ext (hσ _ hzx hzx' (by omega) (by omega)) rfl
    cases i with
    | freeDisc l => rfl
    | disc w => exact congrArg CellItem.disc (hw w rfl)
    | annulus c w => exact congrArg (CellItem.annulus c) (hw w rfl)
    | edge p q =>
      exact congrArg₂ CellItem.edge (he p (by simp [CellItem.ends]))
        (he q (by simp [CellItem.ends]))
    | closedIn c p => exact congrArg (CellItem.closedIn c) (he p (by simp [CellItem.ends]))
    | openIn c p => exact congrArg (CellItem.openIn c) (he p (by simp [CellItem.ends]))
    | openOut c p => exact congrArg (CellItem.openOut c) (he p (by simp [CellItem.ends]))
  set A' := insertCircle s first bl'
    (A.map (CellItem.modifyWord (List.map fun z => if z.1 = x then (0, z.2) else z))) with hA'
  set B' := insertCircle s first bl'
    (B.map (CellItem.modifyWord (List.map fun z => if z.1 = x then (0, z.2) else z))) with hB'
  have e₁ : insertCircle s first bl' (pairItems R x) =
      A' ++ .edge a b :: (B' ++ [.disc (P₁ ++ P₂), .edge 0 1]) := by
    rw [show pairItems R x = (A ++ .edge a b :: B).map (CellItem.modifyWord
      (List.map fun z => if z.1 = x then (0, z.2) else z)) ++
        [.disc (pairDisc R x), .edge 0 1] by rw [← hR]; rfl, hA', hB']
    simp [insertCircle, CellItem.modifyWord, hD]
  have hmapA : ∀ X : List (CellItem L W CI OI OO), (∀ i ∈ X, i ∈ A ++ B) →
      (insertCircle s first bl (X.map (CellItem.modifyWord
        (List.map fun z => if z.1 = x' then (0, z.2) else z)))).map (mapSlots σ) =
      insertCircle s first bl' (X.map (CellItem.modifyWord
        (List.map fun z => if z.1 = x then (0, z.2) else z))) := by
    intro X hX
    rw [← insertCircle_map σ.injective hσs hσf hσb, List.map_map]
    refine congrArg (insertCircle s first bl') (List.map_congr_left fun i hi => ?_)
    have hiR : i ∈ R := by
      have := hX i hi
      simp only [hR, List.mem_append, List.mem_cons] at this ⊢
      tauto
    exact hitem i hiR (hother i (hX i hi))
  have e₂ : g.map (mapSlots σ) =
      A' ++ .edge (σ a) (σ b) :: (B' ++ [.disc (P₂ ++ P₁), .edge x' x]) := by
    rw [hA', hB', ← hmapA A fun i hi => List.mem_append_left _ hi,
      ← hmapA B fun i hi => List.mem_append_right _ hi, ← hD', hg,
      show pairItems R x' = (A ++ .edge a b :: B).map (CellItem.modifyWord
        (List.map fun z => if z.1 = x' then (0, z.2) else z)) ++
          [.disc (pairDisc R x'), .edge 0 1] by rw [← hR]; rfl]
    simp [insertCircle, CellItem.modifyWord, CellItem.mapSlots, hσ0, hσ1]
  rw [e₁, e₂]
  have hn₂ : (itemSlots (g.map (mapSlots σ))).Nodup := by
    have : itemSlots (g.map (mapSlots σ)) = (itemSlots g).map σ := by
      simp only [itemSlots, List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun y _ => by
        cases y <;> simp [CellItem.word, CellItem.mapSlots, List.map_map, Function.comp_def]
    rw [this]
    exact hgn.map σ.injective
  rw [e₂] at hn₂
  have hrot : normalValue K d F (A' ++ .edge a b :: (B' ++ [.disc (P₁ ++ P₂), .edge 0 1])) =
      normalValue K d F (A' ++ .edge a b :: (B' ++ [.disc (P₂ ++ P₁), .edge 0 1])) := by
    have := normalValue_rotate (K := K) (d := d) hF (A' ++ .edge a b :: B') [.edge 0 1] P₁ P₂ ?_ h3
    · simpa using this
    · refine (List.Perm.nodup_iff ?_).2 hn₂
      simp only [itemSlots, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, CellItem.word,
        List.map_append, List.append_nil, List.nil_append, List.append_assoc]
      exact (List.perm_append_comm.append_left _).append_left _
  have hswap : normalValue K d F (A' ++ .edge a b :: (B' ++ [.disc (P₂ ++ P₁), .edge 0 1])) =
      sign K (-d) • normalValue K d F
        (A' ++ .edge 0 1 :: (B' ++ [.disc (P₂ ++ P₁), .edge a b])) := by
    have := normalValue_swap (K := K) (d := d) (k := -d) hF A' (B' ++ [.disc (P₂ ++ P₁)]) []
      (.edge a b) (.edge 0 1) (by simp [CellItem.degree, cellDim, detCount, CellItem.word])
      (by simp [CellItem.degree, cellDim, detCount, CellItem.word]) (by
        refine (List.Perm.nodup_iff (List.Perm.of_eq ?_)).2 hn₂
        simp [itemSlots, CellItem.word])
    simpa using this
  rw [hrot, hswap]
  have hone : sign K (-d) * sign K d = 1 := by rw [← sign_add, neg_add_cancel]; simp [sign]
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := normalValue_reverse (K := K) (d := d) hF (A' ++ .edge 0 1 :: (B' ++ [.disc (P₂ ++ P₁)]))
      [] a b
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [hσx, hσx', this, smul_smul, hone, one_smul]
  · have := normalValue_reverse (K := K) (d := d) hF A' (B' ++ [.disc (P₂ ++ P₁), .edge a b]) 0 1
    rw [hσx, hσx', this, smul_smul, hone, one_smul]

/-- **The nodes at the two ends of a node cancel.** -/
theorem fillSum_pairTerm_eq_zero (h : IsSplitGlue e first rest ci s R C)
    (hF : IsLocalInvariant (K := K) d F)
    (hren : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)
    (hunit : ∀ x ∈ stableSlots R, x ≠ s → oppositeEnd R x ∉ stableSlots R →
      fillSum (hasRoom R) C rest (pairTerm K d F s first R x) = 0) :
    fillSum (hasRoom R) C rest (fun bl => (((stableSlots R).filter fun x => x ≠ s).map
      fun x => pairTerm K d F s first R x bl).sum) = 0 := by
  rw [← sum_map_fillSum]
  set T := fun x => fillSum (hasRoom R) C rest (pairTerm K d F s first R x) with hT
  have hmem : ∀ x ∈ stableSlots R, x ∈ itemSlots R := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, hzi⟩ := List.mem_flatMap.1 hz
    exact CellItem.mem_itemSlots.2 ⟨i, (List.mem_filter.1 hi).1, List.mem_map_of_mem hzi⟩
  have h2 : ∀ v ∈ C, 2 ≤ v := fun v => h.two_le_corner
  have hcongr : ∀ v ∈ C, hasRoom R v = splitRoom R v := fun v hv => by
    simp [splitRoom, show ¬ v < 2 by have := h2 v hv; omega]
  -- the sum at a slot as a sum over the refined places
  have hTeq : ∀ x ∈ stableSlots R, x ≠ s → oppositeEnd R x ≠ x → oppositeEnd R x ≠ s →
      T x = fillSum (splitRoom R) (C.flatMap (pairPlaces x (oppositeEnd R x))) rest
        (classValue K d F s first (pairDisc R x) (pairItems R x)) ∧
      (C.flatMap (pairPlaces x (oppositeEnd R x))).Nodup := by
    intro x hx hxs hne hxs'
    have hxR := hmem x hx
    obtain ⟨-, hpr⟩ := h.prev_spec hxR
    have hroom : hasRoom R x = true := mem_stableSlots.1 hx
    have hn₁ : (refineAfter ((nextSlot R).symm x) 1 C).Nodup :=
      nodup_refineAfter h.circle.nodup fun hm => absurd (h2 1 hm) (by omega)
    have hn₀ : (refineAfter x 0 (refineAfter ((nextSlot R).symm x) 1 C)).Nodup :=
      nodup_refineAfter hn₁ fun hm => by
        rcases mem_refineAfter.1 hm with hm | ⟨hm, -⟩
        · exact absurd (h2 0 hm) (by omega)
        · exact absurd hm (by omega)
    rw [← h.refineAfter_pair hxR hxs' hne]
    refine ⟨?_, hn₀⟩
    rw [hT, fillSum_refineAfter hn₁ (fun _ => by simp [splitRoom, hroom]) (by simp [splitRoom]),
      fillSum_refineAfter h.circle.nodup (fun _ => by simp [splitRoom, hpr, hroom])
        (by simp [splitRoom])]
    exact fillSum_room_congr hcongr _ _
  -- a slot that is not on a node has no room on the new disc
  have hself : ∀ x ∈ stableSlots R, x ≠ s → oppositeEnd R x = x → T x = 0 := by
    intro x hx hxs he
    have hxR := hmem x hx
    have hxC : x ∉ C := fun hc => h.exists_edge_of_corner hc hxs he
    have hpC : (nextSlot R).symm x ∉ C := fun hc => hxC (by
      have := h.circle.apply_mem hc
      rwa [h.step_prev hxR, he] at this)
    refine fillSum_eq_zero fun bl hbl => ?_
    obtain ⟨hk, -, -⟩ := mem_fillings.1 hbl
    obtain ⟨-, h1, -⟩ := h.not_key hk
    rw [← hk] at hxC hpC
    rw [pairTerm, openSum, blockOf_eq_nil hpC, wordSum, openBlocks_of_notMem hpC, openSum,
      blockOf_eq_nil hxC, wordSum, openBlocks_of_notMem hxC, classValue, pairDisc,
      List.flatMap_cons, List.flatMap_singleton,
      IsCircleInsertion.expandSlot_of_notMem (z := (x, braneAfter R x)) hxC,
      IsCircleInsertion.expandSlot_of_notMem (z := (1, braneBefore R x)) h1]
    simp
  have hpair : ∀ x ∈ stableSlots R, x ≠ s → oppositeEnd R x ∈ stableSlots R →
      oppositeEnd R x ≠ x → T x + T (oppositeEnd R x) = 0 := by
    intro x hx hxs hx' hne
    have hxR := hmem x hx
    have hxR' := hmem _ hx'
    set x' := oppositeEnd R x with hx'def
    have hinv : oppositeEnd R x' = x := h.oppositeEnd_oppositeEnd hxR
    have hxs' : x' ≠ s := fun e => hxs (by rw [← hinv, e, h.oppositeEnd_mark])
    obtain ⟨a, b, hab, hor⟩ := h.exists_edge hxR hne
    obtain ⟨eT, -⟩ := hTeq x hx hxs hne hxs'
    obtain ⟨eT', hd⟩ := hTeq x' hx' hxs' (by rw [hinv]; exact hne.symm) (by rw [hinv]; exact hxs)
    rw [hinv] at eT' hd
    have h2R : ∀ v ∈ itemSlots R, 2 ≤ v :=
      fun v hv => h.two_le_of_mem (List.mem_append_right _ hv)
    obtain ⟨hσx', hσ1, hσx, hσ0, hσ⟩ := pairShift_apply (h2R x hxR) (h2R x' hxR') hne
    have hmap : (C.flatMap (pairPlaces x' x)).map (pairShift x x') =
        C.flatMap (pairPlaces x x') := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun y hy => ?_
      unfold pairPlaces
      by_cases hyx : y = x
      · subst hyx
        simp [hne.symm, hσ1, hσx]
      by_cases hyx' : y = x'
      · subst hyx'
        simp [hne, hσx', hσ0]
      · simp [hyx, hyx', hσ y hyx hyx' (by have := h2 y hy; omega) (by have := h2 y hy; omega)]
    rw [eT, eT', ← hmap, fillSum_map]
    have hroom : ∀ v ∈ C.flatMap (pairPlaces x' x),
        (splitRoom R ∘ pairShift x x') v = splitRoom R v := fun v hv => by
      obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.1 hv
      simp only [Function.comp_apply]
      have hrx : splitRoom R x = true := by simp [splitRoom, mem_stableSlots.1 hx]
      have hrx' : splitRoom R x' = true := by simp [splitRoom, mem_stableSlots.1 hx']
      have hr : ∀ v < 2, splitRoom R v = true := fun v hv => by simp [splitRoom, hv]
      by_cases v0 : v = 0
      · rw [v0, hσ0, hrx', hr 0 (by omega)]
      by_cases v1 : v = 1
      · rw [v1, hσ1, hrx, hr 1 (by omega)]
      by_cases vx : v = x
      · rw [vx, hσx, hr 0 (by omega), hrx]
      by_cases vx' : v = x'
      · rw [vx', hσx', hr 1 (by omega), hrx']
      rw [hσ v vx vx' v0 v1]
    rw [fillSum_room_congr hroom, fillSum, fillSum, ← List.sum_map_add]
    refine List.sum_eq_zero fun m hm => ?_
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.1 hm
    rw [classValue_pairShift h hF hren hxR hxR' hxs hxs' hne hab hor hbl hd, neg_add_cancel]
  classical
  rw [← List.sum_toFinset _ (h.nodup_stableSlots.filter _),
    ← Finset.sum_filter_add_sum_filter_not _ fun x => oppositeEnd R x ∈ stableSlots R]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun x hx => ?_)).trans (add_zero 0)
  swap
  · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
    exact hunit x hx.1.1 hx.1.2 hx.2
  refine Finset.sum_involution (fun x _ => oppositeEnd R x) (fun x hx => ?_) (fun x hx hTx => ?_)
    (fun x hx => ?_) (fun x hx => ?_)
  all_goals simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq] at hx ⊢
  · by_cases hne : oppositeEnd R x = x
    · rw [hne]
      change T x + T x = 0
      rw [hself x hx.1.1 hx.1.2 hne, add_zero]
    · exact hpair x hx.1.1 hx.1.2 hx.2 hne
  · exact fun he => hTx (hself x hx.1.1 hx.1.2 he)
  · refine ⟨⟨hx.2, fun e => hx.1.2 ?_⟩, ?_⟩
    · rw [← h.oppositeEnd_oppositeEnd (hmem x hx.1.1), e, h.oppositeEnd_mark]
    · rw [h.oppositeEnd_oppositeEnd (hmem x hx.1.1)]
      exact hx.1.1
  · exact h.oppositeEnd_oppositeEnd (hmem x hx.1.1)

end ChainFactorization
