/-
The degenerations of a glued list are those of the three classes.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.ItemSum
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.SplitHead

/-!
# The degenerations of a glued list by classes

A cut of a component with inserted blocks comes from a cut of the component with two blocks opened.
If that cut degenerates the component it gives a regular term; otherwise its middle piece is empty,
or is one slot, or its outer pieces are the first slot alone, and the term is a node term or the
pair term of that slot.

* `ChainFactorization.splitValue_insertCircle`: one component.
* `ChainFactorization.itemSum_splitValue_insertCircle`: the classes together.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {F : List (CellItem L W CI OI OO) → M} {e : W} {first : ℕ × Option L}
  {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)} {C : List ℕ}
  {bl : List (ℕ × List (ℕ × Option L))}

/-- A word with inserted blocks is no shorter. -/
theorem length_le_flatMap_expand (v : List (ℕ × Option L))
    (bl : List (ℕ × List (ℕ × Option L))) :
    v.length ≤ (v.flatMap (expandSlot s first bl)).length := by
  induction v with
  | nil => simp
  | cons z v ih => simp [expandSlot]; omega

section Openings

variable {a b : ℕ} {P B R' : List (ℕ × Option L)}
  {bl₂ : List (ℕ × List (ℕ × Option L))}

/-- Two openings of agreeing values. -/
theorem openSum_twice_congr {N : Type w} [AddCommMonoid N] (hd : (bl.map Prod.fst).Nodup)
    (hab : a ∉ bl.map Prod.fst ∧ b ∉ bl.map Prod.fst) (habs : a ≠ s ∧ b ≠ s) (hne : a ≠ b)
    (hw : ((P ++ B ++ R').map Prod.fst).Nodup)
    (habw : a ∉ (P ++ B ++ R').map Prod.fst ∧ b ∉ (P ++ B ++ R').map Prod.fst) (hP : P ≠ [])
    {G H : List (ℕ × List (ℕ × Option L)) → N}
    (h : ∀ bl₂, OpenedTwice bl bl₂ a b s P B R' → G bl₂ = H bl₂) :
    openSum (lastSlot P) a (openSum (lastSlot ((a, lastBrane P) :: B)) b G) bl =
      openSum (lastSlot P) a (openSum (lastSlot ((a, lastBrane P) :: B)) b H) bl :=
  openSum_congr fun u v huv => openSum_congr fun u' v' huv' => h _
    ⟨hd, hab, habs, hne, hw, habw, hP, u, v, u', v', huv, huv', rfl⟩

/-- The first slot after the first cut, when nothing is opened there. -/
theorem OpenedTwice.blockAt_new_eq_nil (h : OpenedTwice bl bl₂ a b s P [] R')
    (hk : lastSlot P ∉ bl.map Prod.fst) : blockAt bl₂ a = [] := by
  refine IsCircleInsertion.blockAt_of_notMem fun hm => ?_
  rw [h.map_fst_eq, show lastSlot ((a, lastBrane P) :: ([] : List (ℕ × Option L))) = a by
    simp [lastSlot], refineAfter_of_notMem hk, refineAfter_of_notMem h.notMem_keys.1] at hm
  exact h.notMem_keys.1 hm

end Openings

/-- A piece `X` in the place of a component. -/
theorem map_modifyWord_split {pre post : List (CellItem L W CI OI OO)}
    {y : CellItem L W CI OI OO} {f : ℕ × Option L → List (ℕ × Option L)} {x : ℕ}
    (hn : (itemSlots (pre ++ y :: post)).Nodup) (h2 : ∀ a ∈ itemSlots (pre ++ y :: post), 2 ≤ a)
    (hx : x ∈ y.word.map Prod.fst) (hf : ∀ z, z.1 ≠ x → f z = [z]) :
    (pre ++ y :: post).map (CellItem.modifyWord (List.flatMap f)) =
      pre ++ y.modifyWord (List.flatMap f) :: post := by
  have hfix : ∀ A : List (CellItem L W CI OI OO),
      (∀ v ∈ itemSlots A, v ∈ itemSlots pre ∨ v ∈ itemSlots post) →
      A.map (CellItem.modifyWord (List.flatMap f)) = A := fun A hA => by
    refine (List.map_congr_left fun i hi => i.modifyWord_eq_self ?_).trans (List.map_id A)
    refine (List.flatMap_congr fun z hz => hf z fun e => ?_).trans (List.flatMap_singleton' _)
    exact (clear_of_split hn h2 (hA _ (mem_itemSlots.2 ⟨i, hi, List.mem_map_of_mem hz⟩))).1
      (e ▸ hx)
  rw [List.map_append, List.map_cons, hfix pre fun v h => .inl h, hfix post fun v h => .inr h]

/-- The previous slot and its brane around a component. -/
theorem nextSlot_symm_of_infix {g : List (CellItem L W CI OI OO)} (hn : (itemSlots g).Nodup)
    {y : CellItem L W CI OI OO} (hy : y ∈ g) {p : ℕ × Option L} (hp : p ∈ y.word) {x : ℕ}
    (h : [p.1, x] <:+: y.word.map Prod.fst ++ y.word.map Prod.fst) :
    (nextSlot g).symm x = p.1 ∧ braneBefore g x = p.2 := by
  have hyn := CellItem.nodup_word hn hy
  have e : nextSlot g p.1 = x := by
    rw [nextSlot_of_mem hn hy (List.mem_map_of_mem hp), formPerm_eq_of_infix hyn h]
  have e' : (nextSlot g).symm x = p.1 := by rw [← e, Equiv.symm_apply_apply]
  exact ⟨e', by rw [braneBefore, e', braneAfter_of_mem hn hy hp]⟩

variable (h : IsSplitGlue e first rest ci s R C) (hbl : bl ∈ fillings (hasRoom R) C rest)
  (hF : IsLocalInvariant (K := K) d F)

include h hbl in
/-- What is used of a filling. -/
theorem IsSplitGlue.facts :
    (itemSlots R).Nodup ∧ (∀ a ∈ itemSlots R, 2 ≤ a) ∧
      (bl.map Prod.fst).Nodup ∧ (∀ x ∈ bl.map Prod.fst, 2 ≤ x) ∧ 2 ≤ s ∧ 2 ≤ first.1 ∧
      (∀ z ∈ bl.flatMap Prod.snd, 2 ≤ z.1) ∧
      (itemSlots (insertCircle s first bl R)).Nodup ∧
      (∀ a ∈ itemSlots (insertCircle s first bl R), 2 ≤ a) ∧
      ∀ x ∈ R, ∀ a ∈ x.ends, 2 ≤ a := by
  have hi := h.insertion hbl
  have h2 : ∀ {a}, a ∈ itemSlots R → 2 ≤ a := fun {a} ha => h.two_le a (by
    rw [IsCircleInsertion.itemSlots_before]; exact List.mem_append_right _ ha)
  refine ⟨hi.nodup_others, fun a ha => h2 ha, hi.circle.nodup,
    fun x hx => h2 (hi.corner_mem_others hx),
    h2 (hi.corner_mem_others hi.mark_mem), h.two_le _ (by simp [itemSlots, CellItem.word]),
    fun z hz => h.two_le _ (by
      rw [IsCircleInsertion.itemSlots_before, (mem_fillings.1 hbl).2.1] at *
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hz))),
    hi.nodup_itemSlots, fun a ha => h.two_le a (hi.mem_itemSlots_iff.1 ha).1, fun x hx a ha => ?_⟩
  exact h.two_le a (h.wellFormed.end_mem_slots (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    ha)

section Component

variable {pre post : List (CellItem L W CI OI OO)}
  {mk : List (ℕ × Option L) → CellItem L W CI OI OO}
  (hmod : ∀ f u, (mk u).modifyWord f = mk (f u)) (hword : ∀ u, (mk u).word = u)
  {w : List (ℕ × Option L)} (hR : R = pre ++ mk w :: post) {κ : ℕ → Prop}

open Classical in
include h hbl hF hmod hword hR in
/-- **One cut away from the first slot**, by classes. -/
theorem openSum_plain_cut (hκ : ∀ {i j}, i ≤ j → κ i → κ j) (hw3 : ∀ {i}, w.length ≤ i + 1 → κ i)
    {P B Q : List (ℕ × Option L)} (hPBQ : P ++ B ++ Q = w)
    (hP : P ≠ []) :
    openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
        if CutCond κ (P.flatMap (expandSlot s first bl₂))
            (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
            (((0, lastBrane ((1, lastBrane P) :: B)) :: Q).flatMap
              (expandSlot s first bl₂)).tail then
          normalValue K d F (splitAtEnd (insertCircle s first bl pre) (insertCircle s first bl post)
            (cutItems mk 0 1 (P.flatMap (expandSlot s first bl₂))
              (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
              (((0, lastBrane ((1, lastBrane P) :: B)) :: Q).flatMap
                (expandSlot s first bl₂)).tail)) else 0) bl =
      (if CutCond κ P B Q then
        openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
          normalValue K d F (insertCircle s first bl₂
            (splitAtEnd pre post (cutItems mk 0 1 P B Q)))) bl else 0) +
      (if B = [] then nodeTerm K d F s first R (lastSlot P) bl else 0) +
      (if B.length = 1 then pairTerm K d F s first R (lastSlot B) bl else 0) +
      (if 2 ≤ B.length ∧ ¬κ (P.length + Q.length) then
        openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
          if κ ((P.flatMap (expandSlot s first bl₂)).length +
              (((0, lastBrane ((1, lastBrane P) :: B)) :: Q).flatMap
                (expandSlot s first bl₂)).tail.length) then
            normalValue K d F (insertCircle s first bl₂
              (splitAtEnd pre post (cutItems mk 0 1 P B Q))) else 0) bl else 0) := by
  subst hR hPBQ
  obtain ⟨hn, h2, hd, hk2, hs, -, -, hn', h2', -⟩ := h.facts hbl
  have hwsub : ∀ x ∈ (P ++ B ++ Q).map Prod.fst,
      x ∈ itemSlots (pre ++ mk (P ++ B ++ Q) :: post) := fun x hx =>
    mem_itemSlots.2 ⟨mk (P ++ B ++ Q), by simp, by rwa [hword]⟩
  have hwn : ((P ++ B ++ Q).map Prod.fst).Nodup := by
    simpa only [hword] using CellItem.nodup_word hn (x := mk (P ++ B ++ Q)) (by simp)
  have hab : (1 ∉ bl.map Prod.fst ∧ 0 ∉ bl.map Prod.fst) ∧ (1 ≠ s ∧ 0 ≠ s) ∧
      (1 ∉ (P ++ B ++ Q).map Prod.fst ∧ 0 ∉ (P ++ B ++ Q).map Prod.fst) :=
    ⟨⟨fun hm => absurd (hk2 1 hm) (by omega), fun hm => absurd (hk2 0 hm) (by omega)⟩,
      ⟨by omega, by omega⟩, fun hm => absurd (h2 1 (hwsub 1 hm)) (by omega),
      fun hm => absurd (h2 0 (hwsub 0 hm)) (by omega)⟩
  have hlen : ∀ bl₂, OpenedTwice bl bl₂ 1 0 s P B Q →
      P.length + Q.length ≤ (P.flatMap (expandSlot s first bl₂)).length +
        (((0, lastBrane ((1, lastBrane P) :: B)) :: Q).flatMap
          (expandSlot s first bl₂)).tail.length := fun bl₂ _ => by
    have h₁ := length_le_flatMap_expand (s := s) (first := first) P bl₂
    have h₂ := length_le_flatMap_expand (s := s) (first := first) Q bl₂
    simp [expandSlot] at h₁ h₂ ⊢
    omega
  have hB' : ∀ bl₂, B.length ≤ (((1, lastBrane P) :: B).flatMap
      (expandSlot s first bl₂)).tail.length := fun bl₂ => by
    have h₂ := length_le_flatMap_expand (s := s) (first := first) B bl₂
    simp [expandSlot] at h₂ ⊢
    omega
  -- the value at an opened filling
  have hval : ∀ bl₂, OpenedTwice bl bl₂ 1 0 s P B Q → (B ≠ [] ∨ 0 ∈ bl₂.map Prod.fst) →
      2 ≤ (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail.length →
      normalValue K d F (splitAtEnd (insertCircle s first bl pre) (insertCircle s first bl post)
        (cutItems mk 0 1 (P.flatMap (expandSlot s first bl₂))
          (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
          (((0, lastBrane ((1, lastBrane P) :: B)) :: Q).flatMap
            (expandSlot s first bl₂)).tail)) =
        normalValue K d F (insertCircle s first bl₂
          (splitAtEnd pre post (cutItems mk 0 1 P B Q))) := fun bl₂ ho hB hD =>
    (normalValue_plain hF hn h2 hn' h2' hmod hword rfl ho hB hD).symm
  have hP' : ∀ bl₂ : List (ℕ × List (ℕ × Option L)),
      P.flatMap (expandSlot s first bl₂) ≠ [] := fun bl₂ =>
    List.ne_nil_of_length_pos ((List.length_pos_of_ne_nil hP).trans_le
      (length_le_flatMap_expand P bl₂))
  rcases Nat.lt_or_ge B.length 2 with hB2 | hB2
  swap
  · rw [if_neg (List.ne_nil_of_length_pos (show 0 < B.length by omega)),
      if_neg (show ¬B.length = 1 by omega), add_zero, add_zero]
    by_cases hc : κ (P.length + Q.length)
    · rw [if_pos ⟨hP, hB2, hc⟩, if_neg (not_and_not_right.2 fun _ => hc), add_zero]
      refine openSum_twice_congr hd hab.1 hab.2.1 one_ne_zero hwn hab.2.2 hP fun bl₂ ho => ?_
      rw [if_pos ⟨hP' bl₂, hB2.trans (hB' bl₂), hκ (hlen bl₂ ho) hc⟩,
        hval bl₂ ho (.inl (List.ne_nil_of_length_pos (by omega))) (hB2.trans (hB' bl₂))]
    · rw [if_neg fun hcc => hc hcc.2.2, if_pos ⟨hB2, hc⟩, zero_add]
      refine openSum_twice_congr hd hab.1 hab.2.1 one_ne_zero hwn hab.2.2 hP fun bl₂ ho => ?_
      refine ite_congr (propext ⟨fun hcc => hcc.2.2,
        fun hκ' => ⟨hP' bl₂, hB2.trans (hB' bl₂), hκ'⟩⟩) (fun _ => ?_) fun _ => rfl
      exact hval bl₂ ho (.inl (List.ne_nil_of_length_pos (by omega))) (hB2.trans (hB' bl₂))
  rw [if_neg (show ¬CutCond κ P B Q from fun hcc => absurd hcc.2.1 (by omega)),
    if_neg (show ¬(2 ≤ B.length ∧ ¬κ (P.length + Q.length)) from
      fun hcc => absurd hcc.1 (by omega)),
    zero_add, add_zero]
  have hkk : κ (P.length + Q.length) := hw3 (by simp; omega)
  rcases B with _ | ⟨x, B⟩
  · rw [if_pos rfl, if_neg (show ¬([] : List (ℕ × Option L)).length = 1 by simp), add_zero,
      nodeTerm]
    refine (openSum_twice_congr (B := ([] : List (ℕ × Option L))) hd hab.1 hab.2.1 one_ne_zero hwn
      hab.2.2 hP (H := classValue K d F s first [(1, none)]
        (nodeItems (pre ++ mk (P ++ [] ++ Q) :: post) (lastSlot P))) fun bl₂ ho => ?_).trans
      (by simp [lastSlot])
    have h1 : ([(1, none)].flatMap (expandSlot s first bl₂)).length =
        (((1, lastBrane P) :: ([] : List (ℕ × Option L))).flatMap
          (expandSlot s first bl₂)).tail.length + 1 := by
      simp [expandSlot]
    rw [classValue, h1]
    by_cases hD : 2 ≤ (((1, lastBrane P) :: ([] : List (ℕ × Option L))).flatMap
        (expandSlot s first bl₂)).tail.length
    swap
    · rw [if_neg fun hcc => hD hcc.2.1, if_neg (by omega)]
    have hk : lastSlot P ∈ bl.map Prod.fst := by
      by_contra hk
      simp [expandSlot, ho.blockAt_new_eq_nil hk] at hD
    have h01 : 0 ∈ bl₂.map Prod.fst ∧ 1 ∈ bl₂.map Prod.fst := by
      rw [ho.map_fst_eq,
        show lastSlot ((1, lastBrane P) :: ([] : List (ℕ × Option L))) = 1 from rfl]
      simp [mem_refineAfter, hk]
    rw [if_pos ⟨hP' bl₂, hD, hκ (hlen bl₂ ho) hkk⟩, if_pos (by omega),
      hval bl₂ ho (.inr h01.1) hD]
    obtain ⟨P', z, rfl⟩ : ∃ P' z, P = P' ++ [z] :=
      ⟨_, _, (List.dropLast_append_getLast hP).symm⟩
    rw [lastSlot_append_singleton, nodeItems, map_modifyWord_split hn h2 (x := z.1)
      (by simp [hword]) (fun v hv => if_neg hv), hmod]
    have hzP : ∀ v ∈ P' ++ Q, v.1 ≠ z.1 := fun v hv e => by
      simp only [List.append_nil, List.map_append, List.map_cons, List.append_assoc,
        List.singleton_append, List.nodup_append, List.nodup_cons] at hwn
      rcases List.mem_append.1 hv with hv | hv
      · exact hwn.2.2 v.1 (List.mem_map_of_mem hv) z.1 List.mem_cons_self e
      · exact hwn.2.1.1 (e ▸ List.mem_map_of_mem hv)
    have hflat : ∀ A : List (ℕ × Option L), (∀ v ∈ A, v.1 ≠ z.1) →
        A.flatMap (fun v : ℕ × Option L =>
        if v.1 = z.1 then [v, (0, none)] else [v]) = A := fun A hA =>
      (List.flatMap_congr fun v hv => if_neg (hA v hv)).trans (List.flatMap_singleton' A)
    congr 1
    simp [splitAtEnd, cutItems, insertCircle, List.flatMap_append,
      hflat P' fun v hv => hzP v (List.mem_append_left _ hv),
      hflat Q fun v hv => hzP v (List.mem_append_right _ hv),
      show lastBrane ([] : List (ℕ × Option L)) = none from rfl]
    simp [CellItem.modifyWord, expandSlot_congr_key h01.2 (lastBrane (P' ++ [z])) none]
  · obtain rfl : B = [] := List.eq_nil_of_length_eq_zero
      (by rw [List.length_cons] at hB2; omega)
    simp only [List.length_singleton]
    rw [if_neg (List.cons_ne_nil x []), if_pos trivial, zero_add, pairTerm,
      show lastSlot [x] = x.1 by simp [lastSlot]]
    obtain ⟨P', z, rfl⟩ : ∃ P' z, P = P' ++ [z] :=
      ⟨_, _, (List.dropLast_append_getLast hP).symm⟩
    have hmem : mk (P' ++ [z] ++ [x] ++ Q) ∈ pre ++ mk (P' ++ [z] ++ [x] ++ Q) :: post := by simp
    obtain ⟨e₁, e₂⟩ := nextSlot_symm_of_infix hn hmem (p := z) (x := x.1) (by simp [hword])
      ⟨P'.map Prod.fst, Q.map Prod.fst ++ (P' ++ [z] ++ [x] ++ Q).map Prod.fst, by simp [hword]⟩
    rw [e₁]
    refine ((openSum_twice_congr (B := [x]) hd hab.1 hab.2.1 one_ne_zero hwn hab.2.2 hP
      (H := classValue K d F s first (pairDisc (pre ++ mk (P' ++ [z] ++ [x] ++ Q) :: post) x.1)
        (pairItems (pre ++ mk (P' ++ [z] ++ [x] ++ Q) :: post) x.1)) fun bl₂ ho => ?_).trans
      (by simp [lastSlot]))
    have h1 : ([x, (1, z.2)].flatMap (expandSlot s first bl₂)).length =
        (((1, lastBrane (P' ++ [z])) :: [x]).flatMap (expandSlot s first bl₂)).tail.length +
          1 := by
      simp [expandSlot]
      omega
    rw [classValue, pairDisc, e₂, braneAfter_of_mem hn hmem (z := x) (by simp [hword]),
      show (x.1, x.2) = x from rfl, h1]
    refine ite_congr (propext ⟨fun hcc => by have := hcc.2.1; omega,
      fun hD => ⟨hP' bl₂, by omega, hκ (hlen bl₂ ho) hkk⟩⟩) (fun hD => ?_) fun _ => rfl
    rw [hval bl₂ ho (.inl (List.cons_ne_nil _ _)) (by omega), pairItems, pairDisc, e₂,
      braneAfter_of_mem hn hmem (z := x) (by simp [hword]),
      show (List.map fun v : ℕ × Option L => if v.1 = x.1 then (0, v.2) else v) =
        List.flatMap (fun v : ℕ × Option L => [if v.1 = x.1 then (0, v.2) else v]) from
          funext fun l => List.map_eq_flatMap,
      map_modifyWord_split hn h2 (x := x.1) (by simp [hword]) (fun v hv => by simp [hv]), hmod]
    have hxP : ∀ v ∈ P' ++ [z] ++ Q, v.1 ≠ x.1 := fun v hv e => by
      rw [List.map_append, List.nodup_append, List.map_append, List.nodup_append] at hwn
      rcases List.mem_append.1 hv with hv | hv
      · exact hwn.1.2.2 v.1 (List.mem_map_of_mem hv) x.1 (by simp) e
      · exact hwn.2.2 x.1 (by simp) v.1 (List.mem_map_of_mem hv) e.symm
    have hflat : ∀ A : List (ℕ × Option L), (∀ v ∈ A, v.1 ≠ x.1) →
        A.flatMap (fun v : ℕ × Option L =>
        [if v.1 = x.1 then (0, v.2) else v]) = A := fun A hA =>
      (List.flatMap_congr fun v hv => by rw [if_neg (hA v hv)]).trans (List.flatMap_singleton' A)
    congr 2
    simp [splitAtEnd, cutItems, List.flatMap_append, List.append_assoc, lastBrane,
      hflat P' fun v hv => hxP v (by simp [hv]), hxP z (by simp),
      hflat Q fun v hv => hxP v (by simp [hv])]

end Component

section Items

variable {pre post : List (CellItem L W CI OI OO)}
  (hren : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)

include h hbl hF hren in
/-- **One cut of a disc with room that takes the first slot along.** -/
theorem openSum_head_disc {hd₀ : ℕ × Option L} {B : List (ℕ × Option L)} (hB : 2 ≤ B.length)
    (hR : R = pre ++ .disc (hd₀ :: B) :: post) :
    openSum (lastSlot [hd₀]) 1 (openSum (lastSlot ((1, lastBrane [hd₀]) :: B)) 0 fun bl₂ =>
        if 2 ≤ ([hd₀].flatMap (expandSlot s first bl₂)).length +
            ([(0, lastBrane ((1, lastBrane [hd₀]) :: B))].flatMap
              (expandSlot s first bl₂)).tail.length then
          normalValue K d F (insertCircle s first bl₂
            (splitAtEnd pre post (cutItems disc 0 1 [hd₀] B []))) else 0) bl =
      pairTerm K d F s first R hd₀.1 bl := by
  subst hR
  obtain ⟨hn, h2, hd, hk, hs, hfirst, hent, hn', h2', hends⟩ := h.facts hbl
  obtain ⟨B', q, rfl⟩ : ∃ B' q, B = B' ++ [q] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  have hmem : (CellItem.disc (hd₀ :: (B' ++ [q]))) ∈
      pre ++ (.disc (hd₀ :: (B' ++ [q])) : CellItem L W CI OI OO) :: post := by simp
  obtain ⟨e₁, e₂⟩ := nextSlot_symm_of_infix hn hmem (p := q) (x := hd₀.1)
    (by simp [CellItem.word]) ⟨hd₀.1 :: B'.map Prod.fst, (B' ++ [q]).map Prod.fst,
      by simp [CellItem.word]⟩
  have hlab : lastBrane ((1, lastBrane [hd₀]) :: (B' ++ [q])) = lastBrane (B' ++ [q]) := by
    simp [lastBrane, List.getLast?_cons, List.getLast?_append]
  have hhd : ∀ v ∈ B' ++ [q], v.1 ≠ hd₀.1 := fun v hv e => by
    have := CellItem.nodup_word hn hmem
    simp only [CellItem.word, List.map_cons, List.nodup_cons] at this
    exact this.1 (e ▸ List.mem_map_of_mem hv)
  have hcond : ∀ bl₂, (2 ≤ ([hd₀].flatMap (expandSlot s first bl₂)).length +
      ([(0, lastBrane (B' ++ [q]))].flatMap (expandSlot s first bl₂)).tail.length) =
      (3 ≤ ([hd₀, (0, lastBrane (B' ++ [q]))].flatMap (expandSlot s first bl₂)).length) :=
    fun bl₂ => by simp [expandSlot]; omega
  rw [hlab, pairTerm, pairItems, pairDisc, e₁, e₂, braneAfter_of_mem hn hmem (z := hd₀)
      (by simp [CellItem.word]), show (hd₀.1, hd₀.2) = hd₀ from rfl,
    show (List.map fun v : ℕ × Option L => if v.1 = hd₀.1 then (0, v.2) else v) =
      List.flatMap (fun v : ℕ × Option L => [if v.1 = hd₀.1 then (0, v.2) else v]) from
        funext fun l => List.map_eq_flatMap,
    map_modifyWord_split hn h2 (x := hd₀.1) (by simp [CellItem.word])
      (fun v hv => by simp [hv])]
  have e := openSum_head hF hren hB hn h2 hn' h2'
    (fun x hx => hends x (by simp at hx ⊢; tauto)) hd hk hs hfirst hent (h := hd₀)
  rw [show lastSlot [hd₀] = hd₀.1 by simp [lastSlot],
    show lastSlot ((1, lastBrane [hd₀]) :: (B' ++ [q])) = q.1 by
      rw [← List.cons_append, lastSlot_append_singleton]]
  rw [lastSlot_append_singleton] at e
  simp only [hcond]
  refine e.trans ?_
  have hflat : (B' ++ [q]).flatMap (fun v : ℕ × Option L =>
      [if v.1 = hd₀.1 then (0, v.2) else v]) = B' ++ [q] :=
    (List.flatMap_congr fun v hv => by rw [if_neg (hhd v hv)]).trans (List.flatMap_singleton' _)
  simp [CellItem.modifyWord, hflat, lastBrane]

open Classical in
include h hbl hF in
/-- **One cut around the first slot of an annulus**, by classes. -/
theorem openSum_wrap_cut {c : W} {P B Q : List (ℕ × Option L)}
    (hR : R = pre ++ .annulus c (P ++ B ++ Q) :: post) (hP : P ≠ []) :
    openSum (lastSlot P) 0 (openSum (lastSlot ((0, lastBrane P) :: B)) 1 fun bl₂ =>
        if WrapCond (P.flatMap (expandSlot s first bl₂))
            (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
            (((1, lastBrane ((0, lastBrane P) :: B)) :: Q).flatMap
              (expandSlot s first bl₂)).tail then
          normalValue K d F (splitAtEnd (insertCircle s first bl pre) (insertCircle s first bl post)
            (wrapItems c 0 1 (P.flatMap (expandSlot s first bl₂))
              (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
              (((1, lastBrane ((0, lastBrane P) :: B)) :: Q).flatMap
                (expandSlot s first bl₂)).tail)) else 0) bl =
      (if WrapCond P B Q then
        openSum (lastSlot P) 0 (openSum (lastSlot ((0, lastBrane P) :: B)) 1 fun bl₂ =>
          normalValue K d F (insertCircle s first bl₂
            (splitAtEnd pre post (wrapItems c 0 1 P B Q)))) bl else 0) +
      (if P.length = 1 ∧ Q = [] then pairTerm K d F s first R (lastSlot P) bl else 0) := by
  subst hR
  obtain ⟨hn, h2, hd, hk2, hs, -, -, hn', h2', -⟩ := h.facts hbl
  have hmem : (CellItem.annulus c (P ++ B ++ Q)) ∈
      pre ++ (.annulus c (P ++ B ++ Q) : CellItem L W CI OI OO) :: post := by simp
  have hwn : ((P ++ B ++ Q).map Prod.fst).Nodup := CellItem.nodup_word hn hmem
  have hw2 : ∀ x ∈ (P ++ B ++ Q).map Prod.fst, 2 ≤ x := fun x hx =>
    h2 x (mem_itemSlots.2 ⟨_, hmem, hx⟩)
  have hab : (0 ∉ bl.map Prod.fst ∧ 1 ∉ bl.map Prod.fst) ∧ (0 ≠ s ∧ 1 ≠ s) ∧
      (0 ∉ (P ++ B ++ Q).map Prod.fst ∧ 1 ∉ (P ++ B ++ Q).map Prod.fst) :=
    ⟨⟨fun hm => absurd (hk2 0 hm) (by omega), fun hm => absurd (hk2 1 hm) (by omega)⟩,
      ⟨by omega, by omega⟩, fun hm => absurd (hw2 0 hm) (by omega),
      fun hm => absurd (hw2 1 hm) (by omega)⟩
  have hP' : ∀ bl₂ : List (ℕ × List (ℕ × Option L)),
      P.flatMap (expandSlot s first bl₂) ≠ [] := fun bl₂ =>
    List.ne_nil_of_length_pos ((List.length_pos_of_ne_nil hP).trans_le
      (length_le_flatMap_expand P bl₂))
  have hlen : ∀ bl₂ : List (ℕ × List (ℕ × Option L)),
      P.length + Q.length ≤ (P.flatMap (expandSlot s first bl₂)).length +
        (((1, lastBrane ((0, lastBrane P) :: B)) :: Q).flatMap
          (expandSlot s first bl₂)).tail.length := fun bl₂ => by
    have h₁ := length_le_flatMap_expand (s := s) (first := first) P bl₂
    have h₂ := length_le_flatMap_expand (s := s) (first := first) Q bl₂
    simp [expandSlot] at h₁ h₂ ⊢
    omega
  have hval : ∀ bl₂, OpenedTwice bl bl₂ 0 1 s P B Q →
      2 ≤ (P.flatMap (expandSlot s first bl₂)).length +
        (((1, lastBrane ((0, lastBrane P) :: B)) :: Q).flatMap
          (expandSlot s first bl₂)).tail.length → _ = _ := fun bl₂ ho hD =>
    (normalValue_wrap hF hn h2 hn' h2' rfl ho hD).symm
  by_cases hc : 2 ≤ P.length + Q.length
  · rw [if_pos ⟨hP, hc⟩, if_neg (show ¬(P.length = 1 ∧ Q = []) from fun ⟨h1, hQ⟩ => by
      simp [h1, hQ] at hc), add_zero]
    refine openSum_twice_congr hd hab.1 hab.2.1 zero_ne_one hwn hab.2.2 hP fun bl₂ ho => ?_
    rw [if_pos ⟨hP' bl₂, hc.trans (hlen bl₂)⟩, hval bl₂ ho (hc.trans (hlen bl₂))]
  have hP1 : P.length = 1 := by have := List.length_pos_of_ne_nil hP; omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hP1
  obtain rfl : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [if_neg (show ¬WrapCond [x] B ([] : List (ℕ × Option L)) from fun hcc => hc hcc.2),
    if_pos ⟨hP1, rfl⟩, zero_add, show lastSlot [x] = x.1 by simp [lastSlot], pairTerm]
  have hx : 2 ≤ x.1 := hw2 _ (by simp)
  have hxB : ∀ v ∈ B, v.1 ≠ x.1 := fun v hv e => by
    rw [List.append_nil, List.map_append, List.nodup_append] at hwn
    exact hwn.2.2 x.1 (by simp) v.1 (List.mem_map_of_mem hv) e.symm
  have hflat : B.flatMap (fun v : ℕ × Option L => [if v.1 = x.1 then (0, v.2) else v]) = B :=
    (List.flatMap_congr fun v hv => by rw [if_neg (hxB v hv)]).trans (List.flatMap_singleton' _)
  -- the slot before the first one and its brane
  obtain ⟨X, p, hX⟩ : ∃ X p, x :: B = X ++ [p] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
  obtain ⟨e₁, e₂⟩ := nextSlot_symm_of_infix hn hmem (p := p) (x := x.1)
    (by simp [CellItem.word, hX]) ⟨X.map Prod.fst, B.map Prod.fst, by
      have e : List.map Prod.fst [x] ++ B.map Prod.fst = X.map Prod.fst ++ [p.1] := by
        simpa using congrArg (List.map Prod.fst) hX
      simp only [CellItem.word, List.append_nil, List.map_append]
      conv_rhs => arg 1; rw [e]
      simp⟩
  have hpl : lastBrane ([x] ++ B) = p.2 := by
    rw [List.singleton_append, hX]
    simp [lastBrane]
  rw [e₁]
  refine (openSum_twice_congr (H := classValue K d F s first
      (pairDisc (pre ++ (.annulus c ([x] ++ B ++ []) : CellItem L W CI OI OO) :: post) x.1)
      (pairItems (pre ++ (.annulus c ([x] ++ B ++ []) : CellItem L W CI OI OO) :: post) x.1))
    hd hab.1 hab.2.1 zero_ne_one hwn hab.2.2 hP fun bl₂ ho => ?_).trans ?_
  · rw [classValue, pairItems, pairDisc, e₂, braneAfter_of_mem hn hmem (z := x)
        (by simp [CellItem.word]), show (x.1, x.2) = x from rfl,
      show (List.map fun v : ℕ × Option L => if v.1 = x.1 then (0, v.2) else v) =
        List.flatMap (fun v : ℕ × Option L => [if v.1 = x.1 then (0, v.2) else v]) from
          funext fun l => List.map_eq_flatMap,
      map_modifyWord_split hn h2 (x := x.1) (by simp [CellItem.word])
        (fun v hv => by simp [hv])]
    have h1 : ([x, (1, p.2)].flatMap (expandSlot s first bl₂)).length =
        ([x].flatMap (expandSlot s first bl₂)).length +
          (((1, lastBrane ((0, lastBrane [x]) :: B)) :: ([] : List (ℕ × Option L))).flatMap
            (expandSlot s first bl₂)).tail.length + 1 := by
      simp [expandSlot]
      omega
    rw [h1]
    refine ite_congr (propext ⟨fun hcc => by have := hcc.2; omega,
      fun hD => ⟨hP' bl₂, by omega⟩⟩) (fun hD => ?_) fun _ => rfl
    rw [hval bl₂ ho (by omega)]
    congr 2
    simp only [List.singleton_append] at hpl
    simp [splitAtEnd, wrapItems, CellItem.modifyWord, hflat, lastBrane] at hpl ⊢
    simp [hpl]
  · rw [show lastSlot [x] = x.1 by simp [lastSlot]]
    rcases List.eq_nil_or_concat B with rfl | ⟨B', q, rfl⟩
    · obtain ⟨rfl, hxp⟩ := List.append_inj' (s₁ := ([] : List (ℕ × Option L))) hX rfl
      obtain rfl : x = p := by simpa using hxp
      rw [show lastSlot ((0, lastBrane [x]) :: ([] : List (ℕ × Option L))) = 0 by simp [lastSlot]]
      exact openSum_openSum_new (by omega) (by omega) hd hab.1.1 _
    · rw [List.concat_eq_append] at hX hxB ⊢
      obtain ⟨-, hqp⟩ := List.append_inj' (s₁ := x :: B') hX rfl
      obtain rfl : q = p := by simpa using hqp
      rw [← List.cons_append, lastSlot_append_singleton]
      exact openSum_comm (fun e => hxB q (by simp) e.symm) (by omega)
        (fun e => absurd (hw2 q.1 (by simp)) (by omega)) _ _

/-- A slot of a component without room gets nothing. -/
theorem blockAt_eq_nil_of_not_isStable {y : CellItem L W CI OI OO} (hn : (itemSlots R).Nodup)
    (hy : y ∈ R)
    (hun : y.isStable = false) (hbl : bl ∈ fillings (hasRoom R) C rest) :
    ∀ z ∈ y.word, blockAt bl z.1 = [] := fun z hz => by
  by_contra hne
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rw [blockAt, Option.getD_eq_iff] at hne
  cases e : bl.lookup z.1 with
  | none => simp [blockAt, e] at hv
  | some B =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
    have := (mem_fillings.1 hbl).2.2 (z.1, B) (by simp)
      (by rw [hasRoom_of_mem hn hy (List.mem_map_of_mem hz), hun])
    simp [blockAt, e] at hv this
    simp [this] at hv

open Classical in
include h hbl hF hren in
/-- **The cuts of one component**, by classes. -/
theorem splitValue_insertCircle {y : CellItem L W CI OI OO} (hR : R = pre ++ y :: post) :
    splitValue K d F (insertCircle s first bl pre)
        (y.modifyWord (List.flatMap (expandSlot s first bl))) (insertCircle s first bl post) =
      regularTerm K d F s first bl pre y post +
        if y.isStable then ((y.word.map Prod.fst).map fun k =>
          nodeTerm K d F s first R k bl + pairTerm K d F s first R k bl).sum else 0 := by
  subst hR
  obtain ⟨hn, h2, hd, hk2, hs, -, -, -, -, -⟩ := h.facts hbl
  have hmem : y ∈ pre ++ y :: post := by simp
  have hwn := CellItem.nodup_word hn hmem
  have hw2 : ∀ x ∈ y.word.map Prod.fst, 2 ≤ x := fun x hx => h2 x (mem_itemSlots.2 ⟨_, hmem, hx⟩)
  have h0 : ∀ {n}, n < 2 → n ∉ bl.map Prod.fst ∧ n ≠ s ∧ n ∉ y.word.map Prod.fst :=
    fun {n} hn' => ⟨fun hm => absurd (hk2 n hm) (by omega), by omega,
      fun hm => absurd (hw2 n hm) (by omega)⟩
  obtain ⟨ha₁, hs₁, hwa₁⟩ := h0 (n := 1) (by omega)
  obtain ⟨ha₀, hs₀, hwa₀⟩ := h0 (n := 0) (by omega)
  have hnp : ∀ (w : List (ℕ × Option L)) (G : ℕ → M),
      ((w.map Prod.fst).map G).sum = (w.map fun z => G z.1).sum := fun w G => by
    simp [List.map_map, Function.comp_def]
  have hguard : ∀ (κ : ℕ → Prop) {v : List (ℕ × Option L)} (G : List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → M),
      cutSum (fun P B Q => if CutCond κ P B Q then G P B Q else 0) v =
        cutSum (fun P B Q => if P = [] then 0 else if CutCond κ P B Q then G P B Q else 0) v :=
    fun κ v G => cutSum_congr fun P B Q _ => by
      by_cases hP : P = [] <;> simp [hP, CutCond]
  cases y with
  | disc w =>
    simp only [CellItem.word] at hwn hwa₁ hwa₀ ⊢
    simp only [CellItem.modifyWord, splitValue, regularTerm]
    by_cases h3 : 3 ≤ w.length
    swap
    · have hw : w.flatMap (expandSlot s first bl) =
          w.flatMap (fun z => [cornerRelabel s first bl z]) :=
        List.flatMap_congr fun z hz => by
          rw [expandSlot,
            blockAt_eq_nil_of_not_isStable hn hmem (by simp [CellItem.isStable]; omega)
            hbl z hz]
      have hlen : (w.flatMap (expandSlot s first bl)).length = w.length := by
        simp [hw]
      have hz : ∀ {v : List (ℕ × Option L)} {G : List (ℕ × Option L) → List (ℕ × Option L) →
          List (ℕ × Option L) → M}, v.length ≤ 2 →
          cutSum (fun P B Q => if CutCond (2 ≤ ·) P B Q then G P B Q else 0) v = 0 :=
        fun {v G} hv => (cutSum_congr fun P B Q e => if_neg fun hc => by
          have := congrArg List.length e
          simp at this
          have := hc.2.1
          have := List.length_pos_of_ne_nil hc.1
          omega).trans (by simp [cutSum, wordSum_zero])
      rw [hz (by omega), hz (by omega), if_neg (by simp [CellItem.isStable]; omega), add_zero]
    rw [if_pos (by simpa [CellItem.isStable] using h3), hguard,
      cutSum_flatMap_expand hd ha₁ ha₀ hs₁ hs₀ one_ne_zero w hwn hwa₁ hwa₀,
      cutSum_congr (G := fun P B Q =>
        (if CutCond (2 ≤ ·) P B Q then
          openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
            normalValue K d F (insertCircle s first bl₂
              (splitAtEnd pre post (cutItems disc 0 1 P B Q)))) bl else 0) +
        (if P ≠ [] ∧ B = [] then nodeTerm K d F s first (pre ++ .disc w :: post) (lastSlot P) bl
          else 0) +
        (if P ≠ [] ∧ B.length = 1 then
          pairTerm K d F s first (pre ++ .disc w :: post) (lastSlot B) bl else 0) +
        (if P.length = 1 ∧ Q = [] then
          openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
            if 2 ≤ (P.flatMap (expandSlot s first bl₂)).length +
                ([(0, lastBrane ((1, lastBrane P) :: B))].flatMap
                  (expandSlot s first bl₂)).tail.length then
              normalValue K d F (insertCircle s first bl₂
                (splitAtEnd pre post (cutItems disc 0 1 P B []))) else 0) bl else 0))
        fun P B Q e => ?_,
      cutSum_add, cutSum_add, cutSum_add, cutSum_middle_nil
        (fun k => nodeTerm K d F s first (pre ++ .disc w :: post) k bl),
      cutSum_middle_singleton (fun k => pairTerm K d F s first (pre ++ .disc w :: post) k bl)]
    · obtain ⟨z, T, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
        (by omega : 0 < w.length))
      rw [cutSum_head (fun P B => openSum (lastSlot P) 1
          (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
            if 2 ≤ (P.flatMap (expandSlot s first bl₂)).length +
                ([(0, lastBrane ((1, lastBrane P) :: B))].flatMap
                  (expandSlot s first bl₂)).tail.length then
              normalValue K d F (insertCircle s first bl₂
                (splitAtEnd pre post (cutItems disc 0 1 P B []))) else 0) bl),
        openSum_head_disc h hbl hF hren (by simp at h3; omega) rfl, hnp, List.sum_map_add]
      simp only [List.map_cons, List.sum_cons, List.tail_cons]
      abel
    · by_cases hP : P = []
      · simp [hP, CutCond]
      rw [if_neg hP]
      refine (openSum_plain_cut h hbl hF (mk := disc) (fun _ _ => rfl) (fun _ => rfl) rfl
        (κ := (2 ≤ ·)) (fun hij hi => le_trans hi hij) (fun {i} hi => by omega)
        (by rw [List.append_assoc, e]) hP).trans ?_
      have hlen : P.length + (B.length + Q.length) = w.length := by
        simpa [List.length_append] using congrArg List.length e
      congr 1
      · simp [hP]
      · have hiff : (2 ≤ B.length ∧ ¬2 ≤ P.length + Q.length) ↔ P.length = 1 ∧ Q = [] := by
          have := List.length_pos_of_ne_nil hP
          constructor
          · exact fun ⟨_, hc⟩ => ⟨by omega, List.eq_nil_of_length_eq_zero (by omega)⟩
          · rintro ⟨h1, rfl⟩
            simp at hlen ⊢
            omega
        refine ite_congr (propext hiff) (fun hc => ?_) fun _ => rfl
        obtain rfl := hc.2
        convert rfl
  | annulus c w =>
    simp only [CellItem.word] at hwn hwa₁ hwa₀ ⊢
    simp only [CellItem.modifyWord, splitValue, regularTerm]
    have hwg : ∀ {v : List (ℕ × Option L)} (G : List (ℕ × Option L) →
        List (ℕ × Option L) → List (ℕ × Option L) → M),
        cutSum (fun P B Q => if WrapCond P B Q then G P B Q else 0) v =
          cutSum (fun P B Q => if P = [] then 0 else if WrapCond P B Q then G P B Q else 0) v :=
      fun {v} G => cutSum_congr fun P B Q _ => by
        by_cases hP : P = [] <;> simp [hP, WrapCond]
    rw [if_pos (by simp [CellItem.isStable]), hguard, hwg,
      cutSum_flatMap_expand hd ha₁ ha₀ hs₁ hs₀ one_ne_zero w hwn hwa₁ hwa₀,
      cutSum_flatMap_expand hd ha₀ ha₁ hs₀ hs₁ zero_ne_one w hwn hwa₀ hwa₁]
    refine (congrArg₂ (· + ·) (cutSum_congr (G := fun P B Q =>
        (if CutCond (fun _ => True) P B Q then
          openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
            normalValue K d F (insertCircle s first bl₂
              (splitAtEnd pre post (cutItems (annulus c) 0 1 P B Q)))) bl else 0) +
        (if P ≠ [] ∧ B = [] then
          nodeTerm K d F s first (pre ++ .annulus c w :: post) (lastSlot P) bl else 0) +
        (if P ≠ [] ∧ B.length = 1 then
          pairTerm K d F s first (pre ++ .annulus c w :: post) (lastSlot B) bl else 0))
        fun P B Q e => ?_) (cutSum_congr (G := fun P B Q =>
        (if WrapCond P B Q then
          openSum (lastSlot P) 0 (openSum (lastSlot ((0, lastBrane P) :: B)) 1 fun bl₂ =>
            normalValue K d F (insertCircle s first bl₂
              (splitAtEnd pre post (wrapItems c 0 1 P B Q)))) bl else 0) +
        (if P.length = 1 ∧ Q = [] then
          pairTerm K d F s first (pre ++ .annulus c w :: post) (lastSlot P) bl else 0))
        fun P B Q e => ?_)).trans ?_
    · by_cases hP : P = []
      · simp [hP, CutCond]
      rw [if_neg hP]
      refine (openSum_plain_cut h hbl hF (mk := annulus c) (fun _ _ => rfl) (fun _ => rfl) rfl
        (κ := fun _ => True) (fun _ _ => trivial) (fun _ => trivial)
        (by rw [List.append_assoc, e]) hP).trans ?_
      simp [hP]
    · by_cases hP : P = []
      · simp [hP, WrapCond]
      rw [if_neg hP]
      exact openSum_wrap_cut h hbl hF (by rw [List.append_assoc, e]) hP
    rw [cutSum_add, cutSum_add, cutSum_middle_nil
        (fun k => nodeTerm K d F s first (pre ++ .annulus c w :: post) k bl),
      cutSum_middle_singleton
        (fun k => pairTerm K d F s first (pre ++ .annulus c w :: post) k bl), cutSum_add]
    cases w with
    | nil => simp [cutSum, wordSum, CutCond, WrapCond]
    | cons z T =>
      rw [cutSum_head (fun P _ =>
          pairTerm K d F s first (pre ++ .annulus c (z :: T) :: post) (lastSlot P) bl),
        hnp, List.sum_map_add, show lastSlot [z] = z.1 by simp [lastSlot]]
      simp only [List.map_cons, List.sum_cons, List.tail_cons]
      abel
  | _ => simp [splitValue, regularTerm, CellItem.modifyWord, CellItem.isStable]

open Classical in
include h hbl hF hren in
/-- **The degenerations of a glued list**, by classes. -/
theorem itemSum_splitValue_insertCircle :
    itemSum (splitValue K d F) [] (insertCircle s first bl R) =
      itemSum (regularTerm K d F s first bl) [] R +
        ((stableSlots R).map fun k => nodeTerm K d F s first R k bl).sum +
        ((stableSlots R).map fun k => pairTerm K d F s first R k bl).sum := by
  rw [show insertCircle s first bl R =
      R.map (CellItem.modifyWord (List.flatMap (expandSlot s first bl))) from rfl,
    show ([] : List (CellItem L W CI OI OO)) =
      [].map (CellItem.modifyWord (List.flatMap (expandSlot s first bl))) from rfl, itemSum_map,
    List.map_nil]
  refine (itemSum_congr (g := fun A y B => regularTerm K d F s first bl A y B +
      if y.isStable then ((y.word.map Prod.fst).map fun k =>
        nodeTerm K d F s first R k bl + pairTerm K d F s first R k bl).sum else 0) fun A y B e =>
      splitValue_insertCircle h hbl hF hren (by simpa using e)).trans ?_
  rw [itemSum_add, sum_stableSlots (fun k => nodeTerm K d F s first R k bl +
      pairTerm K d F s first R k bl), List.sum_map_add, add_assoc]

end Items

end ChainFactorization
