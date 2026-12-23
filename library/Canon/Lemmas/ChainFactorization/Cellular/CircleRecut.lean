/-
The corners of a circle after gluing the annulus of another one.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleStates
import Canon.Lemmas.ChainFactorization.Cellular.RecutSplit

/-!
# Re-cut corners

A circle `c` may have corners on the annulus of a circle `e`.  When `e` is glued, such a corner is
followed by the corners of the circle of `e` that the slots placed after it reach before the next
slot of the annulus: the corners are re-cut.

* `ChainFactorization.recutData`: the data of re-cutting two circles of a list.
* `ChainFactorization.CirclePair.cornersOf_recut`: the corners after gluing.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- A chain is checked at each pair of neighbours. -/
theorem isChain_of_forall_split {A : Type*} {r : A → A → Prop} {l : List A}
    (h : ∀ P a b Q, l = P ++ a :: b :: Q → r a b) : List.IsChain r l := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton a
    | cons b l =>
      exact List.isChain_cons_cons.2
        ⟨h [] a b l rfl, ih fun P x y Q e => h (a :: P) x y Q (by rw [e]; rfl)⟩

/-- Segments that follow one another form a chain. -/
theorem isChain_flatMap_segments {r : ℕ → ℕ → Prop} {f : ℕ → ℕ} {seg : ℕ → List ℕ} {z : ℕ} :
    ∀ C : List ℕ, (∀ x ∈ C, (∃ t, seg x = x :: t) ∧ List.IsChain r (seg x) ∧
        ∀ a, (seg x).getLast? = some a → r a (f x)) →
      List.IsChain (fun a b => f a = b) (C ++ [z]) → List.IsChain r (C.flatMap seg ++ [z])
  | [], _, _ => List.IsChain.singleton z
  | x :: C, hs, hC => by
    obtain ⟨-, h2, h3⟩ := hs x List.mem_cons_self
    rw [List.cons_append] at hC
    have hC' := List.isChain_cons.1 hC
    rw [List.flatMap_cons, List.append_assoc]
    refine List.isChain_append.2 ⟨h2, isChain_flatMap_segments C
      (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hC'.2, fun a ha b hb => ?_⟩
    have hfx : b = f x := by
      cases C with
      | nil => exact (Option.some.inj hb).symm.trans (hC'.1 z rfl).symm
      | cons y C =>
        obtain ⟨s, hy⟩ := (hs y (by simp)).1
        rw [List.flatMap_cons, hy] at hb
        exact (Option.some.inj hb).symm.trans (hC'.1 y rfl).symm
    exact hfx ▸ h3 a ha

/-- The first entry of a list and those filled in up to a block end with the last placed. -/
theorem getLast?_names (first : ℕ × Option L) (P : List (ℕ × List (ℕ × Option L))) :
    (first.1 :: (P.flatMap Prod.snd).map Prod.fst).getLast? = some (lastPlaced first P).1 := by
  obtain ⟨u, hu⟩ := exists_append_lastPlaced first P
  rw [← List.map_cons, hu]
  simp

/-- The slot `a` with the brane after it. -/
def slotPair (G : List (CellItem L W CI OI OO)) (a : ℕ) : ℕ × Option L := (a, braneAfter G a)

/-- Blocks of slots with their branes. -/
def pairBlocks (G : List (CellItem L W CI OI OO)) (Q : List (ℕ × List ℕ)) :
    List (ℕ × List (ℕ × Option L)) :=
  Q.map fun b => (b.1, b.2.map (slotPair G))

@[simp]
theorem map_fst_map_slotPair (G : List (CellItem L W CI OI OO)) (l : List ℕ) :
    (l.map (slotPair G)).map Prod.fst = l := by
  simp [slotPair, Function.comp_def]

/-- The slots of blocks with their branes. -/
theorem flatMap_pairBlocks (G : List (CellItem L W CI OI OO)) (Q : List (ℕ × List ℕ)) :
    (pairBlocks G Q).flatMap Prod.snd = (Q.flatMap Prod.snd).map (slotPair G) := by
  simp [pairBlocks, List.flatMap_map, List.map_flatMap]

@[simp]
theorem map_fst_pairBlocks (G : List (CellItem L W CI OI OO)) (Q : List (ℕ × List ℕ)) :
    (pairBlocks G Q).map Prod.fst = Q.map Prod.fst := by
  simp [pairBlocks, Function.comp_def]

/-- A word of the list, slot by slot. -/
theorem map_slotPair_word {G : List (CellItem L W CI OI OO)} (hn : (itemSlots G).Nodup)
    {x : CellItem L W CI OI OO} (hx : x ∈ G) {w : List (ℕ × Option L)} (hw : ∀ z ∈ w, z ∈ x.word) :
    (w.map Prod.fst).map (slotPair G) = w := by
  rw [List.map_map]
  refine (List.map_congr_left fun z hz => ?_).trans (List.map_id w)
  simp [slotPair, braneAfter_of_mem hn hx (hw z hz)]

variable [DecidableEq W] [DecidableEq CI]

/-- The data of re-cutting the circle `c` at the annulus of `e`. -/
def recutData (c e : W × CI) (G : List (CellItem L W CI OI OO)) : Recut ℕ where
  first := ((wordAt G e.1).map Prod.fst).headD 0
  rest := ((wordAt G e.1).map Prod.fst).tail
  mark := slotAt G e.2
  marks := (cornersOf G (slotAt G e.2)).tail
  corners := cornersOf G (slotAt G c.2)
  entries := ((wordAt G c.1).map Prod.fst).tail

/-- Two circles of a list, the corners of `e` avoiding both annuli and those of `c` its own. -/
structure CirclePair (c e : W × CI) (G : List (CellItem L W CI OI OO)) : Prop where
  left : HasCircle c G
  right : HasCircle e G
  ne_annulus : c.1 ≠ e.1
  ne_closed : c.2 ≠ e.2
  left_off : CornersOff c c G
  right_off : CornersOff e e G
  right_off_left : CornersOff e c G

namespace CirclePair

variable {c e : W × CI} {G : List (CellItem L W CI OI OO)} (h : CirclePair c e G)
include h

/-- The two annuli share no slot. -/
theorem words_disjoint {x : ℕ} (hx : x ∈ (wordAt G e.1).map Prod.fst) :
    x ∉ (wordAt G c.1).map Prod.fst := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  exact h.left.notMem_word h.right.annulus_mem
    (by simp [CellItem.annulusIndex, h.ne_annulus.symm]) hz

theorem isValid : (recutData c e G).IsValid := by
  obtain ⟨cf, cr, hc⟩ := h.left.exists_word
  obtain ⟨ef, er, he⟩ := h.right.exists_word
  obtain ⟨D, hD⟩ := h.right.circle.head
  have hnc : ((wordAt G c.1).map Prod.fst).Nodup :=
    CellItem.nodup_word h.left.wellFormed.nodup_slots h.left.annulus_mem
  have hne : ((wordAt G e.1).map Prod.fst).Nodup :=
    CellItem.nodup_word h.left.wellFormed.nodup_slots h.right.annulus_mem
  have hnD := h.right.circle.nodup
  refine ⟨?_, h.left.circle.nodup, fun x hx => ⟨?_, fun hm => ?_⟩⟩
  · have he1 := h.right_off
    have he2 := h.right_off_left
    have hdis := @words_disjoint _ _ _ _ _ _ _ _ _ _ h
    simp only [CornersOff, recutData, hc, he, hD, List.map_cons, List.headD_cons, List.tail_cons]
      at hnc hne hnD he1 he2 hdis ⊢
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hne, hnD, fun a ha b hb hab =>
      he1 b hb (hab ▸ ha)⟩, (List.nodup_cons.1 hnc).2, fun a ha b hb hab => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hdis ha (List.mem_cons_of_mem _ (hab ▸ hb))
    · exact he2 a ha (List.mem_cons_of_mem _ (hab ▸ hb))
  · simp only [recutData, hD, List.tail_cons]
    rw [← hD]
    exact h.left.corners_disjoint h.right h.ne_closed hx
  · simp only [recutData, hc, List.map_cons, List.tail_cons] at hm
    exact h.left_off x hx (by rw [hc]; exact List.mem_cons_of_mem _ hm)

variable {ef : ℕ × Option L} {er : List (ℕ × Option L)} (he : wordAt G e.1 = ef :: er)
  {Q : List (ℕ × List ℕ)}
  (hQ : Q ∈ fillings (hasRoom G) (cornersOf G (slotAt G e.2)) (er.map Prod.fst))
include he hQ

/-- The spreading is one of the re-cut data. -/
theorem spreading_data : Q.map Prod.fst = (recutData c e G).mark :: (recutData c e G).marks ∧
    Q.flatMap Prod.snd = (recutData c e G).rest ∧
      pairBlocks G Q ∈ fillings (hasRoom G) (cornersOf G (slotAt G e.2)) er := by
  obtain ⟨hk, hf, hr⟩ := mem_fillings.1 hQ
  obtain ⟨D, hD⟩ := h.right.circle.head
  refine ⟨?_, ?_, mem_fillings.2 ⟨by simpa using hk, ?_, ?_⟩⟩
  · simp [recutData, hk, hD]
  · simp [recutData, hf, he]
  · rw [flatMap_pairBlocks, hf]
    exact map_slotPair_word h.left.wellFormed.nodup_slots h.right.annulus_mem fun z hz => by
      simp [CellItem.word, he, hz]
  · intro b hb hbr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    simp [hr a ha hbr]

/-- The last slot placed before a block, by name. -/
theorem anchor_name {P P' : List (ℕ × List ℕ)} {y : ℕ} {B : List ℕ}
    (hs : Q = P ++ (y, B) :: P') (hne : P ≠ []) {v : ℕ} {M₁ M₂ W₁ : List ℕ}
    (hseg : (recutData c e G).segment Q v = v :: M₁ ++ y :: M₂)
    (hO : (recutData c e G).olds P = W₁.flatMap ((recutData c e G).segment Q) ++ v :: M₁)
    (hv : v ∈ (recutData c e G).first :: (recutData c e G).rest) :
    (lastPlaced ef (pairBlocks G P)).1 = v := by
  obtain ⟨hk, hf, -⟩ := h.spreading_data he hQ
  have e1 := (getLast?_names ef (pairBlocks G P)).symm
  rw [flatMap_pairBlocks, map_fst_map_slotPair] at e1
  have e2 := Recut.getLast?_follow h.isValid hk hf (f := fun _ => []) (by simp) hs hne hseg hO hv
  simp only [List.nil_append, List.flatMap_singleton'] at e2
  have e3 : (v :: List.flatMap (fun _ : ℕ => ([] : List ℕ)) (v :: M₁)).getLast? = some v := by
    rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    rfl
  rw [e3] at e2
  have hfirst : (recutData c e G).first = ef.1 := by simp [recutData, he]
  rw [hfirst] at e2
  exact Option.some.inj (e1.trans e2)

/-- **The corners of `c` after gluing `e` are re-cut.** -/
theorem cornersOf_recut :
    cornersOf (G.map (glueItem e.1 (slotAt G e.2) ef (pairBlocks G Q))) (slotAt G c.2) =
      (recutData c e G).recutCorners Q := by
  obtain ⟨hk, hf, hP⟩ := h.spreading_data he hQ
  set R := recutData c e G with hR
  set G' := G.map (glueItem e.1 (slotAt G e.2) ef (pairBlocks G Q)) with hG'
  have hv := h.isValid
  have hi := h.right.insertion he h.right_off hP
  have hstep : boundaryStep G' = _ := h.right.boundaryStep_glued he h.right_off hP
  have hp := h.right.perm_wordAt
  rw [he] at hp
  obtain ⟨hnext, hopp, -⟩ := h.right.wellFormed.perm_data hp
  obtain ⟨hc', -, hs'⟩ := h.right.hasCircle_glued he h.right_off hP h.left h.ne_annulus
  have hword : R.first :: R.rest = (ef :: er).map Prod.fst := by simp [hR, recutData, he]
  have hfirst : R.first = ef.1 := by simp [hR, recutData, he]
  have hhead : ∀ y, R.head y = renameMark (slotAt G e.2) ef y := fun y => by
    rw [Recut.head, renameMark, hfirst]
    rfl
  have hitem : ∀ {P P' : List (ℕ × List ℕ)} {x : ℕ} {B : List ℕ}, Q = P ++ (x, B) :: P' →
      ∃ i ∈ G.filter (offCircle e), ∃ z ∈ i.word, z.1 = x := fun {P P' x B} hs => by
    have hx : x ∈ (pairBlocks G Q).map Prod.fst := by rw [map_fst_pairBlocks, hs]; simp
    obtain ⟨i, hi', hix⟩ := mem_itemSlots.1 (hi.corner_mem_others hx)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hix
    exact ⟨i, hi', z, hz, rfl⟩
  -- inside a segment the boundary crosses from group to group
  have hcross : ∀ v ∈ R.first :: R.rest, ∀ M₁ y M₂, R.segment Q v = v :: M₁ ++ y :: M₂ →
      ∀ a, (v :: M₁).getLast? = some a → boundaryStep G' a = y := by
    intro v hvw M₁ y M₂ hseg a ha
    have hym : y ∈ R.marks := Recut.mem_segment_tail hv hk hf (x := v) (by
      show y ∈ (R.segment Q v).tail
      rw [hseg]
      simp)
    obtain ⟨⟨y', B⟩, hb, hy'⟩ := List.mem_map.1 (hk ▸ List.mem_cons_of_mem _ hym :
      y ∈ Q.map Prod.fst)
    dsimp only at hy'
    subst hy'
    obtain ⟨P, P', hs⟩ := List.append_of_mem hb
    have hne : P ≠ [] := fun hP0 => by
      rw [hP0] at hs
      rw [hs, List.nil_append, List.map_cons, List.cons.injEq] at hk
      exact Recut.mark_notMem hv (hk.1 ▸ hym)
    obtain ⟨v', N₁, N₂, W₁, W₂, hW, hseg', hO⟩ := Recut.exists_split_mark hv hk hf hs hne
    obtain rfl : v' = v := Recut.segment_unique hv hk hf (u := y') (by rw [hW]; simp) hvw
      (by rw [hseg']; simp) (by rw [hseg]; simp)
    have hnd : (R.segment Q v').Nodup :=
      (List.nodup_flatMap.1 (Recut.olds_eq_flatMap hv hk hf ▸
        (Recut.olds_data hv hk hf).2.2.1)).1 v' hvw
    obtain rfl : M₁ = N₁ := by
      have := eq_of_append_cons_eq (hseg.symm.trans hseg') (hseg ▸ hnd)
      simpa using this
    obtain ⟨P₀, ⟨x, B₀⟩, rfl⟩ := (List.eq_nil_or_concat P).resolve_left hne
    rw [List.concat_eq_append] at hs hO
    have hlast : (R.head x :: B₀).getLast? = some a := by
      have := congrArg List.getLast? hO
      simp only [Recut.olds, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at this
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
      rw [this]
      exact ha
    obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.1 hlast
    obtain ⟨i, hi', z, hz, rfl⟩ := hitem (P := P₀) (by simpa using hs)
    rw [hhead] at hu
    have := hi.step_cross hi' hz (P := pairBlocks G P₀) (Q := pairBlocks G P')
      (B := B₀.map (slotPair G)) (x' := y') (B' := B.map (slotPair G))
      (by rw [hs]; simp [pairBlocks]) (u := u) (y := a) (by rw [map_fst_map_slotPair]; exact hu)
    rw [hstep]
    exact this.1
  -- the last slot of a segment steps like its corner
  have hlastseg : ∀ v ∈ R.first :: R.rest, ∀ a, (R.segment Q v).getLast? = some a →
      boundaryStep G' a = boundaryStep G v := by
    intro v hvw a ha
    have ham : a ∈ R.segment Q v := List.mem_of_getLast? ha
    have hanchor : circleAnchor (slotAt G e.2) ef (pairBlocks G Q) a = v := by
      rcases Recut.mem_segment hv hk hf ham with rfl | ⟨-, hm⟩
      · refine IsCircleInsertion.circleAnchor_of_notMem ?_
        rw [map_fst_pairBlocks, hk]
        exact Recut.word_off_marks hv hvw
      · obtain ⟨⟨y', B⟩, hb, hy'⟩ := List.mem_map.1 (hk ▸ List.mem_cons_of_mem _ hm :
          a ∈ Q.map Prod.fst)
        dsimp only at hy'
        subst hy'
        obtain ⟨P, P', hs⟩ := List.append_of_mem hb
        have hne : P ≠ [] := fun hP0 => by
          rw [hP0] at hs
          rw [hs, List.nil_append, List.map_cons, List.cons.injEq] at hk
          exact Recut.mark_notMem hv (hk.1 ▸ hm)
        obtain ⟨v', N₁, N₂, W₁, W₂, hW, hseg', hO⟩ := Recut.exists_split_mark hv hk hf hs hne
        have hv' : v' ∈ R.first :: R.rest := by rw [hW]; simp
        obtain rfl : v' = v := Recut.segment_unique hv hk hf hv' hvw (by rw [hseg']; simp) ham
        have := hi.anchor_corner (P := pairBlocks G P) (x := y') (B := B.map (slotPair G))
          (Q := pairBlocks G P') (by rw [hs]; simp [pairBlocks])
        rw [← hhead, Recut.head_of_mem hv hm] at this
        rw [this]
        exact h.anchor_name he hQ hs hne hseg' hO hv'
    have haO : a ∈ R.olds Q := by
      rw [Recut.olds_eq_flatMap hv hk hf]
      exact List.mem_flatMap.2 ⟨v, hvw, ham⟩
    obtain ⟨⟨x, B⟩, hb, hab⟩ := List.mem_flatMap.1 haO
    obtain ⟨P, P', hs⟩ := List.append_of_mem hb
    obtain ⟨u, w, huw⟩ := List.append_of_mem hab
    obtain ⟨i, hi', z, hz, rfl⟩ := hitem hs
    have hsb : pairBlocks G Q =
        pairBlocks G P ++ (z.1, B.map (slotPair G)) :: pairBlocks G P' := by
      rw [hs]; simp [pairBlocks]
    have huw' : renameMark (slotAt G e.2) ef z.1 :: (B.map (slotPair G)).map Prod.fst =
        u ++ a :: w := by
      rw [map_fst_map_slotPair, ← hhead]
      exact huw
    have hns : nextSlot (insertCircle (slotAt G e.2) ef (pairBlocks G Q)
        (G.filter (offCircle e))) a = nextSlot G v := by
      cases w with
      | cons b w => rw [(hi.step_inner hi' hz hsb huw').1, hanchor, hnext]
      | nil =>
        cases P' with
        | nil => rw [(hi.step_last hi' hz hsb huw').1, hanchor, hnext]
        | cons q P'' =>
          exfalso
          obtain ⟨y, B'⟩ := q
          have hs2 : Q = (P ++ [(z.1, B)]) ++ (y, B') :: P'' := by rw [hs]; simp
          obtain ⟨v', N₁, N₂, W₁, W₂, hW, hseg', hO⟩ :=
            Recut.exists_split_mark hv hk hf hs2 (by simp)
          have hlast : (v' :: N₁).getLast? = some a := by
            have := congrArg List.getLast? hO
            simp only [Recut.olds, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil] at this
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
            rw [← this]
            simp only at huw
            rw [huw]
            simp
          have hmem : a ∈ v' :: N₁ := List.mem_of_getLast? hlast
          obtain rfl : v' = v := Recut.segment_unique hv hk hf (by rw [hW]; simp) hvw
            (by rw [hseg']; exact List.mem_append_left _ hmem) ham
          have hnd : (R.segment Q v').Nodup :=
            (List.nodup_flatMap.1 (Recut.olds_eq_flatMap hv hk hf ▸
              (Recut.olds_data hv hk hf).2.2.1)).1 v' hvw
          rw [hseg'] at ha hnd
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
          exact (List.nodup_append.1 hnd).2.2 a hmem a (List.mem_of_getLast? ha) rfl
    rw [hstep, boundaryStep_apply, boundaryStep_apply, hns,
      IsCircleInsertion.oppositeEnd_insertCircle (e := e.1) (rest := er) (ci := e.2), hopp]
  -- the re-cut corners are the circle
  have hC := h.left.circle
  obtain ⟨C', hC'⟩ := hC.head
  have hRC : R.corners = cornersOf G (slotAt G c.2) := rfl
  have hcyc : R.recutCorners Q = slotAt G c.2 ::
      (blockOf (runs R.inWord (R.olds Q)) (slotAt G c.2) ++ C'.flatMap (R.segment Q)) := by
    rw [Recut.recutCorners, hRC, hC', List.flatMap_cons, Recut.segment, List.cons_append]
  have hchain : List.IsChain (fun a b => boundaryStep G' a = b)
      (R.recutCorners Q ++ [slotAt G c.2]) := by
    refine isChain_flatMap_segments (f := boundaryStep G) R.corners (fun x hx => ?_) ?_
    · refine ⟨⟨_, rfl⟩, ?_⟩
      by_cases hxw : x ∈ R.first :: R.rest
      · refine ⟨isChain_of_forall_split fun P a b P' hs => ?_, hlastseg x hxw⟩
        cases P with
        | nil =>
          simp only [List.nil_append] at hs
          obtain rfl : x = a := (List.cons.inj hs).1
          exact hcross x hxw [] b P' (by simpa using hs) x rfl
        | cons p P =>
          obtain rfl : x = p := (List.cons.inj hs).1
          exact hcross x hxw (P ++ [a]) b P' (by rw [hs]; simp) a
            (by rw [← List.cons_append, List.getLast?_concat])
      · rw [Recut.segment_of_notMem hv hk hf hxw]
        refine ⟨List.IsChain.singleton x, fun a ha => ?_⟩
        obtain rfl : x = a := by simpa using ha
        refine h.right.boundaryStep_glued_off he h.right_off hP ?_
          (h.left.corners_disjoint h.right h.ne_closed hx) (hword ▸ hxw)
        by_contra hn
        exact hn ((hC.sameCycle hx).eq_of_right
          (h.left.wellFormed.boundaryStep_of_notMem hn) ▸ h.left.slot_mem)
    · rw [hRC]
      refine isChain_of_forall_split fun P a b P' hs => ?_
      rcases List.eq_nil_or_concat P' with rfl | ⟨P'', z, rfl⟩
      · have e1 : cornersOf G (slotAt G c.2) ++ [slotAt G c.2] = (P ++ [a]) ++ [b] := by
          rw [hs]; simp
        obtain ⟨e1, e2⟩ := List.append_inj' e1 rfl
        rw [hC.apply_last e1]
        exact List.singleton_inj.1 e2
      · have e1 : cornersOf G (slotAt G c.2) ++ [slotAt G c.2] = (P ++ a :: b :: P'') ++ [z] := by
          rw [hs]; simp
        exact hC.apply_next (List.append_inj' e1 rfl).1
  have h1 := hc'.circle
  rw [hs'] at h1
  refine h1.eq ?_
  rw [hcyc] at hchain ⊢
  exact isCircleList_of_isChain (hcyc ▸ Recut.nodup_recutCorners hv hk hf) hchain

end CirclePair

end ChainFactorization
