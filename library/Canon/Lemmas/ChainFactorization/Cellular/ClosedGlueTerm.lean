/-
The terms of gluing one closed boundary, word by word.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleInsertion
import Canon.Lemmas.ChainFactorization.Cellular.GlueSplit

/-!
# The terms of gluing a closed boundary

Inserting blocks after distinct slots replaces each slot by itself and its block, so the list of
items of every term of a closed gluing is an `insertCircle` of the items other than the annulus
and the closed boundary.

* `ChainFactorization.foldr_insertAfter_snd`: a family of insertions, word by word.
* `ChainFactorization.CellList.map_snd_glueClosed`: the lists of the terms of a closed gluing.
-/

universe u

namespace ChainFactorization

open List CellItem

variable {L : Type u} {W CI OI OO : Type}

namespace CellItem

theorem modifyWord_eq_self {F : List (ℕ × Option L) → List (ℕ × Option L)}
    (x : CellItem L W CI OI OO) (h : F x.word = x.word) : x.modifyWord F = x := by
  cases x <;> simp_all [word, modifyWord]

theorem closedInIndex_modifyWord (F : List (ℕ × Option L) → List (ℕ × Option L))
    (x : CellItem L W CI OI OO) : (x.modifyWord F).closedInIndex = x.closedInIndex := by
  cases x <;> rfl

end CellItem

theorem itemSlots_cons (y : CellItem L W CI OI OO) (g : List (CellItem L W CI OI OO)) :
    itemSlots (y :: g) = y.word.map Prod.fst ++ itemSlots g := by
  simp [itemSlots]

/-- Inserting after a slot that occurs at most once, word by word. -/
theorem insertAfter_snd (d : ℤ) {x : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (h : (itemSlots g).count x ≤ 1) :
    (insertAfter d x B g).2 = g.map (CellItem.modifyWord fun w =>
      w.flatMap fun z => if z.1 = x then z :: B else [z]) := by
  have fix' : ∀ w : List (ℕ × Option L), x ∉ w.map Prod.fst →
      (w.flatMap fun z => if z.1 = x then z :: B else [z]) = w := fun w hw => by
    have : w.flatMap (fun z => if z.1 = x then z :: B else [z]) = w.flatMap fun z => [z] := by
      rw [List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten
        (List.map_congr_left fun z hz => if_neg fun he : z.1 = x =>
          hw (he ▸ List.mem_map_of_mem hz))
    rw [this, List.flatMap_singleton']
  induction g with
  | nil => rfl
  | cons y g ih =>
    rw [itemSlots_cons, List.count_append] at h
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      rw [hw, List.map_append, List.map_cons, List.count_append, List.count_cons_self] at h
      have hc : x ∉ c.map Prod.fst := List.count_eq_zero.1 (by omega)
      have hg : x ∉ itemSlots g := List.count_eq_zero.1 (by omega)
      rw [insertAfter_cons_split d B g hw ha, List.map_cons]
      refine congrArg₂ List.cons ?_ ?_
      · rw [CellItem.modifyWord_eq_const y fun w =>
          w.flatMap fun z => if z.1 = x then z :: B else [z]]
        congr 1
        funext _
        rw [hw, List.flatMap_append, List.flatMap_cons, fix' a ha, fix' c hc, if_pos rfl]
        simp
      · refine ((List.map_congr_left fun z hz => ?_).trans (List.map_id g)).symm
        exact z.modifyWord_eq_self (fix' _ fun hx => hg (mem_itemSlots.2 ⟨z, hz, hx⟩))
    · rw [insertAfter_cons_of_notMem d B g hy, List.map_cons, ih (by omega),
        y.modifyWord_eq_self (fix' _ hy)]

/-- The slots of a block are among those of all blocks. -/
theorem mem_flatMap_of_mem_blockAt {blocks : List (ℕ × List (ℕ × Option L))} {x : ℕ}
    {z : ℕ × Option L} (h : z ∈ blockAt blocks x) : z ∈ blocks.flatMap Prod.snd := by
  unfold blockAt at h
  cases hl : blocks.lookup x with
  | none => simp [hl] at h
  | some B =>
    rw [hl] at h
    obtain ⟨l₁, l₂, hb, -⟩ := List.lookup_eq_some_iff.1 hl
    simp only [hb, List.flatMap_append, List.flatMap_cons, List.mem_append]
    exact Or.inr (Or.inl h)

/-- **A family of insertions after distinct slots**, word by word. -/
theorem foldr_insertAfter_snd (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)} (hk : (blocks.map Prod.fst).Nodup)
    (hB : ∀ x ∈ blocks.map Prod.fst, x ∉ (blocks.flatMap Prod.snd).map Prod.fst)
    (hg : (itemSlots g).Nodup) :
    (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (e, g)).2 =
      g.map (CellItem.modifyWord fun w => w.flatMap fun z => z :: blockAt blocks z.1) := by
  induction blocks with
  | nil =>
    refine ((List.map_congr_left fun y _ => ?_).trans (List.map_id g)).symm
    exact y.modifyWord_eq_self (by simp [blockAt])
  | cons b blocks ih =>
    obtain ⟨x, B⟩ := b
    simp only [List.map_cons, List.nodup_cons] at hk
    have hx : x ∉ (blocks.flatMap Prod.snd).map Prod.fst := fun hm =>
      hB x (by simp) (by rw [List.flatMap_cons, List.map_append]; exact List.mem_append_right _ hm)
    have ih' := ih hk.2 fun y hy hm => hB y (by simp [hy])
      (by rw [List.flatMap_cons, List.map_append]; exact List.mem_append_right _ hm)
    simp only [List.foldr_cons]
    rw [ih', insertAfter_snd, List.map_map]
    · refine List.map_congr_left fun y _ => ?_
      rw [Function.comp_apply, CellItem.modifyWord_modifyWord]
      congr 1
      funext w
      rw [Function.comp_apply, List.flatMap_assoc]
      refine congrArg (fun F => w.flatMap F) (funext fun z => ?_)
      have hblk : (blockAt blocks z.1).flatMap (fun z => if z.1 = x then z :: B else [z]) =
          blockAt blocks z.1 := by
        have : (blockAt blocks z.1).flatMap (fun z => if z.1 = x then z :: B else [z]) =
            (blockAt blocks z.1).flatMap fun z => [z] := by
          rw [List.flatMap_def, List.flatMap_def]
          exact congrArg List.flatten (List.map_congr_left fun a ha =>
            if_neg fun he : a.1 = x =>
              hx (he ▸ List.mem_map_of_mem (mem_flatMap_of_mem_blockAt ha)))
        rw [this, List.flatMap_singleton']
      rw [List.flatMap_cons, hblk]
      by_cases hz : z.1 = x
      · have h0 : blockAt blocks x = [] := IsCircleInsertion.blockAt_of_notMem hk.1
        rw [if_pos hz, hz, h0]
        simp [blockAt]
      · simp [blockAt, List.lookup_cons, hz, beq_eq_false_iff_ne.2 hz]
    · have hw : (g.map (CellItem.modifyWord fun w =>
          w.flatMap fun z => z :: blockAt blocks z.1)).flatMap CellItem.word =
          (g.flatMap CellItem.word).flatMap fun z => z :: blockAt blocks z.1 := by
        simp [List.flatMap_map, List.flatMap_assoc, word_modifyWord_flatMap]
      have hp : ((g.flatMap CellItem.word).flatMap fun z => z :: blockAt blocks z.1).Perm
          ((g.flatMap CellItem.word).map id ++
            (g.flatMap CellItem.word).flatMap fun z => blockAt blocks z.1) :=
        flatMap_cons_perm id (fun z => blockAt blocks z.1) _
      rw [itemSlots, hw, (hp.map Prod.fst).count_eq, List.map_append, List.map_id,
        List.count_append]
      have h0 : (((g.flatMap CellItem.word).flatMap fun z => blockAt blocks z.1).map
          Prod.fst).count x = 0 := List.count_eq_zero.2 fun hm => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
        obtain ⟨z, -, ha⟩ := List.mem_flatMap.1 ha
        exact hx (List.mem_map_of_mem (mem_flatMap_of_mem_blockAt ha))
      rw [h0, Nat.add_zero]
      exact List.nodup_iff_count_le_one.1 hg x

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- **The lists of the terms of gluing a closed boundary**: the annulus inserted along its circle
in every way. -/
theorem map_snd_glueClosed (d : ℤ) {g₀ : List (PairItem α β γ)} {c : Fin β.numClosed} {e : ℤ}
    {pre post : List (PairItem α β γ)} {first : ℕ × Option L} {rest : List (ℕ × Option L)} {s : ℕ}
    (hs : (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s)
    (hpre : ∀ y ∈ pre, y.annulusIndex ≠ some (.inr c)) (hC : (circleCorners g₀ s).Nodup)
    (hdis : ∀ x ∈ circleCorners g₀ s, x ∉ rest.map Prod.fst)
    (hn : (itemSlots (pre ++ post)).Nodup) :
    (glueClosed d g₀ c (e, pre ++ .annulus (.inr c) (first :: rest) :: post)).map Prod.snd =
      (distributions ((circleCorners g₀ s).map fun x =>
          g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) rest).map fun pieces =>
        insertCircle s first ((circleCorners g₀ s).zip pieces)
          ((pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)) := by
  have hpre' : ∀ y ∈ pre, (y.annulusIndex != some (.inr c)) = true := fun y hy => by
    rw [bne_some_inr]
    exact hpre y hy
  have htake : (pre ++ CellItem.annulus (.inr c) (first :: rest) :: post).takeWhile
      (fun x => x.annulusIndex != some (.inr c)) = pre := by
    rw [List.takeWhile_append_of_pos hpre', List.takeWhile_cons_of_neg, List.append_nil]
    simp [(bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) (first :: rest) :
      PairItem α β γ).annulusIndex = some (.inr c))]
  unfold glueClosed
  simp only [htake, List.drop_left, hs, List.map_map]
  refine List.map_congr_left fun pieces hp => ?_
  obtain ⟨-, hflat⟩ := mem_distributions.1 hp
  have hlen : pieces.length = (circleCorners g₀ s).length := by
    rw [length_of_mem_distributions hp, List.length_map]
  have hkeys : ((circleCorners g₀ s).zip pieces).map Prod.fst = circleCorners g₀ s :=
    List.map_fst_zip hlen.ge
  have hflat' : ((circleCorners g₀ s).zip pieces).flatMap Prod.snd = rest := by
    rw [List.flatMap, List.map_snd_zip hlen.le, hflat]
  simp only [Function.comp_apply]
  rw [foldr_insertAfter_snd d _ _ (by rwa [hkeys]) (by rwa [hkeys, hflat']) hn, List.filter_map,
    List.map_map, insertCircle]
  simp only [Function.comp_def, CellItem.closedInIndex_modifyWord]
  refine List.map_congr_left fun y _ => ?_
  rw [CellItem.modifyWord_modifyWord]
  congr 1
  funext w
  rw [Function.comp_apply, List.map_flatMap]
  refine congrArg (fun F => w.flatMap F) (funext fun z => ?_)
  rw [List.map_cons, expandSlot]
  refine congrArg₂ List.cons rfl ((List.map_congr_left fun a ha => ?_).trans (List.map_id _))
  have hk : a.1 ∉ ((circleCorners g₀ s).zip pieces).map Prod.fst := fun hm => by
    rw [hkeys] at hm
    exact hdis _ hm (List.mem_map_of_mem (hflat' ▸ mem_flatMap_of_mem_blockAt ha))
  simp [cornerLabels_lookup_eq_none hk]

end CellList

end ChainFactorization
