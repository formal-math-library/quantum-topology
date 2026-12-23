import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Doubled
import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlocksRow
import Canon.Bridge.Proofs.ShadowStateSum.Traced.LabelsFromTop
import Canon.Bridge.Proofs.ShadowStateSum.Traced.RowCaps
import Canon.Bridge.Proofs.ShadowStateSum.Traced.StapleSlices

/-!
# The blocks of the used word traced on the full row

On the full row the used strands are those of the kept arcs of the first copy of the blocks, so a
link of the used pieces traces the blocks of the used word side by side, coloured by any
components that carry the strands of the labels.

## Main results

* `Canon.ShadowRow.RowData.subRow_usedStrands_fullBlocks`: the used strands of the full row;
* `Canon.ShadowRow.RowData.exists_traced_fullBlocks`: the blocks traced, with their labels.
-/

open Set

noncomputable section

namespace Canon.ShadowRow.RowData

open SlicedTangle CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern IsEndBetween)

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ)

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
/-- The used strands at a finger: those of the data in the first copy, none in the second. -/
theorem usedStrands_keptSlots_fullSide (ξ : ν × Bool) (k : Fin 5) :
    usedStrands R.keptSlots (R.fullSide ξ k) =
      if k ∈ R.fingers ξ.1 ∧ ξ.2 = false then R.sideSlots (R.side ξ.1 k) else [] := by
  obtain ⟨ξ, b⟩ := ξ
  by_cases h : k ∈ R.fingers ξ
  · simp only [usedStrands, sideSlots, R.fullSide_of_mem b h]
    cases b
    · simp [h, keptSlots, sideUsed, pairSlot]
      rfl
    · simp [h, keptSlots, sideUsed]
  · simp [usedStrands, fullSide, h, keptSlots, sideUsed]

omit [DecidableEq ν] [DecidableEq σ] in
/-- An arc of the full row is used exactly if it is kept. -/
theorem isUsedArc_full_iff (ξ : ν × Bool) (j : Fin 10) :
    IsUsedArc R.fullPattern R.fullSide R.keptSlots (ξ, j) ↔ R.IsKeptArc ξ j := by
  rw [IsUsedArc, mem_sideUsed]
  exact R.mem_keptSlots_iff ξ j _

omit [DecidableEq ν] [DecidableEq σ] in
/-- The kept arcs meet as those of the data do. -/
theorem hasOneMovingEnd_fullPattern {ξ : ν}
    (h : HasOneMovingEnd (R.pattern ξ) ↑(R.usedArcs ξ)) :
    HasOneMovingEnd (R.fullPattern (ξ, false))
      {j | IsUsedArc R.fullPattern R.fullSide R.keptSlots ((ξ, false), j)} := by
  have mem : ∀ j, IsUsedArc R.fullPattern R.fullSide R.keptSlots ((ξ, false), j) →
      j ∈ R.usedArcs ξ := fun j hj => ((R.isUsedArc_full_iff _ j).1 hj).2
  have conv : ∀ i j e, EndMeet (R.fullPattern (ξ, false))
      {j | IsUsedArc R.fullPattern R.fullSide R.keptSlots ((ξ, false), j)} i j e →
      EndMeet (R.pattern ξ) ↑(R.usedArcs ξ) i j e := fun i j e hm =>
    ⟨mem i hm.over_mem, mem j hm.under_mem, hm.ne, hm.rank_le, by
      simpa only [IsEndBetween, R.endAt_fullPattern_of_kept (mem i hm.over_mem),
        R.endAt_fullPattern_of_kept (mem j hm.under_mem)] using hm.between⟩
  exact fun i j e i' j' e' hm hm' => h i j e i' j' e' (conv i j e hm) (conv i' j' e' hm')

omit [DecidableEq ν] [DecidableEq σ] in
/-- The ends of a block as those of the data. -/
theorem stapleEnds_fullPattern (ξ : ν) :
    stapleEnds (R.fullPattern (ξ, false)) (R.arcOrder ξ) =
      stapleEnds (R.pattern ξ) (R.arcOrder ξ) :=
  stapleEnds_congr (js := R.arcOrder ξ)
    (fun _ hj => R.endAt_fullPattern_of_kept ((R.mem_arcOrder ξ).1 hj)) fun _ h => h

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
/-- The arcs of a block are sorted by their depths. -/
theorem pairwise_arcOrder (ξ : ν) :
    (R.arcOrder ξ).Pairwise fun i j => (R.pattern ξ).rank i ≤ (R.pattern ξ).rank j :=
  (List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp
      fun h => of_decide_eq_true h

omit [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
/-- **The used strands of the full row** are those at the ends of the blocks of the data. -/
theorem subRow_usedStrands_fullBlocks :
    subRow (usedStrands R.keptSlots) R.fullBlocks =
      Finset.univ.toList.flatMap fun ξ => (stapleEnds (R.pattern ξ) (R.arcOrder ξ)).map fun q =>
        (R.fullSide (ξ, false) ((R.pattern ξ).endAt q.1 q.2).1,
          ((R.pattern ξ).endAt q.1 q.2).2) := by
  have hblock : ∀ ξ : ν × Bool, subRow (usedStrands R.keptSlots)
      ((List.finRange 5).map (R.fullSide ξ)) = if ξ.2 = false then (R.usedSlots ξ.1).map fun p =>
        (R.fullSide ξ p.1, p.2) else [] := by
    rintro ⟨ξ, b⟩
    cases b
    · simp only [subRow, usedSlots, List.flatMap_map, List.map_flatMap, List.map_map, if_true,
        R.usedStrands_keptSlots_fullSide]
      induction List.finRange 5 with
      | nil => rfl
      | cons k l ih =>
        rw [List.filter_cons, List.flatMap_cons, ih]
        by_cases h : k ∈ R.fingers ξ <;> simp [h, Function.comp_def]
    · simp only [subRow, Bool.true_eq_false, if_false, List.flatMap_eq_nil_iff, List.mem_map]
      rintro _ ⟨k, -, rfl⟩
      simp [R.usedStrands_keptSlots_fullSide]
  have hsplit : ∀ l : List (ν × Bool), subRow (usedStrands R.keptSlots)
      (l.flatMap fun ξ => (List.finRange 5).map (R.fullSide ξ)) =
      l.flatMap fun ξ => subRow (usedStrands R.keptSlots)
        ((List.finRange 5).map (R.fullSide ξ)) := fun l => by
    simp [subRow, List.flatMap_assoc]
  rw [fullBlocks, hsplit]
  simp only [hblock, fullPlaces, List.flatMap_append, List.flatMap_map, if_true,
    Bool.true_eq_false, if_false, ← R.map_stapleEnds, List.map_map]
  simp [Function.comp_def]

variable {K : Link} (hK : R.isBlockRow_full.rowArcs.IsUsedLink R.keptSlots K)
  (ec : τ → Fin K.numComponents)

omit [DecidableEq ν] [DecidableEq σ] in
/-- The word of a block with components for colours. -/
theorem slices_newBlock (ξ : ν) :
    (newBlock (Coupon' := NoCoupon (Fin K.numComponents)) R.ends R.blockSides ec R.block ξ).slices =
      (stapleWord (Coupon := NoCoupon (Fin K.numComponents)) (R.fullPattern (ξ, false))
        (ec ∘ R.arcLabel ξ) (R.arcOrder ξ)).slices := by
  rw [slices_stapleWord_congr (P := R.pattern ξ) (js := R.arcOrder ξ)
    (fun _ hj => R.endAt_fullPattern_of_kept ((R.mem_arcOrder ξ).1 hj)) (fun _ _ => rfl) _
    fun _ h => h]
  exact colourStrands_stapleWord (R.pattern ξ) (R.arcLabel ξ) ec (R.arcOrder ξ)

include hK

/-- **The blocks of the used word are traced on the full row**, with crossings in different
places that are all the double points below the height `25`, labelled by their components. -/
theorem exists_traced_fullBlocks (hP : ∀ ξ, HasOneMovingEnd (R.pattern ξ) ↑(R.usedArcs ξ))
    (hlab : ∀ (x : σ × Bool) (m : Fin 4), (pairSlot x m).2 ∈ R.slots x.1 →
      rowStrand R.fullBlocks R.fullCaps (.inl (x.1, false), x.2) m 25 ∈
        range (K.curve (ec (R.label (pairSlot x m))))) :
    ∃ Xb, Traced K (blocks (Coupon := NoCoupon (Fin K.numComponents)) (newEnds R.ends ec)
          R.blockSides (newBlock R.ends R.blockSides ec R.block) Finset.univ.toList).slices []
        ((subRow (usedStrands R.keptSlots) R.fullBlocks).map fun a =>
          rowStrand R.fullBlocks R.fullCaps a.1 a.2 25) Xb ∧
      (∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
        ∃ z ∈ Xb, q = z.1 ∨ q = z.2) ∧
      (Xb.map fun z => groundPoint z.1).Nodup ∧ (∀ z ∈ Xb, (groundPoint z.1).2 < 25) ∧
      List.Forall₂ (LabelsCrossing K)
        (blocks (Coupon := NoCoupon (Fin K.numComponents)) (newEnds R.ends ec) R.blockSides
          (newBlock R.ends R.blockSides ec R.block) Finset.univ.toList).crossingLabels Xb := by
  have hends : ∀ ξ, (stapleEnds (R.fullPattern (ξ, false)) (R.arcOrder ξ)).map
      (arcEndOf (ec ∘ R.arcLabel ξ)) =
        (R.blockSides ξ).flatMap (sideEnds (newEnds R.ends ec)) := fun ξ => by
    rw [← map_flatMap_sideEnds R.ends ec, ← R.map_arcEndOf_stapleEnds, R.stapleEnds_fullPattern,
      List.map_map]
    rfl
  obtain ⟨X, hX, cover, nd, low⟩ := R.isBlockRow_full.exists_traced_blocks (newEnds R.ends ec)
    R.blockSides (newBlock R.ends R.blockSides ec R.block) (fun ξ => (ξ, false))
    (fun ξ => ec ∘ R.arcLabel ξ) R.arcOrder hK (ws := Finset.univ.toList)
    ((Finset.nodup_toList _).map fun a b h => (Prod.mk.inj h).1)
    (fun ξ _ => ⟨R.nodup_arcOrder ξ, fun j => by
      rw [R.mem_arcOrder, R.isUsedArc_full_iff]
      exact (and_iff_right rfl).symm, R.pairwise_arcOrder ξ⟩)
    (fun ξ _ => R.hasOneMovingEnd_fullPattern (hP ξ)) (fun ξ _ => R.slices_newBlock ec ξ)
    (fun ξ _ => hends ξ) fun ξ j hj => by
      obtain ⟨hb, -⟩ := (R.isUsedArc_full_iff ξ j).1 hj
      exact List.mem_map.2 ⟨ξ.1, by simp, Prod.ext rfl hb.symm⟩
  have htop : (Finset.univ.toList.flatMap fun ξ =>
      (stapleEnds (R.fullPattern (ξ, false)) (R.arcOrder ξ)).map fun q =>
        rowStrand R.fullBlocks R.fullCaps
          (R.fullSide (ξ, false) ((R.fullPattern (ξ, false)).endAt q.1 q.2).1)
          ((R.fullPattern (ξ, false)).endAt q.1 q.2).2 25) =
      (subRow (usedStrands R.keptSlots) R.fullBlocks).map fun a =>
        rowStrand R.fullBlocks R.fullCaps a.1 a.2 25 := by
    rw [R.subRow_usedStrands_fullBlocks, List.map_flatMap]
    refine List.flatMap_congr fun ξ _ => ?_
    rw [R.stapleEnds_fullPattern, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    simp [R.endAt_fullPattern_of_kept ((R.mem_arcOrder ξ).1 ((mem_stapleEnds _).1 hq))]
  rw [htop] at hX
  refine ⟨X, hX, cover, nd, low, ?_⟩
  refine (labelsCrossing_of_traced_top hX (SlicedTangle.isPath _) ?_ ?_).1
  · refine gen_ne_cap_of_mem_blocks _ fun ξ _ => ?_
    rw [R.slices_newBlock ec ξ]
    exact gen_ne_cap_of_mem_stapleWord _ _ _
  · have ht : (Finset.univ.toList.flatMap R.blockSides).flatMap (sideEnds (newEnds R.ends ec)) =
        Finset.univ.toList.flatMap fun ξ => (stapleEnds (R.pattern ξ) (R.arcOrder ξ)).map
          (arcEndOf (ec ∘ R.arcLabel ξ)) := by
      rw [List.flatMap_assoc]
      exact List.flatMap_congr fun ξ _ => by rw [← hends, R.stapleEnds_fullPattern]
    rw [ht, R.subRow_usedStrands_fullBlocks, List.map_flatMap]
    refine List.rel_flatMap (List.forall₂_same.2 fun _ _ => rfl) ?_
    rintro ξ _ rfl
    simp only
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro q hq
    have hj : q.1 ∈ R.usedArcs ξ := (R.mem_arcOrder ξ).1 ((mem_stapleEnds _).1 hq)
    obtain ⟨hf, hm⟩ := (R.mem_usedArcs_iff ξ q.1 q.2).1 hj
    have := hlab _ _ hm
    rw [R.label_endAt hj q.2] at this
    simpa [R.fullSide_of_mem false hf, arcEndOf] using this

end Canon.ShadowRow.RowData

end
