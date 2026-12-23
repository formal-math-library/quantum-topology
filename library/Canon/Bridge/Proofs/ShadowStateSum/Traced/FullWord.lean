import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Doubled
import Canon.Bridge.Proofs.ShadowStateSum.RowBlocks
import Canon.Bridge.Proofs.ShadowStateSum.Traced.UsedRow

/-!
# The used word on the full row

In the full row of the data of a shadow only the first copy keeps strands. So the word that sorts
and closes the bundles of its kept strands is that of the used word.

## Main definitions

* `Canon.ShadowRow.RowData.fullLabel`, `Canon.ShadowRow.RowData.fullMeridian`: the labels of the
  strands and meridians of the full row.

## Main results

* `Canon.ShadowRow.RowData.slices_usedWord`: the used word in the orders of the full row.
-/

noncomputable section

namespace Canon.ShadowRow

open Function SlicedTangle
open ChainMail (sortBundles)

attribute [local instance high] instBEqOfDecidableEq

universe u

variable {κ : Type u}

/-- Closing does not see the names of the joints. -/
theorem slices_caps_map {σ σ' : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (f : σ → σ') (ends : σ' → List (TangleEnd κ)) (dc : σ' → κ) :
    ∀ cs : List σ, (caps (Coupon := Coupon) ends dc (cs.map f)).slices =
      (caps (Coupon := Coupon) (fun c => ends (f c)) (fun c => dc (f c)) cs).slices
  | [] => rfl
  | c :: cs => by
    have h : ((cs.map f).flatMap jointSides).flatMap (sideEnds ends) =
        (cs.flatMap jointSides).flatMap (sideEnds fun c => ends (f c)) := by
      simp [List.flatMap_map, jointSides, sideEnds, List.flatMap_assoc]
    show (caps (Coupon := Coupon) ends dc (f c :: cs.map f)).slices = _
    simp only [caps, jointCaps, nestedCaps, SlicedTangle.tensor, slices_comp,
      slices_copy, slices_whiskerLeft, slices_whiskerRight, slices_caps_map f ends dc cs, h]

namespace RowData

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ) (ec : τ → κ) (dc : σ → κ)

/-- The label of a strand of a pair of the full row. The strands of the unused fingers have one
of their block. -/
def fullLabel (a : R.FullPair × Fin 4) : κ :=
  match a.1 with
  | .inl (c, _) => ec (R.label (c, a.2))
  | .inr p => ec (R.arcLabel p.1.1 0)

/-- The label of the meridian of a pair of the full row. -/
def fullMeridian : R.FullPair → κ
  | .inl (c, _) => dc c
  | .inr p => ec (R.arcLabel p.1.1 0)

/-- A side in the first copy. -/
def keptSide (x : σ × Bool) : R.FullPair × Bool := (.inl (x.1, false), x.2)

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem keptSide_injective : Injective R.keptSide := fun x y e => by
  simpa [keptSide, Prod.ext_iff] using e

omit [DecidableEq ν] [DecidableEq σ] in
theorem usedEnds_keptSlots (c : σ) :
    usedEnds R.keptSlots R.fullDir (R.fullLabel ec) (.inl (c, false)) = newEnds R.ends ec c := by
  have h : usedStrands R.keptSlots ((.inl (c, false) : R.FullPair), true) =
      (List.finRange 4).filter (· ∈ R.slots c) :=
    List.filter_congr fun m _ => by simp [keptSlots]
  simp only [usedEnds, newEnds, ends, h, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm' : m ∈ R.slots c := by simpa using (List.mem_filter.1 hm).2
  simp [fullLabel, fullDir, hm']

omit [DecidableEq ν] [DecidableEq σ] in
theorem sideEnds_keptSide (x : σ × Bool) :
    sideEnds (usedEnds R.keptSlots R.fullDir (R.fullLabel ec)) (R.keptSide x) =
      sideEnds (newEnds R.ends ec) x := by
  obtain ⟨c, _ | _⟩ := x <;> simp [keptSide, sideEnds, R.usedEnds_keptSlots ec c]

variable (hslots : ∀ c, (R.slots c).Nonempty)
include hslots

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
/-- The kept sides are those of the first copy. -/
theorem usedStrands_keptSlots_eq_nil_iff (x : R.FullPair × Bool) :
    usedStrands R.keptSlots x = [] ↔ ∀ c b, x ≠ R.keptSide (c, b) := by
  have hsub : ∀ y : R.FullPair × Bool,
      usedStrands R.keptSlots y = [] ↔ R.keptSlots y.1 = ∅ := fun y => by
    rw [List.eq_nil_iff_forall_not_mem, Finset.eq_empty_iff_forall_notMem]
    obtain ⟨p, _ | _⟩ := y
    · simp only [mem_usedStrands, mem_sideUsed_false]
      exact ⟨fun h m hm => h m.rev (by rwa [Fin.rev_rev]), fun h m => h _⟩
    · simp [mem_usedStrands]
  rw [hsub]
  obtain ⟨⟨c, _ | _⟩ | p, b⟩ := x <;>
    simp [keptSlots, keptSide, Finset.nonempty_iff_ne_empty.1, hslots]

omit [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem filter_fullBlocks :
    R.fullBlocks.filter (fun x => !(usedStrands R.keptSlots x).isEmpty) =
      (blockRow R.blockSides).map R.keptSide := by
  have hhead : ∀ ξ, ((List.finRange 5).map (R.fullSide (ξ, false))).filter
      (fun x => !(usedStrands R.keptSlots x).isEmpty) = (R.blockSides ξ).map R.keptSide := fun ξ => by
    simp only [List.filter_map, blockSides, List.map_map]
    have hf : (List.finRange 5).filter ((fun x => !(usedStrands R.keptSlots x).isEmpty) ∘
        R.fullSide (ξ, false)) = (List.finRange 5).filter (· ∈ R.fingers ξ) :=
      List.filter_congr fun k _ => by
        by_cases hk : k ∈ R.fingers ξ
        · simp [hk, R.usedStrands_keptSlots_eq_nil_iff hslots, R.fullSide_of_mem false hk, keptSide]
        · simp [hk, R.usedStrands_keptSlots_eq_nil_iff hslots, fullSide, keptSide]
    rw [hf]
    exact List.map_congr_left fun k hk => by
      simp [R.fullSide_of_mem false (by simpa using (List.mem_filter.1 hk).2), keptSide]
  have htail : ∀ ξ, ((List.finRange 5).map (R.fullSide (ξ, true))).filter
      (fun x => !(usedStrands R.keptSlots x).isEmpty) = [] := fun ξ => by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    by_cases hk : k ∈ R.fingers ξ <;>
      simp [R.usedStrands_keptSlots_eq_nil_iff hslots, fullSide, hk, keptSide]
  simp only [fullBlocks, fullPlaces, blockRow, List.flatMap_append, List.filter_append,
    List.flatMap_map, List.filter_flatMap, hhead, htail, List.map_flatMap]
  simp

omit [DecidableEq ν] [DecidableEq σ] in
theorem filter_fullCaps :
    R.fullCaps.filter (fun x => !(usedStrands R.keptSlots x).isEmpty) =
      (Finset.univ.toList.map fun c : σ => (Sum.inl (c, false) : R.FullPair)).flatMap jointSides := by
  simp only [fullCaps, fullPairs, List.flatMap_append, List.filter_append, List.flatMap_map,
    List.filter_flatMap]
  simp [R.usedStrands_keptSlots_eq_nil_iff hslots, keptSide, jointSides]

omit [Fintype ν] [DecidableEq ν] [DecidableEq σ] in
/-- The kept pairs are those of the first copy. -/
theorem mem_keptPairs_iff (p : R.FullPair) :
    p ∈ (Finset.univ.toList.map fun c : σ => (Sum.inl (c, false) : R.FullPair)) ↔
      (R.keptSlots p).Nonempty := by
  obtain ⟨c, _ | _⟩ | p := p <;> simp [keptSlots, hslots]

/-- **The used word in the orders of the full row**: the blocks, the sorting of the kept strands
and their closing round meridians. -/
theorem slices_usedWord {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} :
    (R.usedWord ec dc : SlicedTangle κ Coupon [] []).slices =
      (blocks (newEnds R.ends ec) R.blockSides (newBlock R.ends R.blockSides ec R.block)
          Finset.univ.toList : SlicedTangle κ Coupon _ _).slices ++
        ((sortBundles (sideEnds (usedEnds R.keptSlots R.fullDir (R.fullLabel ec))) R.fullBlocks
            R.fullCaps R.isPairedRow_full.perm : SlicedTangle κ Coupon _ _).slices ++
          (caps (usedEnds R.keptSlots R.fullDir (R.fullLabel ec)) (R.fullMeridian ec dc)
            (Finset.univ.toList.map fun c : σ => (Sum.inl (c, false) : R.FullPair)) :
              SlicedTangle κ Coupon _ _).slices) := by
  set U := usedEnds R.keptSlots R.fullDir (R.fullLabel ec)
  have hp : ∀ y, (!(usedStrands R.keptSlots y).isEmpty) = false → sideEnds U y = [] := fun y hy => by
    simp only [Bool.not_eq_false', List.isEmpty_iff] at hy
    have h := (R.usedStrands_keptSlots_eq_nil_iff hslots y).1 hy
    obtain ⟨p, b⟩ := y
    have : usedStrands R.keptSlots (p, true) = [] :=
      (R.usedStrands_keptSlots_eq_nil_iff hslots _).2 fun c b' e => h c b
        (Prod.ext ((congrArg (fun z : R.FullPair × Bool => z.1) e :) :) rfl)
    cases b <;> simp [U, sideEnds, usedEnds, dualEnds, this]
  have hperm : (blockRow R.blockSides).map R.keptSide |>.Perm ((capRow σ).map R.keptSide) :=
    R.blockRow_perm_capRow.map _
  have hcap : R.fullCaps.filter (fun x => !(usedStrands R.keptSlots x).isEmpty) =
      (capRow σ).map R.keptSide := by
    rw [R.filter_fullCaps hslots, capRow, List.map_flatMap, List.flatMap_map]
    rfl
  have hends : (fun x => sideEnds U (R.keptSide x)) = sideEnds (newEnds R.ends ec) :=
    funext (R.sideEnds_keptSide ec)
  rw [slices_sortBundles_filter (sideEnds U) _ hp R.fullBlocks R.fullCaps R.isPairedRow_full.perm
      (R.isPairedRow_full.perm.filter _),
    slices_sortBundles_congr (sideEnds U) (R.filter_fullBlocks hslots) hcap _ hperm,
    slices_sortBundles_map (sideEnds U) R.keptSide R.keptSide_injective _ _ R.blockRow_perm_capRow,
    slices_caps_map]
  rw [show (fun c => U (.inl (c, false))) = newEnds R.ends ec from
    funext (R.usedEnds_keptSlots ec)]
  rw [hends]
  rfl

end RowData

end Canon.ShadowRow

end
