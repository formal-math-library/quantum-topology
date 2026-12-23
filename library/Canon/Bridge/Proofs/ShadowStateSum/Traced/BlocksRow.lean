import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlockWord

/-!
# The row of used blocks traced

The blocks of a row stand at different places, so below the height `25` a link of its used pieces
traces them side by side, and its double points there are their crossings.

## Main results

* `Canon.ShadowRow.IsBlockRow.exists_traced_blocks`: the row of blocks, its crossings exact.
-/

open Set

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {ν : Type*} {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool}
  {place : ν → ℕ} {P : ν → BlockPattern} {side : ν → Fin 5 → σ × Bool}
  {used : σ → Finset (Fin 4)}
  {κ : Type v} {σ' : Type*} (ends : σ' → List (TangleEnd κ)) {ι : Type*}
  (blockSides : ι → List (σ' × Bool))
  (block : ∀ w, SlicedTangle κ (NoCoupon κ) [] ((blockSides w).flatMap (sideEnds ends)))
  (g : ι → ν) (colour : ι → Fin 10 → κ) (js : ι → List (Fin 10))

namespace IsBlockRow

variable (R : IsBlockRow L L' dir place (fun ξ => (P ξ).arcs) side) {K : Link}
  (hK : R.rowArcs.IsUsedLink used K)
include R hK

/-- A list of blocks is traced, with the crossings on their arcs. -/
private theorem traced_blocks_of : ∀ ws : List ι, (ws.map g).Nodup →
    (∀ w ∈ ws, (js w).Nodup ∧ (∀ j, j ∈ js w ↔ IsUsedArc P side used (g w, j)) ∧
      (js w).Pairwise fun i j => (P (g w)).rank i ≤ (P (g w)).rank j) →
    (∀ w ∈ ws, HasOneMovingEnd (P (g w)) {j | IsUsedArc P side used (g w, j)}) →
    (∀ w ∈ ws, (block w).slices =
      (stapleWord (Coupon := NoCoupon κ) (P (g w)) (colour w) (js w)).slices) →
    (∀ w ∈ ws, (stapleEnds (P (g w)) (js w)).map (arcEndOf (colour w)) =
      (blockSides w).flatMap (sideEnds ends)) →
    ∃ X, Traced K (blocks ends blockSides block ws).slices []
        (ws.flatMap fun w => (stapleEnds (P (g w)) (js w)).map fun q =>
          rowStrand L L' (side (g w) ((P (g w)).endAt q.1 q.2).1)
            ((P (g w)).endAt q.1 q.2).2 25) X ∧
      (∀ w ∈ ws, ∀ i, IsUsedArc P side used (g w, i) → ∀ t ∈ Icc (-5 / 2 : ℝ) (7 / 2),
        ¬K.IsSimplePoint (blockArc place P (g w, i) t) →
          ∃ z ∈ X, blockArc place P (g w, i) t = z.1 ∨ blockArc place P (g w, i) t = z.2) ∧
      (∀ z ∈ X, ∃ w ∈ ws, ∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, z.1 = blockArc place P (g w, i) t) ∧
      (X.map fun z => groundPoint z.1).Nodup
  | [], _, _, _, _, _ => ⟨[], Traced.nil [], by simp, by simp, by simp⟩
  | w :: ws, hnd, hjs, hP, hblock, hends => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨Y, hY, coverY, onY, ndY⟩ := traced_blocks_of ws hnd.2
      (fun w' h => hjs w' (List.mem_cons_of_mem _ h))
      (fun w' h => hP w' (List.mem_cons_of_mem _ h))
      (fun w' h => hblock w' (List.mem_cons_of_mem _ h))
      (fun w' h => hends w' (List.mem_cons_of_mem _ h))
    obtain ⟨hn, hm, hs⟩ := hjs w List.mem_cons_self
    obtain ⟨X, hX, coverX, onX, ndX⟩ :=
      R.exists_traced_stapleWord hK (colour w) hn hm hs (hP w List.mem_cons_self)
    refine ⟨X ++ Y, ?_, ?_, ?_, ?_⟩
    · rw [← hblock w List.mem_cons_self] at hX
      have h := hY.whisker (l := (blockSides w).flatMap (sideEnds ends)) (r := [])
        (Pl := (stapleEnds (P (g w)) (js w)).map fun q =>
          rowStrand L L' (side (g w) ((P (g w)).endAt q.1 q.2).1)
            ((P (g w)).endAt q.1 q.2).2 25)
        (Pr := []) (by rw [← hends w List.mem_cons_self, List.length_map, List.length_map]) rfl
        (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          rw [← R.topPoint_eq_rowStrand]
          exact R.isSimplePoint_topPoint hK (hP w List.mem_cons_self)
            ((hm _).1 ((mem_stapleEnds _).1 hq)))
        (by simp)
      simp only [List.append_nil] at h
      simpa [blocks, SlicedTangle.tensor, SlicedTangle.copy, SlicedTangle.comp,
        SlicedTangle.whiskerRight, SlicedTangle.whiskerLeft, Slice.whisker] using hX.append h
    · intro w' hw' i hi t ht hd
      rcases List.mem_cons.1 hw' with rfl | hw'
      · obtain ⟨z, hz, e⟩ := coverX i hi t ht hd
        exact ⟨z, List.mem_append_left _ hz, e⟩
      · obtain ⟨z, hz, e⟩ := coverY w' hw' i hi t ht hd
        exact ⟨z, List.mem_append_right _ hz, e⟩
    · intro z hz
      rcases List.mem_append.1 hz with h | h
      · exact ⟨w, List.mem_cons_self, onX z h⟩
      · obtain ⟨w', hw', h⟩ := onY z h
        exact ⟨w', List.mem_cons_of_mem _ hw', h⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨ndX, ndY, ?_⟩
      · intro p hp q hq e
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hq
        obtain ⟨i, t, ht, ez⟩ := onX z hz
        obtain ⟨w', hw', i', t', ht', ez'⟩ := onY z' hz'
        rw [ez, ez'] at e
        exact hnd.1 (List.mem_map.2 ⟨w', hw', (R.eq_of_groundPoint
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
          e).1.symm⟩)

/-- **The row of used blocks is traced with crossings in different places, and below the height
`25` every double point is one of them**, when the list has every block with a used arc and in
each the used arcs have one moving end. -/
theorem exists_traced_blocks {ws : List ι} (hnd : (ws.map g).Nodup)
    (hjs : ∀ w ∈ ws, (js w).Nodup ∧ (∀ j, j ∈ js w ↔ IsUsedArc P side used (g w, j)) ∧
      (js w).Pairwise fun i j => (P (g w)).rank i ≤ (P (g w)).rank j)
    (hP : ∀ w ∈ ws, HasOneMovingEnd (P (g w)) {j | IsUsedArc P side used (g w, j)})
    (hblock : ∀ w ∈ ws, (block w).slices =
      (stapleWord (Coupon := NoCoupon κ) (P (g w)) (colour w) (js w)).slices)
    (hends : ∀ w ∈ ws, (stapleEnds (P (g w)) (js w)).map (arcEndOf (colour w)) =
      (blockSides w).flatMap (sideEnds ends))
    (hall : ∀ ξ j, IsUsedArc P side used (ξ, j) → ξ ∈ ws.map g) :
    ∃ Xb, Traced K (blocks ends blockSides block ws).slices []
        (ws.flatMap fun w => (stapleEnds (P (g w)) (js w)).map fun q =>
          rowStrand L L' (side (g w) ((P (g w)).endAt q.1 q.2).1)
            ((P (g w)).endAt q.1 q.2).2 25) Xb ∧
      (∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
        ∃ z ∈ Xb, q = z.1 ∨ q = z.2) ∧
      (Xb.map fun z => groundPoint z.1).Nodup ∧ ∀ z ∈ Xb, (groundPoint z.1).2 < 25 := by
  obtain ⟨X, hX, cover, on, nd⟩ :=
    R.traced_blocks_of ends blockSides block g colour js hK ws hnd hjs hP hblock hends
  refine ⟨X, hX, fun q hq hlt hd => ?_, nd, fun z hz => ?_⟩
  · obtain ⟨⟨ξ, i⟩, hi, t, ht, rfl⟩ := R.exists_eq_usedArc hK hq hlt.le
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hall ξ i hi)
    exact cover w hw i hi t ht hd
  · obtain ⟨w, -, i, t, ht, e⟩ := on z hz
    rw [e, blockArc, groundPoint_blockShift_add]
    linarith [((P (g w)).arcs.arc_mem i t (Ioo_subset_Icc_self ht)).2.1.2]

end IsBlockRow

end Canon.ShadowRow

end
