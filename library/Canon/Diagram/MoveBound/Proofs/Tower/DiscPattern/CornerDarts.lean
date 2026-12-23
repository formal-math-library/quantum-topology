/-
Patterned complexes whose cells are truncated tetrahedra.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CornerDartFaces

/-!
# Complexes with truncated tetrahedra as cells

If the darts of a patterned complex are the flags of truncated tetrahedra in a space, no two with
the same cell, corner and side and every corner with one, the complex is placed by the corners.

## Main results

* `LowDimensionalTopology.Tower.IsCornerDarts.isPlaced`: such a complex is placed.
* `LowDimensionalTopology.Tower.IsCornerDarts.placedSpace_eq`: its polyhedron is the union of the polytopes.

This file contains auxiliary lemmas only.
-/

open Set NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {L : ι → Fin 4 → ℝ}

variable [Fintype ι] [DecidableEq ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsCornerDarts

variable {X : Type*} {Q : PatternedComplex} {L : X → ι → Fin 4 → ℝ}
  {e : X → (Fin 4 → ℝ) →ₗ[ℝ] E} {cellOf : Fin Q.size → X} {corner : Fin Q.size → Fin 4 → ℝ}
  {side : Fin Q.size → Fin 4 ⊕ ι} (H : IsCornerDarts Q L e cellOf corner side)
include H

omit [Fintype ι] in
/-- The directions of a cell. -/
theorem vectorSpan_cell (d : Fin Q.size) :
    vectorSpan ℝ (cellCorners Q (fun u => e (cellOf u) (corner u)) d) =
      (LinearMap.ker sumMap).map (e (cellOf d)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨corner u - corner w, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sumMap_apply, sumMap_apply,
        show ∑ b, corner u b = 1 from (H.corner_mem u).1,
        show ∑ b, corner w b = 1 from (H.corner_mem w).1, sub_self]
    · simp only [vsub_eq_sub, map_sub, ← H.cellSetoid_iff.1 hu, ← H.cellSetoid_iff.1 hw]
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, sumMap_apply] at hy
    obtain ⟨a, b, c, he, -⟩ := H.exists_combination d (y := y + corner d) (by
      show ∑ i, (y + corner d) i = 1
      rw [← sumMap_apply, map_add, sumMap_apply, sumMap_apply, hy,
        show ∑ i, corner d i = 1 from (H.corner_mem d).1, zero_add])
    rw [add_sub_cancel_right] at he
    rw [he]
    simp only [map_add, map_smul, map_sub]
    have hv : ∀ u, cellOf u = cellOf d →
        e (cellOf d) (corner (Q.flip u)) - e (cellOf d) (corner d) ∈
        vectorSpan ℝ (cellCorners Q (fun u => e (cellOf u) (corner u)) d) := fun u hu =>
      vsub_mem_vectorSpan ℝ
        ⟨Q.flip u, H.cellSetoid_iff.2 ((H.cellOf_flip u).trans hu).symm,
          by simp only [H.cellOf_flip, hu]⟩
        ⟨d, Q.cellSetoid.refl' d, rfl⟩
    exact add_mem (add_mem (Submodule.smul_mem _ a (hv d rfl))
      (Submodule.smul_mem _ b (hv _ (H.cellOf_rot d))))
      (Submodule.smul_mem _ c (hv _ ((H.cellOf_rot _).trans (H.cellOf_rot d))))

omit [Fintype ι] in
/-- The directions of a side. -/
theorem vectorSpan_region (d : Fin Q.size) :
    vectorSpan ℝ (regionCorners Q (fun u => e (cellOf u) (corner u)) d) =
      (LinearMap.ker (sumMap.prod (formMap (L (cellOf d)) (side d)))).map (e (cellOf d)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨u1, u2⟩ := H.eq_of_sameRegion hu
    obtain ⟨w1, w2⟩ := H.eq_of_sameRegion hw
    refine ⟨corner u - corner w, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.prod_apply, Function.prod, sumMap_apply]
        exact (H.corner_mem u).1.trans (H.corner_mem w).1.symm
      · have zu := H.side_zero u
        have zw := H.side_zero w
        rw [u1, u2] at zu
        rw [w1, w2] at zw
        exact zu.trans zw.symm
    · simp only [vsub_eq_sub, map_sub, u1, w1]
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Prod.ext_iff] at hy
    simp only [LinearMap.prod_apply, Function.prod, Prod.fst_zero, Prod.snd_zero, sumMap_apply,
      formMap_apply] at hy
    obtain ⟨a, b, c, he, -, hb, -⟩ := H.exists_combination d (y := y + corner d) (by
      show ∑ i, (y + corner d) i = 1
      rw [← sumMap_apply, map_add, sumMap_apply, sumMap_apply, hy.1,
        show ∑ i, corner d i = 1 from (H.corner_mem d).1, zero_add])
    obtain ⟨-, -, b3⟩ := H.head_forms (Q.rot d)
    simp only [H.cellOf_rot, Q.rot_rot_rot] at b3
    rw [← formMap_apply _ _ (y + corner d), map_add, formMap_apply, formMap_apply, hy.2,
      H.side_zero, add_zero] at hb
    have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right b3.ne'
    subst hb0
    rw [add_sub_cancel_right, zero_smul, add_zero] at he
    rw [he]
    simp only [map_add, map_smul, map_sub]
    have hd : e (cellOf d) (corner d) ∈ regionCorners Q (fun u => e (cellOf u) (corner u)) d :=
      ⟨d, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    refine add_mem (Submodule.smul_mem _ a (vsub_mem_vectorSpan ℝ ⟨Q.next d, ?_, ?_⟩ hd))
      (Submodule.smul_mem _ c (vsub_mem_vectorSpan ℝ ⟨Q.flip (Q.rot (Q.rot d)), ?_, ?_⟩ hd))
    · exact (Equiv.Perm.SameCycle.refl _ _).apply_right
    · simp only [PatternedComplex.next_apply, H.cellOf_rot, H.cellOf_flip, H.corner_rot]
    · refine H.sameRegion_iff.2 ⟨by simp only [H.cellOf_flip, H.cellOf_rot], ?_⟩
      rw [← H.side_rot, Q.rot_rot_rot]
    · simp only [H.cellOf_rot, H.cellOf_flip]

/-- **A complex of corners and sides of truncated tetrahedra is placed.** -/
theorem isPlaced [FiniteDimensional ℝ E] : IsPlaced Q fun u => e (cellOf u) (corner u) where
  pos_rot d := by simp only [H.cellOf_rot, H.corner_rot]
  pos_glue d hd := by simp only [H.glue_flip d hd, H.cellOf_flip]
  pos_flip_ne d h := by
    simp only [H.cellOf_flip] at h
    exact H.corner_flip_ne d (H.injective _ h)
  finrank_region d := by
    rw [H.vectorSpan_region,
      ← (Submodule.equivMapOfInjective _ (H.injective _) _).finrank_eq]
    set φ := sumMap.prod (formMap (L (cellOf d)) (side d))
    obtain ⟨-, -, b3⟩ := H.head_forms (Q.rot d)
    simp only [H.cellOf_rot, Q.rot_rot_rot] at b3
    have hs : Function.Surjective φ := fun ⟨r, s⟩ => by
      refine ⟨r • corner d + (s / cutForm (L (cellOf d)) (side d) (corner (Q.flip (Q.rot d)))) •
        (corner (Q.flip (Q.rot d)) - corner d), ?_⟩
      simp only [φ, map_add, map_smul, map_sub, LinearMap.prod_apply, Function.prod, sumMap_apply,
        formMap_apply, H.side_zero, show ∀ u, ∑ b, corner u b = 1 from fun u => (H.corner_mem u).1]
      simp [div_mul_cancel₀ _ b3.ne']
    have := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at this
    omega
  finrank_cell d := by
    rw [H.vectorSpan_cell, ← (Submodule.equivMapOfInjective _ (H.injective _) _).finrank_eq]
    have hs : Function.Surjective sumMap := fun r =>
      ⟨Pi.single 0 r, by rw [sumMap_apply]; simp⟩
    have := sumMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at this
    omega
  exists_support d := by
    obtain ⟨g, hg⟩ := (e (cellOf d)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (H.injective _))
    let f := LinearMap.toContinuousLinearMap (-(formMap (L (cellOf d)) (side d) ∘ₗ g))
    refine ⟨f.toContinuousAffineMap, ?_, ?_⟩ <;> rw [H.cellBody_eq] <;>
      rintro _ ⟨y, hy, rfl⟩
    · show -formMap _ _ (g (e _ y)) ≤ 0
      rw [show g (e _ y) = y from LinearMap.congr_fun hg y]
      linarith [hy.2 (side d), formMap_apply (L (cellOf d)) (side d) y]
    · show -formMap _ _ (g (e _ y)) = 0 ↔ _
      rw [show g (e _ y) = y from LinearMap.congr_fun hg y, H.facet_eq, neg_eq_zero,
        formMap_apply, (H.injective _).mem_set_image]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  exists_side d := by
    obtain ⟨g, hg⟩ := (e (cellOf d)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (H.injective _))
    let f := LinearMap.toContinuousLinearMap (-(formMap (L (cellOf d)) (side (Q.flip d)) ∘ₗ g))
    refine ⟨f.toContinuousAffineMap, ?_, ?_⟩ <;> rw [H.facet_eq] <;>
      rintro _ ⟨y, hy, rfl⟩
    · show -formMap _ _ (g (e _ y)) ≤ 0
      rw [show g (e _ y) = y from LinearMap.congr_fun hg y]
      linarith [hy.1.2 (side (Q.flip d)), formMap_apply (L (cellOf d)) (side (Q.flip d)) y]
    · show -formMap _ _ (g (e _ y)) = 0 ↔ _
      rw [show g (e _ y) = y from LinearMap.congr_fun hg y, neg_eq_zero, formMap_apply]
      simp only [H.cellOf_flip]
      rw [← image_segment_map, (H.injective _).mem_set_image, ← H.segment_eq]
      exact ⟨fun h => ⟨hy.1, hy.2, h⟩, fun h => h.2.2⟩
  frontier_cell d := by
    rw [H.cellBody_eq]
    have hS : cutBody (L (cellOf d)) = {y | y ∈ cutBody (L (cellOf d)) ∧
        ∀ i ∈ (∅ : Set (Fin 4 ⊕ ι)), cutForm (L (cellOf d)) i y = 0} := by simp
    rw [hS]
    intro z hz
    obtain ⟨y, hy, -, rfl, i, -, hi⟩ :=
      exists_zero_of_mem_intrinsicFrontier (H.separated _) (H.injective _) ∅ hz
    obtain ⟨j, hj, -⟩ := (H.separated (cellOf d)).exists_corner_isMaxOn
      (f := fun _ => 0) (fun a b r => by simp) hy (S := {i}) (by simpa using hi)
    obtain ⟨u, hu, hue⟩ := H.exists_dart _ j
    obtain ⟨j', hj', hsides, -⟩ := H.exists_triple u
    have hm : i ∈ cutSides (L (cellOf u)) j' := by
      refine by_contra fun hn => ((cutForm_cutPoint j' i).2 hn).ne' ?_
      rw [hj', hu, hue]
      exact (cutForm_cutPoint j i).1 (hj i rfl)
    simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hm
    have key : ∀ w, cellOf w = cellOf d → i = side w →
        e (cellOf d) y ∈
          ⋃ v ∈ {v | Q.cellSetoid d v}, facet Q (fun u => e (cellOf u) (corner u)) v :=
      fun w hw hiw => mem_iUnion₂.2 ⟨w, H.cellSetoid_iff.2 hw.symm, by
        rw [H.facet_eq, hw, ← hiw]; exact ⟨y, ⟨hy, hi⟩, rfl⟩⟩
    rcases hm with h | h | h
    · exact key _ hu h
    · exact key _ ((H.cellOf_rot u).trans hu) h
    · exact key _ (((H.cellOf_rot _).trans (H.cellOf_rot u)).trans hu) h
  frontier_region d := by
    rw [H.facet_eq]
    have hS : {y | y ∈ cutBody (L (cellOf d)) ∧ cutForm (L (cellOf d)) (side d) y = 0} =
        {y | y ∈ cutBody (L (cellOf d)) ∧
          ∀ i ∈ ({side d} : Set _), cutForm (L (cellOf d)) i y = 0} := by simp
    rw [hS]
    intro z hz
    obtain ⟨y, hy, hyd, rfl, i, hid, hi⟩ :=
      exists_zero_of_mem_intrinsicFrontier (H.separated _) (H.injective _) _ hz
    obtain ⟨j, hj, -⟩ := (H.separated (cellOf d)).exists_corner_isMaxOn
      (f := fun _ => 0) (fun a b r => by simp) hy (S := {side d, i})
      (by simp [hyd _ rfl, hi])
    obtain ⟨u, hu, hue⟩ : cutPoint (L (cellOf d)) j ∈ corner '' {u | Q.SameRegion d u} := by
      rw [H.image_corner_face]
      exact ⟨j, fun k hk => hj k (Or.inl hk), rfl⟩
    obtain ⟨h1, h2⟩ := H.eq_of_sameRegion hu
    obtain ⟨j', hj', hsides, -⟩ := H.exists_triple u
    have hm : i ∈ cutSides (L (cellOf u)) j' := by
      refine by_contra fun hn => ((cutForm_cutPoint j' i).2 hn).ne' ?_
      rw [hj', h1, hue]
      exact (cutForm_cutPoint j i).1 (hj i (Or.inr rfl))
    have key : ∀ w, Q.SameRegion d w → i = side (Q.flip w) →
        e (cellOf d) y ∈ ⋃ v ∈ {v | Q.SameRegion d v}, segment ℝ (e (cellOf v) (corner v))
          (e (cellOf (Q.flip v)) (corner (Q.flip v))) := fun w hw hiw => by
      obtain ⟨w1, w2⟩ := H.eq_of_sameRegion hw
      refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
      rw [H.cellOf_flip, ← image_segment_map, ← H.segment_eq]
      refine ⟨y, ⟨w1 ▸ hy, ?_, ?_⟩, by rw [w1]⟩
      · rw [w1, w2]; exact hyd _ rfl
      · rw [w1, ← hiw]; exact hi
    simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd (h.trans h2) hid
    · exact key u hu (h.trans (H.side_rot u))
    · refine key (Q.flip (Q.rot (Q.rot u))) (H.sameRegion_iff.2 ⟨?_, ?_⟩)
        (by rw [Q.flip_flip]; exact h)
      · rw [H.cellOf_flip, H.cellOf_rot, H.cellOf_rot, h1]
      · rw [← H.side_rot, Q.rot_rot_rot, h2]
  eq_of_mem_openEdge d d' hd hne := by
    obtain ⟨z, hz, hz'⟩ := hne
    obtain ⟨h1, h2⟩ := H.eq_of_sameRegion hd
    simp only [openEdge, H.cellOf_flip] at hz hz'
    rw [← image_openSegment_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← image_segment_map, h1] at hz'
    obtain ⟨y', hy', hye⟩ := hz'
    rw [H.injective _ hye, ← H.segment_eq] at hy'
    obtain ⟨-, -, hz2⟩ := hy'
    rw [h1] at hz2
    have hside : side (Q.flip d') = side (Q.flip d) :=
      (H.eq_side_of_mem_openSegment d hy hz2).resolve_left fun h => H.side_flip_ne d'
        (h.trans h2.symm)
    have hmem : corner d' ∈ segment ℝ (corner d) (corner (Q.flip d)) := by
      rw [← H.segment_eq]
      refine ⟨h1 ▸ H.corner_mem d', ?_, ?_⟩
      · rw [← h1, ← h2]; exact H.side_zero d'
      · rw [← h1, ← hside]
        have := H.side_zero (Q.rot d')
        rwa [H.cellOf_rot, H.corner_rot, H.side_rot] at this
    rw [← convexHull_pair] at hmem
    obtain ⟨j', hj', -⟩ := H.exists_triple d'
    have hex : corner d' = corner d ∨ corner d' = corner (Q.flip d) := by
      by_contra hcon
      push Not at hcon
      rw [convexHull_pair] at hmem
      have ho := mem_openSegment_of_ne_left_right hcon.1.symm hcon.2.symm hmem
      have hz : cutForm (L (cellOf d)) (side (Q.rot (Q.rot d'))) (corner d') = 0 := by
        have := H.side_zero (Q.rot (Q.rot d'))
        rwa [H.cellOf_rot, H.cellOf_rot, H.corner_rot, H.corner_rot, h1] at this
      obtain ⟨-, -, -, -, n1, n2⟩ := H.exists_triple d'
      rcases H.eq_side_of_mem_openSegment d ho hz with h | h
      · exact n1 (h.trans h2.symm)
      · exact n2 ((h.trans hside.symm).trans (H.side_rot d').symm)
    rcases hex with h | h
    · exact (H.eq_of _ _ h1 h h2).symm
    · exfalso
      have e' : Q.next d = d' := H.eq_of _ _
        (by rw [PatternedComplex.next_apply, H.cellOf_rot, H.cellOf_flip, h1])
        (by rw [PatternedComplex.next_apply, H.corner_rot, h]) (by rw [H.side_next, h2])
      rw [← e', PatternedComplex.next_apply, ← H.side_rot, ← H.side_rot] at hside
      obtain ⟨-, -, -, -, hn, -⟩ := H.exists_triple (Q.flip d)
      rw [hside, H.side_rot d] at hn
      exact hn rfl
  region_of_mem_openEdge d d' hd hne := by
    obtain ⟨z, hz, hz'⟩ := hne
    have hc : cellOf d' = cellOf d := (H.cellSetoid_iff.1 hd).symm
    simp only [openEdge, H.cellOf_flip] at hz
    rw [← image_openSegment_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [H.facet_eq, hc] at hz'
    obtain ⟨y', ⟨-, hy'⟩, hye⟩ := hz'
    rw [H.injective _ hye] at hy'
    rcases H.eq_side_of_mem_openSegment d hy hy' with h | h
    · exact Or.inl (H.sameRegion_iff.2 ⟨hc, h⟩)
    · exact Or.inr (H.sameRegion_iff.2 ⟨hc.trans (H.cellOf_flip d).symm, h⟩)
  not_sameRegion_flip d h := H.side_flip_ne d (H.eq_of_sameRegion h).2
  region_of_mem_inner d d' hne := by
    obtain ⟨z, hz, hz'⟩ := hne
    rw [H.facet_eq] at hz hz'
    obtain ⟨y, ⟨hy, hyd⟩, rfl⟩ := intrinsicInterior_subset hz
    obtain ⟨y', ⟨hy', hyd'⟩, hye⟩ := hz'
    obtain ⟨g, hg⟩ := (e (cellOf d)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (H.injective _))
    have hge := LinearMap.congr_fun hg
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hge
    have honly : ∀ i, cutForm (L (cellOf d)) i y = 0 ↔ i = side d := by
      refine fun i => ⟨fun hi => by_contra fun hne => ?_, fun h => h ▸ hyd⟩
      obtain ⟨v, hv, hvd, hvpos⟩ : ∃ v ∈ cutBody (L (cellOf d)),
          cutForm (L (cellOf d)) (side d) v = 0 ∧ 0 < cutForm (L (cellOf d)) i v := by
        obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
        by_cases hm : i ∈ cutSides (L (cellOf d)) j
        · obtain ⟨v, hv, hv0, hvi⟩ := exists_release j hm
          exact ⟨v, hv, hv0 _ (by simp [hsides]) (Ne.symm hne), hvi⟩
        · exact ⟨_, cutPoint_mem_cutBody j, (cutForm_cutPoint j _).1 (by simp [hsides]),
            (cutForm_cutPoint j i).2 hm⟩
      have := pos_of_mem_intrinsicInterior (f := formMap (L (cellOf d)) i ∘ₗ g) (fun w hw => by
          obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hw
          simpa [hge, formMap_apply] using hu.2 i)
        hz ⟨v, ⟨hv, hvd⟩, rfl⟩ (by simpa [hge, formMap_apply] using hvpos)
      simp [hge, formMap_apply, hi] at this
    rcases H.side_meet d (cellOf d') y y' hy hy' hye.symm honly with hc | ⟨hk, hc, hz0⟩
    · rw [hc] at hye hyd'
      rw [H.injective _ hye] at hyd'
      exact Or.inl (H.sameRegion_iff.2 ⟨hc, (honly _).1 hyd'⟩)
    · exact Or.inr ⟨hk, H.sameRegion_iff.2 ⟨hc, hz0 _ hyd'⟩⟩
  cell_of_mem_inner d d' hne := by
    obtain ⟨z, hz, hz'⟩ := hne
    rw [H.cellBody_eq] at hz hz'
    obtain ⟨y, hy, rfl⟩ := intrinsicInterior_subset hz
    obtain ⟨y', hy', hye⟩ := hz'
    obtain ⟨g, hg⟩ := (e (cellOf d)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (H.injective _))
    have hge := LinearMap.congr_fun hg
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hge
    refine H.cellSetoid_iff.2 (H.cell_meet _ _ y y' hy hy' hye.symm fun i => ?_)
    obtain ⟨v, hv, hvi⟩ : ∃ v ∈ cutBody (L (cellOf d)), 0 < cutForm (L (cellOf d)) i v := by
      obtain ⟨j, -⟩ := H.exists_triple d
      by_cases hm : i ∈ cutSides (L (cellOf d)) j
      · obtain ⟨v, hv, -, hvi⟩ := exists_release j hm
        exact ⟨v, hv, hvi⟩
      · exact ⟨_, cutPoint_mem_cutBody j, (cutForm_cutPoint j i).2 hm⟩
    have := pos_of_mem_intrinsicInterior (f := formMap (L (cellOf d)) i ∘ₗ g) (fun w hw => by
        obtain ⟨u, hu, rfl⟩ := hw
        simpa [hge, formMap_apply] using hu.2 i)
      hz ⟨v, hv, rfl⟩ (by simpa [hge, formMap_apply] using hvi)
    simpa [hge, formMap_apply] using this

/-- **The polyhedron is the union of the polytopes.** -/
theorem placedSpace_eq :
    placedSpace Q (fun u => e (cellOf u) (corner u)) = ⋃ p, e p '' cutBody (L p) := by
  refine Subset.antisymm (iUnion_subset fun d => ?_) (iUnion_subset fun p => ?_)
  · rw [H.cellBody_eq]
    exact subset_iUnion (fun p => e p '' cutBody (L p)) _
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, -⟩ := (H.separated p).exists_corner_isMaxOn
      (f := fun _ => 0) (fun a b r => by simp) hy (S := ∅) (by simp)
    obtain ⟨u, hu, -⟩ := H.exists_dart p j
    exact mem_iUnion.2 ⟨u, by rw [H.cellBody_eq, hu]; exact ⟨y, hy, rfl⟩⟩

end IsCornerDarts

end LowDimensionalTopology.Tower
