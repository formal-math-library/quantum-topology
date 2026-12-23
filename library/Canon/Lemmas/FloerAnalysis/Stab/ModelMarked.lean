/-
Compact cores and marked points of the model of a stabilised diagram.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# Compact cores and marked points of the model

The old surface without the open unit disc and the torus without the open disc of radius `7/2`
are compact subsets of the two pieces.  The marked points of a diagram outside the disc, with one
point of the neck, meet every region of the model: the regions off the disc are unchanged, and the
region of the disc and the torus without its circles make one region through the neck.

## Main definitions

* `FloerAnalysis.Stab.oldCore`, `FloerAnalysis.Stab.torusCore`: the compact cores.
* `FloerAnalysis.Stab.modelMarked`: the marked points of the model.

## Main results

* `FloerAnalysis.Stab.exists_modelMarked_mem_component`: they meet every region.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The old surface without the open unit disc about the point of the connected sum. -/
def oldCore : Set X := ((c.coord 0).symm '' ball 0 1)ᶜ

/-- The torus piece of the model without the open disc of radius `7/2` at the puncture. -/
def torusCore : Set (ModelSurface c) :=
  newMap c '' ((torusCoordinates.coord 0).symm '' ball 0 (7 / 2))ᶜ

/-- A point of the neck. -/
def neckPoint : ModelSurface c := oldMap c ((c.coord 0).symm (3 / 4))

/-- The marked points of the model: those of the diagram outside the disc, and one of the
neck. -/
def modelMarked (B : Set X) : Set (ModelSurface c) :=
  insert (neckPoint c) (oldMap c '' (B \ (c.coord 0).source))

variable (hc : (c.coord 0).target = ball 0 4)

omit [RiemannSurface X] in
include hc in
/-- The old core is compact. -/
theorem isCompact_oldCore [CompactSpace X] : IsCompact (oldCore c) :=
  ((c.coord 0).symm.isOpen_image_of_subset_source isOpen_ball
    (show ball (0 : ℂ) 1 ⊆ (c.coord 0).target by
      rw [hc]; exact ball_subset_ball (by norm_num))).isClosed_compl.isCompact

omit [RiemannSurface X] in
include hc in
/-- A point of the coordinate disc of absolute value below one is off the old core, and
conversely. -/
theorem notMem_oldCore_iff {x : X} :
    x ∉ oldCore c ↔ x ∈ (c.coord 0).source ∧ ‖c.coord 0 x‖ < 1 := by
  rw [oldCore, mem_compl_iff, not_not]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ (c.coord 0).target := hc ▸ ball_subset_ball (by norm_num) hv
    exact ⟨(c.coord 0).map_target hv', by
      rw [(c.coord 0).right_inv hv']; exact mem_ball_zero_iff.1 hv⟩
  · exact fun h => ⟨_, mem_ball_zero_iff.2 h.2, (c.coord 0).left_inv h.1⟩

include hc in
/-- The point of the neck has coordinate `3/4`. -/
theorem neck_coord : (c.coord 0).symm (3 / 4) ∈ (oldMap c).source ∩ (c.coord 0).source ∧
    c.coord 0 ((c.coord 0).symm (3 / 4)) = 3 / 4 := by
  have h : (3 / 4 : ℂ) ∈ (c.coord 0).target := by rw [hc, mem_ball_zero_iff]; norm_num
  refine ⟨⟨?_, (c.coord 0).map_target h⟩, (c.coord 0).right_inv h⟩
  rw [oldMap_source]
  rintro ⟨v, hv, he⟩
  have hv' : v ∈ (c.coord 0).target := hc ▸ closedBall_subset_ball (by norm_num) hv
  rw [(c.coord 0).symm.injOn hv' h he, mem_closedBall_zero_iff] at hv
  norm_num at hv

omit [RiemannSurface X] in
include hc in
/-- The torus part of the model outside the open disc of radius `7/2` is compact. -/
theorem isCompact_torusCore : IsCompact (torusCore c) := by
  refine (IsClosed.isCompact (IsOpen.isClosed_compl ?_)).image_of_continuousOn
    ((newMap c).continuousOn.mono fun y hy => ?_)
  · exact (torusCoordinates.coord 0).symm.isOpen_image_of_subset_source isOpen_ball
      (show ball (0 : ℂ) (7 / 2) ⊆ (torusCoordinates.coord 0).target by
        rw [torusCoordinates_target]; exact ball_subset_ball (by norm_num))
  · rw [newMap_source c hc]
    exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)

omit [RiemannSurface X] in
include hc in
/-- A coordinate circle of the torus lies in the interior of the torus core. -/
theorem image_subset_interior_torusCore {T : Set AngleTorus}
    (hT : Disjoint (torusCoordinates.coord 0).source T) :
    newMap c '' T ⊆ interior (torusCore c) := by
  set O := ((torusCoordinates.coord 0).symm '' closedBall 0 (7 / 2))ᶜ with hO
  have hcl : IsCompact ((torusCoordinates.coord 0).symm '' closedBall (0 : ℂ) (7 / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((torusCoordinates.coord 0).continuousOn_symm.mono (by
        rw [torusCoordinates_target]; exact closedBall_subset_ball (by norm_num)))
  have hOsrc : O ⊆ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact fun h => hy (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have hsub : newMap c '' O ⊆ interior (torusCore c) := interior_maximal
    (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    ((newMap c).isOpen_image_of_subset_source hcl.isClosed.isOpen_compl hOsrc)
  refine Subset.trans (image_mono (show T ⊆ O from fun y hy h => ?_)) hsub
  obtain ⟨v, hv, rfl⟩ := h
  refine Set.disjoint_left.1 hT ((torusCoordinates.coord 0).map_target ?_) hy
  rw [torusCoordinates_target]
  exact closedBall_subset_ball (by norm_num) hv

include hc in
/-- The marked points of the model avoid the torus core. -/
theorem disjoint_modelMarked_torusCore (B : Set X) : Disjoint (modelMarked c B) (torusCore c) := by
  obtain ⟨⟨hos, hcs⟩, hval⟩ := neck_coord c hc
  refine Set.disjoint_right.2 ?_
  rintro _ ⟨y, hy, rfl⟩ hm
  have hys : y ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)
  rcases hm with h | ⟨x, hx, h⟩
  · obtain ⟨-, -, hyc, he⟩ := coord_of_oldMap_eq_newMap c hos hys h.symm
    rw [hval] at he
    refine hy ⟨_, ?_, (torusCoordinates.coord 0).left_inv hyc⟩
    rw [he, mem_ball_zero_iff]
    norm_num
  · have hxs : x ∈ (oldMap c).source := by rw [oldMap_source]; exact notMem_small_disc c hx.2
    exact hx.2 (coord_of_oldMap_eq_newMap c hxs hys h).1

include hc in
/-- The marked points of the model avoid the images of sets that avoid the disc and the marked
points, and the coordinate circles. -/
theorem disjoint_modelMarked {B A : Set X} (hA : Disjoint (c.coord 0).source A)
    (hBA : Disjoint B A) {T : Set AngleTorus}
    (hT : Disjoint (torusCoordinates.coord 0).source T) :
    Disjoint (modelMarked c B) (oldMap c '' A ∪ newMap c '' T) := by
  obtain ⟨⟨hos, hcs⟩, -⟩ := neck_coord c hc
  have hAs : ∀ a ∈ A, a ∈ (oldMap c).source := fun a ha => by
    rw [oldMap_source]
    exact notMem_small_disc c fun h => Set.disjoint_left.1 hA h ha
  rw [modelMarked, Set.disjoint_left]
  rintro _ (rfl | ⟨b, hb, rfl⟩) (⟨a, ha, he⟩ | h)
  · exact Set.disjoint_left.1 hA hcs ((oldMap c).injOn (hAs a ha) hos he ▸ ha)
  · exact oldMap_notMem_newMap_image c hos hT hc h
  · have hbs : b ∈ (oldMap c).source := by rw [oldMap_source]; exact notMem_small_disc c hb.2
    exact Set.disjoint_left.1 hBA hb.1 ((oldMap c).injOn (hAs a ha) hbs he ▸ ha)
  · have hbs : b ∈ (oldMap c).source := by rw [oldMap_source]; exact notMem_small_disc c hb.2
    exact oldMap_notMem_newMap_image c hbs hT hc h

include hc in
/-- Let `A` be a closed set off the disc of which `B` meets every component of the complement and
`T` a closed set off the disc of the torus with connected complement.  Then the marked points of
the model meet every component of the complement of the images of `A` and `T`. -/
theorem exists_modelMarked_mem_component [CompactSpace X] {A : Set X} {T : Set AngleTorus}
    (hA : IsClosed A) (hAs : Disjoint (c.coord 0).source A) (hT : IsClosed T)
    (hTs : Disjoint (torusCoordinates.coord 0).source T) (hTc : IsPreconnected Tᶜ) {B : Set X}
    (hB : ∀ x ∉ A, ∃ b ∈ B, b ∈ connectedComponentIn Aᶜ x) {p : ModelSurface c}
    (hp : p ∉ oldMap c '' A ∪ newMap c '' T) :
    ∃ q ∈ modelMarked c B,
      q ∈ connectedComponentIn (oldMap c '' A ∪ newMap c '' T)ᶜ p := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨⟨hos, hcs⟩, hval⟩ := neck_coord c hc
  set U : Set (ModelSurface c) := (oldMap c '' A ∪ newMap c '' T)ᶜ with hU
  have hTsrc : ∀ y ∈ T, y ∈ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates fun h => Set.disjoint_left.1 hTs h hy
  have hAsrc : ∀ x ∈ A, x ∈ (oldMap c).source := fun x hx => by
    rw [oldMap_source]
    exact notMem_small_disc c fun h => Set.disjoint_left.1 hAs h hx
  have hAopen : IsOpen Aᶜ := hA.isOpen_compl
  have hold : ∀ x ∈ (oldMap c).source, x ∉ A → oldMap c x ∈ U := by
    rintro x hx hxA (⟨x', hx', he⟩ | h)
    · exact hxA ((oldMap c).injOn (hAsrc x' hx') hx he ▸ hx')
    · exact oldMap_notMem_newMap_image c hx hTs hc h
  by_cases hn : p ∈ (newMap c).target
  · -- the torus without its circles joins `p` to the neck
    refine ⟨neckPoint c, mem_insert _ _, ?_⟩
    set Q := newMap c '' (Tᶜ \ (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4))
    have hsrc : ∀ y ∈ Tᶜ \ (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4),
        y ∈ (newMap c).source := fun y hy => by rw [newMap_source c hc]; exact hy.2
    have hQc : IsPreconnected Q :=
      (isPreconnected_sdiff_disc (torusCoordinates.coord 0) torusCoordinates_target
        (by norm_num) (by norm_num) hT.isOpen_compl hTc
        fun y hy h => Set.disjoint_left.1 hTs hy h).image _ ((newMap c).continuousOn.mono hsrc)
    have hQU : Q ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩ (⟨x', hx', he⟩ | ⟨y', hy', he⟩)
      · exact Set.disjoint_left.1 hAs
          (coord_of_oldMap_eq_newMap c (hAsrc x' hx') (hsrc y hy) he).1 hx'
      · exact hy.1 ((newMap c).injOn (hTsrc y' hy') (hsrc y hy) he ▸ hy')
    have hmem : ∀ q ∈ (newMap c).target, q ∈ U → q ∈ Q := fun q hq hqU =>
      ⟨(newMap c).symm q, ⟨fun h => hqU (Or.inr ⟨_, h, (newMap c).right_inv hq⟩), by
        have := (newMap c).map_target hq
        rwa [newMap_source c hc] at this⟩, (newMap c).right_inv hq⟩
    exact hQc.subset_connectedComponentIn (hmem p hn hp) hQU
      (hmem _ (oldMap_mem_newMap_target c hos hcs)
        (hold _ hos fun h => Set.disjoint_left.1 hAs hcs h))
  · have ho := (mem_oldMap_target_or c p).resolve_right hn
    set x := (oldMap c).symm p with hx
    have hxs : x ∈ (oldMap c).source := (oldMap c).map_target ho
    have hxp : oldMap c x = p := (oldMap c).right_inv ho
    have hxA : x ∉ A := fun h => hp (Or.inl ⟨x, h, hxp⟩)
    set C := connectedComponentIn Aᶜ x with hC
    set K := (c.coord 0).symm '' closedBall 0 (1 / 4) with hK
    have hCsrc : C \ K ⊆ (oldMap c).source := fun y hy => by rw [oldMap_source]; exact hy.2
    have hCU : oldMap c '' (C \ K) ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact hold y (hCsrc hy) (connectedComponentIn_subset Aᶜ x hy.1)
    have hxC : x ∈ C \ K := ⟨mem_connectedComponentIn hxA, by rwa [oldMap_source] at hxs⟩
    have hcR : ∀ y ∈ (c.coord 0).source, y ∈ C → (c.coord 0).source ⊆ C := fun y hy hyC => by
      rw [hC, connectedComponentIn_eq hyC]
      refine IsPreconnected.subset_connectedComponentIn ?_ hy
        fun z hz h => Set.disjoint_left.1 hAs hz h
      rw [← (c.coord 0).symm_image_target_eq_source, hc]
      exact (convex_ball _ _).isPreconnected.image _
        (by rw [← hc]; exact (c.coord 0).continuousOn_symm)
    by_cases hR : ∃ y ∈ (c.coord 0).source, y ∈ C
    · obtain ⟨y, hy, hyC⟩ := hR
      refine ⟨neckPoint c, mem_insert _ _, ?_⟩
      have hPc : IsPreconnected (oldMap c '' (C \ K)) :=
        (isPreconnected_sdiff_disc (c.coord 0) hc (by norm_num) (by norm_num)
          hAopen.connectedComponentIn isPreconnected_connectedComponentIn (hcR y hy hyC)).image _
          ((oldMap c).continuousOn.mono hCsrc)
      exact hPc.subset_connectedComponentIn ⟨x, hxC, hxp⟩ hCU
        ⟨_, ⟨hcR y hy hyC hcs, by rw [oldMap_source] at hos; exact hos⟩, rfl⟩
    · obtain ⟨b, hbB, hbC⟩ := hB x hxA
      push Not at hR
      have hbs : b ∉ (c.coord 0).source := fun h => hR b h hbC
      refine ⟨oldMap c b, mem_insert_of_mem _ (mem_image_of_mem _ ⟨hbB, hbs⟩), ?_⟩
      have heq : C \ K = C := sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz hzK => by
        obtain ⟨v, hv, rfl⟩ := hzK
        exact hR _ ((c.coord 0).map_target (hc ▸ closedBall_subset_ball (by norm_num) hv)) hz)
      rw [heq] at hCU hCsrc hxC
      exact (isPreconnected_connectedComponentIn.image _ ((oldMap c).continuousOn.mono hCsrc)
        ).subset_connectedComponentIn ⟨x, hxC, hxp⟩ hCU (mem_image_of_mem _ hbC)

end FloerAnalysis.Stab
