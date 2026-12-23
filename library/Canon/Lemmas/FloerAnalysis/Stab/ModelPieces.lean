/-
The product piece of the model of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The product piece of the model

The piece of the old surface off the closed disc of radius `1/2` about the point of the connected
sum and the part of the torus off the closed disc of radius `3` about its puncture are disjoint
open pieces of the model.  The new circles lie in the second, meet once, have no interior, and do
not disconnect it.

## Main definitions

* `FloerAnalysis.Stab.oldPiece`, `FloerAnalysis.Stab.torusBand`: the two pieces.

## Main results

* `FloerAnalysis.Stab.disjoint_oldPiece_torusBand`: they are disjoint.
* `FloerAnalysis.Stab.isPreconnected_torusBand_sdiff`: the new circles do not disconnect the band.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- A closed coordinate disc of radius less than four is closed. -/
theorem isClosed_disc {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {e : OpenPartialHomeomorph Y ℂ} (he : e.target = ball 0 4) {r : ℝ} (hr : r < 4) :
    IsClosed (e.symm '' closedBall 0 r) :=
  ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (e.continuousOn_symm.mono (he ▸ closedBall_subset_ball hr))).isClosed

/-- A point outside a coordinate lies in none of its closed discs. -/
theorem notMem_disc {Y : Type*} [TopologicalSpace Y] {e : OpenPartialHomeomorph Y ℂ}
    (he : e.target = ball 0 4) {r : ℝ} (hr : r < 4) {y : Y} (hy : y ∉ e.source) :
    y ∉ e.symm '' closedBall 0 r := by
  rintro ⟨v, hv, rfl⟩
  exact hy (e.map_target (he ▸ closedBall_subset_ball hr hv))

/-- The old piece of the product: `X` off the closed disc of radius `1/2`. -/
def oldPiece : OpenPartialHomeomorph X (ModelSurface c) :=
  (oldMap c).restrOpen ((c.coord 0).symm '' closedBall 0 (1 / 2))ᶜ
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      ((c.coord 0).continuousOn_symm.mono
        ((closedBall_subset_closedBall (by norm_num)).trans (c.closedBall_subset 0)))).isClosed.isOpen_compl

/-- The new piece of the product: the torus off the closed disc of radius `3`. -/
def torusBand : Set (ModelSurface c) :=
  newMap c '' ((newMap c).source \ (torusCoordinates.coord 0).symm '' closedBall 0 3)

/-- The old piece acts as the piece of `X` in the model. -/
theorem coe_oldPiece : ⇑(oldPiece c) = oldMap c := rfl

/-- The old piece is defined off the closed disc of radius `1/2`. -/
theorem oldPiece_source :
    (oldPiece c).source = ((c.coord 0).symm '' closedBall 0 (1 / 2))ᶜ := by
  rw [oldPiece, OpenPartialHomeomorph.restrOpen_source, oldMap_source]
  refine inter_eq_right.2 (compl_subset_compl.2 (image_mono ?_))
  exact closedBall_subset_closedBall (by norm_num)

/-- A point of the old piece is a point of the piece of `X`. -/
theorem oldPiece_source_subset : (oldPiece c).source ⊆ (oldMap c).source :=
  inter_subset_left

/-- A point outside the coordinate is in the old piece. -/
theorem mem_oldPiece_source (hc : (c.coord 0).target = ball 0 4) {x : X}
    (hx : x ∉ (c.coord 0).source) : x ∈ (oldPiece c).source := by
  rw [oldPiece_source]
  exact notMem_disc hc (by norm_num) hx

/-- The old piece is holomorphic both ways. -/
theorem contMDiffOn_oldPiece :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (oldPiece c) (oldPiece c).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (oldPiece c).symm (oldPiece c).target :=
  ⟨(contMDiffOn_oldMap c).1.mono inter_subset_left, (contMDiffOn_oldMap c).2.mono inter_subset_left⟩

omit [RiemannSurface X] in
/-- The band is open. -/
theorem isOpen_torusBand : IsOpen (torusBand c) :=
  (newMap c).isOpen_image_of_subset_source
    ((newMap c).open_source.sdiff (isClosed_disc torusCoordinates_target (by norm_num)))
    sdiff_subset

/-- The two pieces are disjoint. -/
theorem disjoint_oldPiece_torusBand : Disjoint (oldPiece c).target (torusBand c) := by
  refine Set.disjoint_left.2 fun p hp hb => ?_
  obtain ⟨y, ⟨hy, hy3⟩, rfl⟩ := hb
  have hx := (oldPiece c).map_target hp
  have he : oldMap c ((oldPiece c).symm (newMap c y)) = newMap c y := (oldPiece c).right_inv hp
  obtain ⟨hxs, hne, hys, heq⟩ :=
    coord_of_oldMap_eq_newMap c (oldPiece_source_subset c hx) hy he
  rw [oldPiece_source] at hx
  refine hy3 ⟨torusCoordinates.coord 0 y, mem_closedBall_zero_iff.2 ?_,
    (torusCoordinates.coord 0).left_inv hys⟩
  have hbig : (1 / 2 : ℝ) < ‖c.coord 0 ((oldPiece c).symm (newMap c y))‖ :=
    lt_of_not_ge fun h => hx ⟨_, mem_closedBall_zero_iff.2 h, (c.coord 0).left_inv hxs⟩
  rw [heq, norm_inv]
  exact ((inv_lt_comm₀ (norm_pos_iff.2 hne) (by norm_num)).2
    (lt_of_le_of_lt (by norm_num) hbig)).le

variable (hc : (c.coord 0).target = ball 0 4)

include hc

omit [RiemannSurface X] in
/-- A point of the torus outside the coordinate at the puncture lies in the band. -/
theorem newMap_mem_torusBand {y : AngleTorus} (hy : y ∉ (torusCoordinates.coord 0).source) :
    newMap c y ∈ torusBand c :=
  ⟨y, ⟨by rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates hy,
    notMem_disc torusCoordinates_target (by norm_num) hy⟩, rfl⟩

/-- A point off both pieces is a point of the coordinate at the puncture of the torus. -/
theorem exists_newMap_eq {p : ModelSurface c} (hp : p ∉ (oldPiece c).target ∪ torusBand c) :
    ∃ y ∈ (newMap c).source, y ∈ (torusCoordinates.coord 0).source ∧ newMap c y = p := by
  have hn : p ∈ (newMap c).target := by
    refine (mem_oldMap_target_or c p).elim (fun ho => ?_) id
    have hx : (oldMap c).symm p ∉ (oldPiece c).source := fun h => hp (Or.inl (by
      have := (oldPiece c).map_source h
      rwa [coe_oldPiece, (oldMap c).right_inv ho] at this))
    have hxc : (oldMap c).symm p ∈ (c.coord 0).source :=
      not_not.1 fun h => hx (mem_oldPiece_source c hc h)
    have := oldMap_mem_newMap_target c ((oldMap c).map_target ho) hxc
    rwa [(oldMap c).right_inv ho] at this
  refine ⟨_, (newMap c).map_target hn, not_not.1 fun h => hp (Or.inr ?_), (newMap c).right_inv hn⟩
  have := newMap_mem_torusBand c hc h
  rwa [(newMap c).right_inv hn] at this

omit hc

/-- The two coordinate circles of the torus. -/
theorem range_torusLower_inter_range_torusUpper :
    range torusLower ∩ range torusUpper = {AngleTorus.mk 1 1} := by
  refine Subset.antisymm ?_ (by rintro _ rfl; exact ⟨⟨1, rfl⟩, 1, rfl⟩)
  rintro q ⟨⟨s, rfl⟩, t, ht⟩
  exact congrArg (fun u => AngleTorus.mk u 1) (congrArg Prod.fst ht).symm

/-- The torus without its two coordinate circles is connected. -/
theorem isPreconnected_compl_torusCircles :
    IsPreconnected (range torusLower ∪ range torusUpper)ᶜ := by
  have h : (range torusLower ∪ range torusUpper)ᶜ =
      (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) '' ({1}ᶜ ×ˢ {1}ᶜ) := by
    refine Set.ext fun q => ⟨fun h => ⟨(q.1, q.2), ⟨fun h1 => h (Or.inr ⟨q.2, ?_⟩),
      fun h2 => h (Or.inl ⟨q.1, ?_⟩)⟩, rfl⟩, ?_⟩
    · exact Prod.ext (mem_singleton_iff.1 h1).symm rfl
    · exact Prod.ext rfl (mem_singleton_iff.1 h2).symm
    rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact hv (congrArg Prod.snd ht).symm
    · exact hu (congrArg Prod.fst ht).symm
  rw [h]
  exact (isPreconnected_compl_one.prod isPreconnected_compl_one).image _
    (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn

/-- The two coordinate circles of the torus are closed. -/
theorem isClosed_torusCircles : IsClosed (range torusLower) ∧ IsClosed (range torusUpper) :=
  ⟨(isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).isClosed,
    (isCompact_range (AngleTorus.continuous_mk continuous_const continuous_id)).isClosed⟩

/-- The two coordinate circles of the torus have no interior. -/
theorem interior_torusCircles : interior (range torusLower ∪ range torusUpper) = ∅ := by
  have h1 : interior ({1} : Set Circle) = ∅ := by
    by_contra h
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 h
    have ho : IsOpen ({1} : Set Circle) := by
      rw [show ({1} : Set Circle) = interior {1} from
        (Subset.antisymm (fun v hv => by
          obtain rfl := mem_singleton_iff.1 hv
          have := mem_singleton_iff.1 (interior_subset hu)
          subst this
          exact hu) interior_subset)]
      exact isOpen_interior
    rcases isClopen_iff.1 ⟨isClosed_singleton, ho⟩ with h' | h'
    · exact singleton_ne_empty 1 h'
    · have := h'.symm ▸ mem_univ (Circle.exp Real.pi)
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (mem_singleton_iff.1 this)
      have hm' : (1 : ℝ) = 2 * m := by
        have := Real.pi_ne_zero
        field_simp at hm
        linarith
      have hz : (1 : ℤ) = 2 * m := by exact_mod_cast hm'
      omega
  have hl : interior (range torusLower) = ∅ := by
    refine eq_empty_of_subset_empty fun q hq => ?_
    have hsub : range torusLower ⊆ ((fun q : AngleTorus => q.2) ⁻¹' {1}) := by
      rintro _ ⟨t, rfl⟩; rfl
    have := interior_mono hsub hq
    rw [← (show IsOpenMap (fun q : AngleTorus => q.2) from
      isOpenMap_snd).preimage_interior_eq_interior_preimage AngleTorus.continuous_snd, h1] at this
    exact this
  have hu : interior (range torusUpper) = ∅ := by
    refine eq_empty_of_subset_empty fun q hq => ?_
    have hsub : range torusUpper ⊆ ((fun q : AngleTorus => q.1) ⁻¹' {1}) := by
      rintro _ ⟨t, rfl⟩; rfl
    have := interior_mono hsub hq
    rw [← (show IsOpenMap (fun q : AngleTorus => q.1) from
      isOpenMap_fst).preimage_interior_eq_interior_preimage AngleTorus.continuous_fst, h1] at this
    exact this
  rw [interior_union_isClosed_of_interior_empty isClosed_torusCircles.1 hu, hl]

include hc

omit [RiemannSurface X] in
/-- The new circles and the band: both lie in it. -/
theorem newMap_range_subset_torusBand :
    range (newMap c ∘ torusLower) ⊆ torusBand c ∧ range (newMap c ∘ torusUpper) ⊆ torusBand c :=
  ⟨range_subset_iff.2 fun t => newMap_mem_torusBand c hc (mk_notMem_torusCoord_source t).1,
    range_subset_iff.2 fun t => newMap_mem_torusBand c hc (mk_notMem_torusCoord_source t).2⟩

omit [RiemannSurface X] in
/-- The coordinate circles lie in the piece of the torus. -/
theorem torusCircles_subset_source : range torusLower ∪ range torusUpper ⊆ (newMap c).source := by
  rintro y (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> rw [newMap_source c hc] <;>
    first
      | exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source t).1
      | exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source t).2

omit [RiemannSurface X] in
/-- The band without the new circles, as an image. -/
theorem torusBand_sdiff :
    torusBand c \ (range (newMap c ∘ torusLower) ∪ range (newMap c ∘ torusUpper)) =
      newMap c '' ((range torusLower ∪ range torusUpper)ᶜ \
        (torusCoordinates.coord 0).symm '' closedBall 0 3) := by
  rw [range_comp (newMap c) torusLower, range_comp (newMap c) torusUpper, ← image_union]
  ext p
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    exact ⟨y, ⟨fun h => hn (mem_image_of_mem _ h), hy.2⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hy3⟩, rfl⟩
    have hys : y ∈ (newMap c).source := by
      rw [newMap_source c hc]
      exact fun h => hy3 (image_mono (closedBall_subset_closedBall (by norm_num)) h)
    refine ⟨⟨y, ⟨hys, hy3⟩, rfl⟩, ?_⟩
    rintro ⟨y', hy', he⟩
    exact hy ((newMap c).injOn (torusCircles_subset_source c hc hy') hys he ▸ hy')

omit [RiemannSurface X] in
/-- The band without the new circles is connected. -/
theorem isPreconnected_torusBand_sdiff :
    IsPreconnected
      (torusBand c \ (range (newMap c ∘ torusLower) ∪ range (newMap c ∘ torusUpper))) := by
  rw [torusBand_sdiff c hc]
  refine (isPreconnected_sdiff_disc (torusCoordinates.coord 0) torusCoordinates_target
    (by norm_num) (by norm_num) (isClosed_torusCircles.1.union isClosed_torusCircles.2).isOpen_compl
    isPreconnected_compl_torusCircles fun y hy h => ?_).image _
    ((newMap c).continuousOn.mono fun y hy => ?_)
  · rcases h with h | h
    · exact Set.disjoint_left.1 disjoint_torusCoord_source.1 hy h
    · exact Set.disjoint_left.1 disjoint_torusCoord_source.2 hy h
  · rw [newMap_source c hc]
    exact fun h => hy.2 (image_mono (closedBall_subset_closedBall (by norm_num)) h)

/-- No compact part of the band holds all of it but the new circles. -/
theorem not_subset_compact_torusBand {C : Set (ModelSurface c)} (hC : C ⊆ torusBand c)
    (hCc : IsCompact C) :
    ¬ torusBand c \ (range (newMap c ∘ torusLower) ∪ range (newMap c ∘ torusUpper)) ⊆ C := by
  intro hsub
  rw [torusBand_sdiff c hc] at hsub
  set e := torusCoordinates.coord 0
  have hmem : ∀ t : ℝ, t ∈ Icc (3 : ℝ) (7 / 2) → (t : ℂ) ∈ e.target := fun t ht => by
    rw [torusCoordinates_target, mem_ball_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hsrc : ∀ t : ℝ, t ∈ Icc (3 : ℝ) (7 / 2) → e.symm t ∈ (newMap c).source := fun t ht => by
    rw [newMap_source c hc]
    rintro ⟨v, hv, he⟩
    have := e.symm.injOn (show v ∈ e.target from torusCoordinates_target ▸
      closedBall_subset_ball (by norm_num) hv) (hmem t ht) he
    subst this
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])] at hv
    linarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ => newMap c (e.symm t)) (Icc (3 : ℝ) (7 / 2)) :=
    (newMap c).continuousOn.comp (e.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn
      fun t ht => hmem t ht) fun t ht => hsrc t ht
  have hIoc : ∀ t ∈ Ioc (3 : ℝ) (7 / 2), newMap c (e.symm t) ∈ C := fun t ht => by
    refine hsub ⟨e.symm t, ⟨fun h => ?_, ?_⟩, rfl⟩
    · have hs := e.map_target (hmem t (Ioc_subset_Icc_self ht))
      rcases h with h | h
      · exact Set.disjoint_left.1 disjoint_torusCoord_source.1 hs h
      · exact Set.disjoint_left.1 disjoint_torusCoord_source.2 hs h
    · rintro ⟨v, hv, he⟩
      have := e.symm.injOn (show v ∈ e.target from torusCoordinates_target ▸
        closedBall_subset_ball (by norm_num) hv) (hmem t (Ioc_subset_Icc_self ht)) he
      subst this
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])] at hv
      linarith [ht.1]
  have h3 : newMap c (e.symm ((3 : ℝ) : ℂ)) ∈ C := by
    have hcl : (3 : ℝ) ∈ closure (Ioc (3 : ℝ) (7 / 2)) := by
      rw [closure_Ioc (by norm_num)]
      exact left_mem_Icc.2 (by norm_num)
    have hmaps : MapsTo (fun t : ℝ => newMap c (e.symm t)) (Ioc (3 : ℝ) (7 / 2)) C := hIoc
    have := hmaps.closure_of_continuousWithinAt (fun t ht => (hcont t ((closure_Ioc (by
      norm_num : (3 : ℝ) ≠ 7 / 2)) ▸ ht)).mono Ioc_subset_Icc_self) hcl
    rwa [hCc.isClosed.closure_eq] at this
  obtain ⟨y, ⟨hy, hy3⟩, he⟩ := hC h3
  rw [(newMap c).injOn hy (hsrc 3 (left_mem_Icc.2 (by norm_num))) he] at hy3
  exact hy3 ⟨_, by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)],
    rfl⟩

omit [RiemannSurface X] in
/-- The new circles have no interior in the model. -/
theorem interior_newCircles :
    interior (range (newMap c ∘ torusLower) ∪ range (newMap c ∘ torusUpper)) = ∅ := by
  rw [range_comp (newMap c) torusLower, range_comp (newMap c) torusUpper, ← image_union]
  refine eq_empty_of_subset_empty fun p hp => ?_
  set O := interior (newMap c '' (range torusLower ∪ range torusUpper))
  have hOt : O ⊆ (newMap c).target := fun q hq => by
    obtain ⟨y, hy, rfl⟩ := interior_subset hq
    exact (newMap c).map_source (torusCircles_subset_source c hc hy)
  have hsub : (newMap c).symm '' O ⊆ interior (range torusLower ∪ range torusUpper) := by
    refine interior_maximal ?_
      ((newMap c).symm.isOpen_image_of_subset_source isOpen_interior hOt)
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, hy, rfl⟩ := interior_subset hq
    rwa [(newMap c).left_inv (torusCircles_subset_source c hc hy)]
  rw [interior_torusCircles] at hsub
  exact hsub (mem_image_of_mem _ hp)

end FloerAnalysis.Stab
