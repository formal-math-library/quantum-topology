/-
Diagrams with tubes at basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.INV.NiceStabilisation
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeDomain

/-!
# Tubes at basepoints

When the surface of a diagram gets tubes whose feet are basepoints, the circles stay, and so do the
regions without a basepoint.  Hence a nice diagram stays nice.

## Main definitions

* `ComparisonTheorems.HatHomology.IsTubeSum F`: the map `F` carries the circles of a diagram to those of
  the diagram with tubes.

## Main results

* `ComparisonTheorems.HatHomology.exists_component_eq_of_isTube`: the components off the tube stay.
* `ComparisonTheorems.HatHomology.IsTubeSum.component_eq`: the regions without a basepoint stay.
* `ComparisonTheorems.HatHomology.IsTubeSum.isNiceForW`: the diagram stays nice.
-/

open Set Metric Function Topology Filter Manifold3
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FurtherNotions.KnotFloer

/-- A component off a closed set is carried to one by a partial homeomorphism of a compact space
whose source contains both. -/
theorem component_image_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] [TopologicalSpace Y] [T2Space Y] (f : OpenPartialHomeomorph X Y)
    {A : Set X} (hA : IsClosed A) (hAs : A ⊆ f.source) {x : X} (hx : x ∉ A)
    (hC : connectedComponentIn Aᶜ x ⊆ f.source) :
    connectedComponentIn (f '' A)ᶜ (f x) = f '' connectedComponentIn Aᶜ x := by
  set C := connectedComponentIn Aᶜ x
  have hCA : f '' C ⊆ (f '' A)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact connectedComponentIn_subset _ _ hy (f.injOn (hAs hz) (hC hy) he ▸ hz)
  refine subset_antisymm ?_ ((isPreconnected_connectedComponentIn.image f
    (f.continuousOn.mono hC)).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx)) hCA)
  have hV : IsClosed (A ∪ C) := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have hyA : y ∈ Aᶜ := fun h => hy (Or.inl h)
    refine mem_of_superset (hA.isOpen_compl.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hyA)) fun z hz hn => hn.elim (connectedComponentIn_subset _ _ hz)
        fun hzC => hy (Or.inr ?_)
    rw [show C = _ from (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hz).symm]
    exact mem_connectedComponentIn hyA
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (f.isOpen_image_of_subset_source hA.isOpen_compl.connectedComponentIn hC)
    (hV.isCompact.image_of_continuousOn
      (f.continuousOn.mono (union_subset hAs hC))).isClosed.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (image_mono subset_union_right hy)) (fun y hy => ?_)
    ⟨f x, mem_connectedComponentIn (hCA (mem_image_of_mem f (mem_connectedComponentIn hx))),
      mem_image_of_mem f (mem_connectedComponentIn hx)⟩
  by_cases hyC : y ∈ f '' C
  · exact Or.inl hyC
  · exact Or.inr fun hn => (image_union f A C ▸ hn).elim (connectedComponentIn_subset _ _ hy) hyC

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {f : OpenPartialHomeomorph S S'} {b : Bool → ℂ → S} {ν : ℝ × Circle → S'}

/-- A component of the surface with a tube that misses the tube is the image of one of the old
surface. -/
theorem exists_component_eq_of_isTube [CompactSpace S] [T2Space S] [T2Space S'] (h : IsTube f b ν)
    {A : Set S} (hA : IsClosed A) (hbA : ∀ c, b c 0 ∉ A) {y : S'} (hy : y ∉ f '' A)
    (hyν : Disjoint (connectedComponentIn (f '' A)ᶜ y) (ν '' (Ioo (-1) 1 ×ˢ univ))) :
    y ∈ f.target ∧ connectedComponentIn Aᶜ (f.symm y) ⊆ f.source ∧
      connectedComponentIn (f '' A)ᶜ y = f '' connectedComponentIn Aᶜ (f.symm y) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hyt : y ∈ f.target := by
    rw [h.target_eq]
    rintro ⟨u, rfl⟩
    exact disjoint_left.1 hyν (mem_connectedComponentIn hy) ⟨(0, u), by simp, rfl⟩
  have hAs : A ⊆ f.source := fun x hx => by
    rw [h.source_eq]
    rintro ⟨c, rfl⟩
    exact hbA c hx
  have hx : f.symm y ∉ A := fun hn => hy ⟨_, hn, f.right_inv hyt⟩
  have hC : connectedComponentIn Aᶜ (f.symm y) ⊆ f.source := by
    set C := connectedComponentIn Aᶜ (f.symm y)
    have hCo : IsOpen C := hA.isOpen_compl.connectedComponentIn
    have hCs : C \ (range fun c => b c 0) ⊆ f.source := fun x hx => h.source_eq ▸ hx.2
    have hsub : f '' (C \ range fun c => b c 0) ⊆ connectedComponentIn (f '' A)ᶜ y := by
      refine ((Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) hCo
        isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (finite_range _)).image f (f.continuousOn.mono hCs)).subset_connectedComponentIn
          ⟨f.symm y, ⟨mem_connectedComponentIn hx, h.source_eq.le (f.map_target hyt)⟩,
            f.right_inv hyt⟩ ?_
      rintro _ ⟨x, hx', rfl⟩ ⟨z, hz, he⟩
      exact connectedComponentIn_subset _ _ hx'.1 (f.injOn (hAs hz) (hCs hx') he ▸ hz)
    intro x hxC
    rw [h.source_eq]
    rintro ⟨c, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (((h.contMDiffOn_disc c).continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).eventually
        (hCo.mem_nhds hxC))
    obtain ⟨s, hs0, hs⟩ := exists_between (lt_min hε one_pos)
    have hs' : ((s : ℂ) * (1 : Circle)) ∈ ball (0 : ℂ) (min ε 1) := by
      rw [Circle.coe_one, mul_one, mem_ball_zero_iff, Complex.norm_of_nonneg hs0.le]
      exact hs
    have hsrc := h.disc_mem_source c (ball_subset_ball (min_le_right _ _) hs')
      (by simpa using hs0.ne')
    have hνs : f (b c (s * (1 : Circle))) ∈ ν '' (Ioo (-1) 1 ×ˢ univ) := by
      have hs1 : s < 1 := hs.trans_le (min_le_right _ _)
      cases c
      · exact ⟨(-s, 1), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩,
          (h.apply_disc s ⟨hs0, hs1⟩ 1).2.symm⟩
      · exact ⟨(s, 1), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩,
          (h.apply_disc s ⟨hs0, hs1⟩ 1).1.symm⟩
    exact disjoint_left.1 hyν (hsub ⟨_, ⟨hball _ (ball_subset_ball (min_le_left _ _) hs'),
      h.source_eq.le hsrc⟩, rfl⟩) hνs
  exact ⟨hyt, hC, by simpa only [f.right_inv hyt] using component_image_eq f hA hAs hx hC⟩

/-- The diagram `E` is the diagram `D` *with tubes at basepoints*: the map `F` carries the circles
of `D` to those of `E`, only basepoints of `D` are removed, and the regions without a basepoint are
the same. -/
structure IsTubeSum {D E : PointedDiagram} (F : OpenPartialHomeomorph D.Surface E.Surface) :
    Prop extends IsCarried F where
  compl_source_subset : F.sourceᶜ ⊆ range D.w
  disjoint_symm : ∀ y ∉ circleSet E.lower ∪ circleSet E.upper,
    Disjoint (connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ y) (range E.w) →
    y ∈ F.target ∧ Disjoint
      (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ (F.symm y)) (range D.w)
  disjoint : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
    Disjoint (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x) (range D.w) →
    Disjoint (connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ (F x)) (range E.w)

variable {D E : PointedDiagram} {F : OpenPartialHomeomorph D.Surface E.Surface}

/-- The region of a point without basepoints is carried to a region. -/
theorem IsTubeSum.component_eq (h : IsTubeSum F) {x : D.Surface}
    (hx : x ∉ circleSet D.lower ∪ circleSet D.upper)
    (hd : Disjoint (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x) (range D.w)) :
    closure (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x) ⊆ F.source ∧
      connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ (F x) =
        F '' connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hA : IsClosed (circleSet D.lower ∪ circleSet D.upper) :=
    (PairData.isClosed_circleSet D).1.union (PairData.isClosed_circleSet D).2
  have hcl : closure (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x) ⊆
      F.source := fun y hy => by_contra fun hyF => by
    obtain ⟨i, rfl⟩ := h.compl_source_subset hyF
    have hi : D.w i ∈ (circleSet D.lower ∪ circleSet D.upper)ᶜ := D.w_notMem i
    obtain ⟨z, hz, hzx⟩ := mem_closure_iff.1 hy _ hA.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hi)
    rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz] at hd
    exact disjoint_left.1 hd (mem_connectedComponentIn hi) (mem_range_self i)
  refine ⟨hcl, ?_⟩
  rw [h.lower.circleSet_eq, h.upper.circleSet_eq, ← image_union]
  exact component_image_eq F hA (union_subset h.lower.subset_source h.upper.subset_source) hx
    (subset_closure.trans hcl)

/-- **Tubes at basepoints keep a diagram nice.** -/
theorem IsTubeSum.isNiceForW (h : IsTubeSum F) (hD : IsNiceForW D) : IsNiceForW E := by
  intro y hy hd
  rw [← compl_eq_univ_sdiff] at hd ⊢
  obtain ⟨hyt, hd'⟩ := h.disjoint_symm y hy.2 hd
  obtain ⟨x, hxs, rfl⟩ : ∃ x ∈ F.source, F x = y := ⟨_, F.map_target hyt, F.right_inv hyt⟩
  rw [F.left_inv hxs] at hd'
  have hx : x ∉ circleSet D.lower ∪ circleSet D.upper := fun hn => hy.2
    (hn.imp (h.lower.mem_iff hxs).1 (h.upper.mem_iff hxs).1)
  obtain ⟨hcl, he⟩ := h.component_eq hx hd'
  have hg : IsOpenEmbedding (Subtype.val : F.source → D.Surface) :=
    F.open_source.isOpenEmbedding_subtypeVal
  have hg' : IsOpenEmbedding (F.source.domRestrict F) := F.isOpenEmbedding_restrict
  set R := connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x with hR
  have hcl' : closure (F '' R) ⊆ range (F.source.domRestrict F) := by
    refine (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact
      |>.image_of_continuousOn (F.continuousOn.mono hcl)).isClosed).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hcl hz⟩, rfl⟩
  have hxR : x ∈ R := mem_connectedComponentIn hx
  have key : ∀ n, IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) n R →
      IsPolygonRegion univ (circleSet E.lower) (circleSet E.upper) n (F '' R) := fun n hn => by
    rw [INV.isPolygonRegion_preimage_iff hg (x := ⟨x, hxs⟩) (by rw [hR, compl_eq_univ_sdiff]) hxR
      (by rwa [Subtype.range_coe]) fun _ => D.exists_isCrossingChart] at hn
    rw [INV.isPolygonRegion_preimage_iff hg' (x := ⟨x, hxs⟩)
      (by rw [← he, compl_eq_univ_sdiff]; rfl) (mem_image_of_mem F hxR) hcl'
      fun _ => E.exists_isCrossingChart]
    rw [show F.source.domRestrict F ⁻¹' circleSet E.lower = Subtype.val ⁻¹' circleSet D.lower from
        ext fun z => (h.lower.mem_iff z.2).symm,
      show F.source.domRestrict F ⁻¹' circleSet E.upper = Subtype.val ⁻¹' circleSet D.upper from
        ext fun z => (h.upper.mem_iff z.2).symm,
      show F.source.domRestrict F ⁻¹' (F '' R) = Subtype.val ⁻¹' R from
        ext fun z => F.injOn.mem_image_iff (subset_closure.trans hcl) z.2]
    exact hn
  have hDx := hD x ⟨mem_univ _, hx⟩
  rw [← compl_eq_univ_sdiff] at hDx
  exact he ▸ (hDx hd').imp (key 2) (key 4)

end ComparisonTheorems.HatHomology
