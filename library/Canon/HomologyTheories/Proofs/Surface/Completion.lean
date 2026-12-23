/-
Filling the ends of a surface of finite type.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EndPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# The completion of a surface at its ends

Let a space `X` have end charts `e j` (`Surface.IsEndCharts`).  Adjoining one point for each
end, with the punctured discs of its chart as punctured neighbourhoods, gives a compact space
`EndCompletion e` in which `X` is the complement of the finitely many new points.  If `X` is a
connected surface, so is the completion.

## Main definitions

* `HomologyTheories.EndCompletion e`: the completion.
* `HomologyTheories.EndCompletion.inclusion`, `HomologyTheories.EndCompletion.endMap`: the
  inclusion of `X` and the filled chart of an end.

## Main results

* `HomologyTheories.exists_completion`: a connected surface with finitely many end charts is a
  closed connected surface less finitely many points.
-/

noncomputable section

universe u

open Set Function Filter Topology Metric

namespace HomologyTheories

/-- The completion of `X` at the ends with charts `e`: the points of `X` and one point for each
end.  It is a copy of `X ⊕ ι` with another topology. -/
def EndCompletion {X : Type*} [TopologicalSpace X] {ι : Type*}
    (_e : ι → OpenPartialHomeomorph ℂ X) : Type _ :=
  X ⊕ ι

namespace EndCompletion

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {e : ι → OpenPartialHomeomorph ℂ X}

/-- The inclusion of `X` in its completion. -/
def inclusion (e : ι → OpenPartialHomeomorph ℂ X) : X → EndCompletion e := Sum.inl

/-- The point that is adjoined at an end. -/
def point (e : ι → OpenPartialHomeomorph ℂ X) : ι → EndCompletion e := Sum.inr

/-- Every point of the completion is a point of `X` or one of the adjoined points. -/
theorem cases (y : EndCompletion e) :
    (∃ x, y = inclusion e x) ∨ ∃ j, y = point e j := by
  rcases y with x | j
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨j, rfl⟩]

/-- A set is open when it is open in `X` and contains a punctured disc of the chart of each
end whose point it contains. -/
instance : TopologicalSpace (EndCompletion e) where
  IsOpen U := IsOpen (inclusion e ⁻¹' U) ∧
    ∀ j, point e j ∈ U → ∀ᶠ z in 𝓝[≠] (0 : ℂ), inclusion e (e j z) ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => Eventually.of_forall fun _ => mem_univ _⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1, fun j hj => (hU.2 j hj.1).and (hV.2 j hj.2)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · obtain ⟨U, hU, hjU⟩ := hj
      exact ((hS U hU).2 j hjU).mono fun z hz => ⟨U, hU, hz⟩

/-- The open sets of the completion. -/
theorem isOpen_iff {U : Set (EndCompletion e)} :
    IsOpen U ↔ IsOpen (inclusion e ⁻¹' U) ∧
      ∀ j, point e j ∈ U → ∀ᶠ z in 𝓝[≠] (0 : ℂ), inclusion e (e j z) ∈ U :=
  Iff.rfl

/-- The inclusion in the completion is an open embedding. -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding (inclusion e) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ Sum.inl_injective ?_
  · exact continuous_def.2 fun U hU => (isOpen_iff.1 hU).1
  · intro V hV
    refine isOpen_iff.2 ⟨?_, fun j ⟨x, _, hx⟩ => absurd hx Sum.inl_ne_inr⟩
    have hinj : Injective (inclusion e) := Sum.inl_injective
    rwa [preimage_image_eq V hinj]

open scoped Classical in
/-- The chart of an end, with its puncture filled by the point of the end. -/
def endMap (e : ι → OpenPartialHomeomorph ℂ X) (j : ι) (z : ℂ) : EndCompletion e :=
  if z = 0 then point e j else inclusion e (e j z)

/-- The filled chart of an end sends zero to the point of the end. -/
theorem endMap_zero (j : ι) : endMap e j 0 = point e j := by
  simp [endMap]

/-- Away from zero the filled chart of an end is the chart. -/
theorem endMap_of_ne (j : ι) {z : ℂ} (hz : z ≠ 0) : endMap e j z = inclusion e (e j z) := by
  simp [endMap, hz]

/-- Points with equal images under filled charts are equal, and so are the charts. -/
theorem eq_of_endMap_eq (he : Surface.IsEndCharts e) {i j : ι} {z w : ℂ}
    (h : endMap e i z = endMap e j w) : i = j ∧ z = w := by
  by_cases hz : z = 0 <;> by_cases hw : w = 0
  · subst hz hw
    rw [endMap_zero, endMap_zero] at h
    exact ⟨Sum.inr_injective h, rfl⟩
  · subst hz
    rw [endMap_zero, endMap_of_ne j hw] at h
    exact absurd h Sum.inr_ne_inl
  · subst hw
    rw [endMap_zero, endMap_of_ne i hz] at h
    exact absurd h Sum.inl_ne_inr
  · rw [endMap_of_ne i hz, endMap_of_ne j hw] at h
    exact he.eq_of_apply_eq hz hw (Sum.inl_injective h)

/-- The filled chart of an end is an open embedding of the plane. -/
theorem isOpenEmbedding_endMap (he : Surface.IsEndCharts e) (j : ι) :
    IsOpenEmbedding (endMap e j) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_
    (fun z w h => (eq_of_endMap_eq he h).2) ?_
  · refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun z hz => ?_
    by_cases hz0 : z = 0
    · subst hz0
      rw [mem_preimage, endMap_zero] at hz
      filter_upwards [eventually_nhdsWithin_iff.1 ((isOpen_iff.1 hU).2 j hz)] with w hw
      by_cases hw0 : w = 0
      · rwa [mem_preimage, hw0, endMap_zero]
      · rw [mem_preimage, endMap_of_ne j hw0]
        exact hw hw0
    · rw [mem_preimage, endMap_of_ne j hz0] at hz
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0,
        ((e j).continuousAt (he.mem_source hz0)).preimage_mem_nhds
          ((isOpen_iff.1 hU).1.mem_nhds hz)] with w hw0 hw
      rw [mem_preimage, endMap_of_ne j hw0]
      exact hw
  · intro W hW
    refine isOpen_iff.2 ⟨?_, fun k hk => ?_⟩
    · have h : inclusion e ⁻¹' (endMap e j '' W) = e j '' (W \ {0}) := by
        ext x
        constructor
        · rintro ⟨w, hw, hwx⟩
          by_cases hw0 : w = 0
          · rw [hw0, endMap_zero] at hwx
            exact absurd hwx Sum.inr_ne_inl
          · rw [endMap_of_ne j hw0] at hwx
            exact ⟨w, ⟨hw, hw0⟩, Sum.inl_injective hwx⟩
        · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
          exact ⟨w, hw, endMap_of_ne j hw0⟩
      rw [h]
      exact (e j).isOpen_image_of_subset_source (hW.sdiff isClosed_singleton)
        fun w hw => he.mem_source hw.2
    · obtain ⟨w, hw, hwk⟩ := hk
      obtain ⟨rfl, rfl⟩ := eq_of_endMap_eq he (hwk.trans (endMap_zero k).symm)
      filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hw), self_mem_nhdsWithin] with z hz hz0
      exact ⟨z, hz, endMap_of_ne _ hz0⟩

/-- The completion of a locally compact Hausdorff space is Hausdorff. -/
theorem t2Space [T2Space X] [LocallyCompactSpace X] (he : Surface.IsEndCharts e) :
    T2Space (EndCompletion e) := by
  have hinl : ∀ (x : X) (j : ι), ∃ U V : Set (EndCompletion e), IsOpen U ∧ IsOpen V ∧
      inclusion e x ∈ U ∧ point e j ∈ V ∧ Disjoint U V := by
    intro x j
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨r, hr, hdisj⟩ := he.exists_disjoint K hK
    refine ⟨inclusion e '' interior K, endMap e j '' ball 0 r,
      isOpenEmbedding_inclusion.isOpenMap _ isOpen_interior,
      (isOpenEmbedding_endMap he j).isOpenMap _ isOpen_ball,
      ⟨x, mem_interior_iff_mem_nhds.2 hKx, rfl⟩, ⟨0, mem_ball_self hr, endMap_zero j⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩
    by_cases hw0 : w = 0
    · rw [hw0, endMap_zero] at hwy
      exact absurd hwy Sum.inr_ne_inl
    · rw [endMap_of_ne j hw0] at hwy
      exact (hdisj j).le_bot
        ⟨interior_subset hy, w, ⟨hw, hw0⟩, Sum.inl_injective hwy⟩
  refine ⟨fun y y' hne => ?_⟩
  rcases cases y with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases cases y' with ⟨x', rfl⟩ | ⟨k, rfl⟩
  · have hxx' : x ≠ x' := fun h => hne (congrArg _ h)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hxx'
    exact ⟨_, _, isOpenEmbedding_inclusion.isOpenMap U hU,
      isOpenEmbedding_inclusion.isOpenMap V hV, mem_image_of_mem _ hxU, mem_image_of_mem _ hxV,
      disjoint_image_of_injective Sum.inl_injective hUV⟩
  · exact hinl x k
  · obtain ⟨U, V, hU, hV, hxU, hjV, hUV⟩ := hinl x' i
    exact ⟨V, U, hV, hU, hjV, hxU, hUV.symm⟩
  · refine ⟨range (endMap e i), range (endMap e k), (isOpenEmbedding_endMap he i).isOpen_range,
      (isOpenEmbedding_endMap he k).isOpen_range, ⟨0, endMap_zero i⟩, ⟨0, endMap_zero k⟩,
      ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hne (congrArg _ (eq_of_endMap_eq he hw).1.symm)

/-- The completion at finitely many ends is compact. -/
theorem compactSpace [Finite ι] (he : Surface.IsEndCharts e) :
    CompactSpace (EndCompletion e) := by
  have hcompl := (he.isCompact_compl 1 one_pos).image
    (isOpenEmbedding_inclusion (e := e)).continuous
  have hdiscs : IsCompact (⋃ j, endMap e j '' closedBall 0 1) := isCompact_iUnion fun j =>
    (isCompact_closedBall (0 : ℂ) 1).image (isOpenEmbedding_endMap he j).continuous
  refine ⟨(hcompl.union hdiscs).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
  rcases cases y with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · by_cases hx : x ∈ ⋃ j, e j '' (ball 0 1 \ {0})
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨j, z, ball_subset_closedBall hz.1, endMap_of_ne j hz.2⟩)
    · exact Or.inl (mem_image_of_mem _ hx)
  · exact Or.inr (mem_iUnion.2 ⟨j, 0, mem_closedBall_self zero_le_one, endMap_zero j⟩)

/-- The space is dense in its completion. -/
theorem denseRange_inclusion : DenseRange (inclusion e) := by
  intro y
  rcases cases y with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · exact subset_closure (mem_range_self x)
  · refine mem_closure_iff.2 fun U hU hjU => ?_
    obtain ⟨z, hz⟩ := ((isOpen_iff.1 hU).2 j hjU).exists
    exact ⟨_, hz, mem_range_self _⟩

/-- The completion of a connected space is connected. -/
theorem connectedSpace [ConnectedSpace X] : ConnectedSpace (EndCompletion e) where
  toPreconnectedSpace := denseRange_inclusion.preconnectedSpace
    isOpenEmbedding_inclusion.continuous
  toNonempty := ⟨inclusion e (Classical.arbitrary X)⟩

/-- The completion of a surface is a surface. -/
theorem hasPlaneCharts (he : Surface.IsEndCharts e) (hX : Canon.HasPlaneCharts X) :
    Canon.HasPlaneCharts (EndCompletion e) := by
  intro y
  rcases cases y with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨c, hc⟩ := hX x
    have : Nonempty X := ⟨x⟩
    set φ := (isOpenEmbedding_inclusion (e := e)).toOpenPartialHomeomorph (inclusion e)
    refine ⟨φ.symm.trans c, φ.map_source (mem_univ x), ?_⟩
    change φ.symm (φ x) ∈ c.source
    rwa [φ.left_inv (mem_univ x)]
  · refine ⟨((isOpenEmbedding_endMap he j).toOpenPartialHomeomorph (endMap e j)).symm, ?_⟩
    rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, endMap_zero j⟩

end EndCompletion

/-- **Completion.**  A connected surface with finitely many end charts is homeomorphic to a
closed connected surface less finitely many points. -/
theorem exists_completion {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [ConnectedSpace X] (hX : Canon.HasPlaneCharts X) {ι : Type} [Finite ι]
    {e : ι → OpenPartialHomeomorph ℂ X} (he : Surface.IsEndCharts e) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace ℂ Y) (P : Set Y),
      P.Finite ∧ Nonempty (X ≃ₜ ↥Pᶜ) := by
  choose c hc using EndCompletion.hasPlaneCharts he hX
  refine ⟨EndCompletion e, inferInstance, EndCompletion.t2Space he,
    EndCompletion.compactSpace he, EndCompletion.connectedSpace,
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }, range (EndCompletion.point e), finite_range _, ?_⟩
  exact ⟨EndCompletion.isOpenEmbedding_inclusion.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr compl_range_inr.symm)⟩

end HomologyTheories
