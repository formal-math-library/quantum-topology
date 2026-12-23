/-
Opening the corners of a compact surface with corners.
-/
import Canon.Lemmas.Links3.Manifold.QuarterPlane
import Canon.Lemmas.Manifold.CornerIndex
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Opened corners

A compact surface with corners has finitely many corners.  A chart at a corner, followed by the map
that doubles the angles of the quarter plane, takes the corner to a point of the edge of the half
plane.  These charts make the space a smooth surface with boundary.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isManifold_halfSpace`: the smooth surface with boundary.
-/

open Set Filter Topology Published3
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- A charted space is a manifold when its changes of charts, as maps of the model space, are
smooth. -/
theorem isManifold_of_contMDiffOn {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (h : ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M,
      ContMDiffOn I I ∞ (e.symm.trans e') (e.symm.trans e').source) : IsManifold I ∞ M := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rw [← contMDiffOn_iff_contDiffOn]
  exact (ModelWithCorners.contMDiff (I := I) (n := ∞)).comp_contMDiffOn ((h e he e' he').comp
    ((ModelWithCorners.contMDiffOn_symm (I := I)).mono inter_subset_right) fun y hy => hy.1)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant 2) X]
  [IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ X]

/-- A corner is a corner in every chart. -/
theorem chartAt_eq_zero_iff {x y : X} (h : y ∈ (chartAt (EuclideanQuadrant 2) x).source) :
    chartAt (EuclideanQuadrant 2) x y = 0 ↔ chartAt (EuclideanQuadrant 2) y y = 0 := by
  have key : ∀ z : EuclideanQuadrant 2,
      (Finset.univ.filter fun i : Fin 2 => z.1 i = 0).card = 2 ↔ z = 0 := fun z => by
    constructor
    · intro h
      have h1 := (Finset.card_eq_iff_eq_univ _).1 (h.trans (Fintype.card_fin 2).symm)
      ext i
      exact (Finset.mem_filter.1 (h1.ge (Finset.mem_univ i))).2
    · rintro rfl
      exact (congrArg Finset.card (Finset.filter_true_of_mem fun i _ => rfl)).trans
        (Finset.card_fin 2)
  have h1 := OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas (n := ∞) (by simp)
    (IsManifold.chart_mem_maximalAtlas (I := modelWithCornersEuclideanQuadrant 2) (n := ∞) x)
    (IsManifold.chart_mem_maximalAtlas (I := modelWithCornersEuclideanQuadrant 2) (n := ∞) y) h
    (mem_chart_source _ y)
  rw [← key, ← key]
  exact ⟨fun h2 => h1.symm.trans h2, fun h2 => h1.trans h2⟩

/-- A compact surface with corners has finitely many corners. -/
theorem finite_corners [CompactSpace X] :
    {x : X | chartAt (EuclideanQuadrant 2) x x = 0}.Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (chartAt (EuclideanQuadrant 2) x).source) (fun x => (chartAt _ x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  refine (t.finite_toSet.image fun x => (chartAt (EuclideanQuadrant 2) x).symm 0).subset ?_
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨x, hx, (congrArg _ ((chartAt_eq_zero_iff hyx).2 hy).symm).trans
    ((chartAt _ x).left_inv hyx)⟩

/-- **Opening the corners.**  A compact surface with corners has the structure of a smooth surface
with boundary. -/
theorem exists_isManifold_halfSpace [T1Space X] [CompactSpace X] :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) X, IsManifold (𝓡∂ 2) ∞ X := by
  set Z := {x : X | chartAt (EuclideanQuadrant 2) x x = 0}
  have hfin : Z.Finite := finite_corners
  let c : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2) := fun x =>
    ((chartAt (EuclideanQuadrant 2) x).restrOpen (Z \ {x})ᶜ
      (hfin.subset sdiff_subset).isClosed.isOpen_compl).trans
        QuarterPlane.square.toOpenPartialHomeomorph
  have hsrc : ∀ x y, y ∈ (c x).source ↔
      y ∈ (chartAt (EuclideanQuadrant 2) x).source ∧ (y ∈ Z → y = x) := fun x y => by
    simp [c]
  have hdiff : ∀ x y, y ∈ (c x).source → y ∉ Z →
      IsLocalDiffeomorphAt (modelWithCornersEuclideanQuadrant 2) (𝓡∂ 2) ∞ (c x) y := by
    intro x y hy hyZ
    have h1 := ((hsrc x y).1 hy).1
    have h2 : IsLocalDiffeomorphAt (modelWithCornersEuclideanQuadrant 2)
        (modelWithCornersEuclideanQuadrant 2) ∞ (chartAt (EuclideanQuadrant 2) x) y :=
      ⟨{ (chartAt (EuclideanQuadrant 2) x).toPartialEquiv with
          open_source := (chartAt (EuclideanQuadrant 2) x).open_source
          open_target := (chartAt (EuclideanQuadrant 2) x).open_target
          contMDiffOn_toFun := contMDiffOn_chart
          contMDiffOn_invFun := contMDiffOn_chart_symm }, h1, fun _ _ => rfl⟩
    exact h2.comp (K := 𝓡∂ 2) (P := EuclideanHalfSpace 2)
      (QuarterPlane.isLocalDiffeomorphAt_square fun h => hyZ ((chartAt_eq_zero_iff h1).1 h))
  let _ : ChartedSpace (EuclideanHalfSpace 2) X :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => (hsrc x x).2 ⟨mem_chart_source _ x, fun _ => rfl⟩
      chart_mem_atlas := mem_range_self }
  refine ⟨inferInstance, isManifold_of_contMDiffOn ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  obtain ⟨hy1, hy2⟩ := hy
  have hz := (c x).map_target hy1
  by_cases hyZ : (c x).symm y ∈ Z
  · -- a corner lies in one chart alone
    obtain rfl : x = x' := (((hsrc _ _).1 hz).2 hyZ).symm.trans (((hsrc _ _).1 hy2).2 hyZ)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_target.mem_nhds hy1] with w hw
    exact (c x).right_inv hw
  · have h1 := hdiff x _ hz hyZ
    have h2 := hdiff x' _ hy2 hyZ
    rw [← (c x).right_inv hy1]
    refine h1.contMDiffAt_comp_iff.1 (h2.contMDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [(c x).open_source.mem_nhds hz] with w hw
    exact congrArg (c x') ((c x).left_inv hw)

end ComparisonTheorems.WehrliEmbedded
