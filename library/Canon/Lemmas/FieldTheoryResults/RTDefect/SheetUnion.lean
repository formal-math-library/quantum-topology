/-
The disjoint union of a family of manifolds over one model.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Disjoint unions of families of manifolds with boundary

Mathlib forms the disjoint union of two manifolds over one model space.  For a family the charts
of the members, read in the disjoint union, form an atlas in the same way, so sheets with
boundary form one surface with boundary.

## Main definitions and results

* `FieldTheoryResults.RTDefect.sigmaChartedSpace`: the atlas.
* `FieldTheoryResults.RTDefect.isManifold_sigmaChartedSpace`,
  `FieldTheoryResults.RTDefect.isLocalDiffeomorph_sigmaMk`: it is a manifold, the members being open in it.
-/

open Set Function Topology OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {ι : Type*} {H : Type*} [TopologicalSpace H] (M : ι → Type*)
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]

/-- The charts of the members of a family, read in the disjoint union. -/
@[instance_reducible]
def sigmaChartedSpace : ChartedSpace H (Σ i, M i) where
  atlas := ⋃ i, {c | ∃ (_ : Nonempty H), ∃ f ∈ atlas H (M i),
    c = f.lift_openEmbedding (X' := Σ i, M i) IsOpenEmbedding.sigmaMk}
  chartAt p :=
    have : Nonempty H := ⟨chartAt H p.2 p.2⟩
    (chartAt H p.2).lift_openEmbedding IsOpenEmbedding.sigmaMk
  mem_chart_source p := ⟨p.2, mem_chart_source H p.2, rfl⟩
  chart_mem_atlas p := mem_iUnion.2
    ⟨p.1, ⟨chartAt H p.2 p.2⟩, chartAt H p.2, chart_mem_atlas H p.2, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ E H)
  {n : WithTop ℕ∞}

/-- The disjoint union is a manifold. -/
theorem isManifold_sigmaChartedSpace [∀ i, IsManifold I n (M i)] :
    @IsManifold ℝ _ E _ _ H _ I n (Σ i, M i) _ (sigmaChartedSpace M) := by
  let _ := sigmaChartedSpace (H := H) M
  refine { compatible := ?_ }
  intro c c' hc hc'
  obtain ⟨i, hH, f, hf, rfl⟩ := mem_iUnion.1 hc
  obtain ⟨j, -, f', hf', rfl⟩ := mem_iUnion.1 hc'
  rcases eq_or_ne i j with rfl | hij
  · rw [f.lift_openEmbedding_trans f' IsOpenEmbedding.sigmaMk]
    exact HasGroupoid.compatible hf hf'
  · refine ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨y, -, hy⟩ := hx.2
    exact hij (congrArg Sigma.fst hy).symm

/-- A member is open in the disjoint union, with its smooth structure. -/
theorem isLocalDiffeomorph_sigmaMk [∀ i, IsManifold I n (M i)] (i : ι) :
    @IsLocalDiffeomorph ℝ _ E _ _ E _ _ H _ H _ I I (M i) _ _ (Σ i, M i) _
      (sigmaChartedSpace M) n (Sigma.mk i) := by
  let _ := sigmaChartedSpace (H := H) M
  have := isManifold_sigmaChartedSpace M I (n := n)
  intro x
  have : Nonempty H := ⟨chartAt H x x⟩
  set c := chartAt H x
  set d : OpenPartialHomeomorph (Σ i, M i) H := c.lift_openEmbedding IsOpenEmbedding.sigmaMk
  have hd : d ∈ IsManifold.maximalAtlas I n (Σ i, M i) :=
    IsManifold.subset_maximalAtlas (mem_iUnion.2 ⟨i, inferInstance, c, chart_mem_atlas H x, rfl⟩)
  have hc : c ∈ IsManifold.maximalAtlas I n (M i) := IsManifold.chart_mem_maximalAtlas x
  refine ⟨{ toPartialEquiv := (c.trans d.symm).toPartialEquiv
            open_source := (c.trans d.symm).open_source
            open_target := (c.trans d.symm).open_target
            contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hd).comp
              ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
              fun y hy => hy.2
            contMDiffOn_invFun := (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
              ((contMDiffOn_of_mem_maximalAtlas hd).mono inter_subset_left)
              fun y hy => hy.2 },
    ⟨mem_chart_source H x, c.map_source (mem_chart_source H x)⟩, fun y hy => ?_⟩
  exact congrArg (Sigma.mk i) (c.left_inv hy.1).symm

end FieldTheoryResults.RTDefect

end
