import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SliceCharts

variable {H M D : Type*} [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace D]
  [DiscreteTopology D]

/-- The chart `e` of `M` on the slice `M × {d}`. -/
def sliceChart (e : OpenPartialHomeomorph M H) (d : D) : OpenPartialHomeomorph (M × D) H where
  toFun p := e p.1
  invFun y := (e.symm y, d)
  source := e.source ×ˢ {d}
  target := e.target
  map_source' _ hp := e.map_source hp.1
  map_target' _ hy := ⟨e.map_target hy, rfl⟩
  left_inv' _ hp := Prod.ext (e.left_inv hp.1) hp.2.symm
  right_inv' _ hy := e.right_inv hy
  open_source := e.open_source.prod (isOpen_discrete _)
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn.comp continuous_fst.continuousOn fun _ hp => hp.1
  continuousOn_invFun := e.continuousOn_symm.prodMk continuousOn_const

/-- `M × D` is charted over `H` by the slices of the charts of `M`; the chart at `(x, d)` is the
slice at `d` of the chart of `M` at `x`. -/
@[instance_reducible]
def sliceChartedSpace [ChartedSpace H M] : ChartedSpace H (M × D) where
  atlas := {f | ∃ e ∈ atlas H M, ∃ d : D, f = sliceChart e d}
  chartAt p := sliceChart (chartAt H p.1) p.2
  mem_chart_source p := ⟨mem_chart_source H p.1, rfl⟩
  chart_mem_atlas p := ⟨_, chart_mem_atlas H p.1, p.2, rfl⟩

/-- The slice chart applied: `e` on the first coordinate. -/
@[simp] theorem sliceChart_apply (e : OpenPartialHomeomorph M H) (d : D) (p : M × D) :
    sliceChart e d p = e p.1 := rfl

/-- The inverse of a slice chart: back onto the slice `M × {d}`. -/
@[simp] theorem sliceChart_symm_apply (e : OpenPartialHomeomorph M H) (d : D) (y : H) :
    (sliceChart e d).symm y = (e.symm y, d) := rfl

/-- The source of a slice chart. -/
@[simp] theorem sliceChart_source (e : OpenPartialHomeomorph M H) (d : D) :
    (sliceChart e d).source = e.source ×ˢ {d} := rfl

/-- The target of a slice chart. -/
@[simp] theorem sliceChart_target (e : OpenPartialHomeomorph M H) (d : D) :
    (sliceChart e d).target = e.target := rfl

/-- Two slice charts on the same slice change coordinates exactly as the charts of `M` do. -/
theorem sliceChart_symm_trans_source_same (e e' : OpenPartialHomeomorph M H) (d : D) :
    ((sliceChart e d).symm ≫ₕ sliceChart e' d).source = (e.symm ≫ₕ e').source := by
  ext y
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    sliceChart_target, mem_inter_iff, mem_preimage, sliceChart_symm_apply, sliceChart_source,
    mem_prod, mem_singleton_iff, and_true]

/-- Slice charts on two different slices do not overlap. -/
theorem sliceChart_symm_trans_source_ne (e e' : OpenPartialHomeomorph M H) {d d' : D}
    (h : d ≠ d') : ((sliceChart e d).symm ≫ₕ sliceChart e' d').source = ∅ := by
  ext y
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    sliceChart_target, mem_inter_iff, mem_preimage, sliceChart_symm_apply, sliceChart_source,
    mem_prod, mem_singleton_iff, h, and_false, mem_empty_iff_false]

/-- The slice charts are compatible for every structure groupoid that `M`'s charts are. -/
theorem hasGroupoid_slice [ChartedSpace H M] (G : StructureGroupoid H) [HasGroupoid M G] :
    @HasGroupoid H _ (M × D) _ sliceChartedSpace G := by
  let _ : ChartedSpace H (M × D) := sliceChartedSpace
  refine ⟨?_⟩
  rintro _ _ ⟨e, he, d, rfl⟩ ⟨e', he', d', rfl⟩
  by_cases hd : d = d'
  · subst hd
    exact G.mem_of_eqOnSource (G.compatible he he')
      ⟨sliceChart_symm_trans_source_same e e' d, fun y _ => rfl⟩
  · have hs := sliceChart_symm_trans_source_ne e e' hd
    exact G.locality fun x hx => by rw [hs] at hx; exact hx.elim

/-- `M × D` with the slice charts is a `C^n` manifold over the model of `M`. -/
theorem isManifold_slice [ChartedSpace H M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (I : ModelWithCorners ℝ E H) (n : WithTop ℕ∞) [IsManifold I n M] :
    @IsManifold ℝ _ E _ _ H _ I n (M × D) _ sliceChartedSpace :=
  @IsManifold.mk' ℝ _ E _ _ H _ I n (M × D) _ sliceChartedSpace
    (hasGroupoid_slice (D := D) (contDiffGroupoid n I))

section Smooth

variable [ChartedSpace H M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (I : ModelWithCorners ℝ E H) (n : WithTop ℕ∞) [IsManifold I n M]

/-- The slice `x ↦ (x, d)` is `C^n`. -/
theorem contMDiff_sliceIncl (d : D) :
    @ContMDiff ℝ _ E _ _ H _ I M _ _ E _ _ H _ I (M × D) _ sliceChartedSpace n
      (fun x : M => (x, d)) := by
  let _ : ChartedSpace H (M × D) := sliceChartedSpace
  have : IsManifold I n (M × D) := isManifold_slice (M := M) (D := D) I n
  rw [contMDiff_iff]
  refine ⟨continuous_id.prodMk continuous_const, fun x y => ?_⟩
  have h := (contMDiff_iff.1 (contMDiff_id (I := I) (n := n) (M := M))).2 x y.1
  by_cases hd : d = y.2
  · subst hd
    refine h.mono fun z hz => ⟨hz.1, ?_⟩
    have h2 := hz.2
    simp only [mem_preimage, extChartAt_source] at h2 ⊢
    exact h2.1
  · intro z hz
    have h2 := hz.2
    simp only [mem_preimage, extChartAt_source] at h2
    exact absurd h2.2 hd

/-- The projection `(x, d) ↦ x` is `C^n`: in slice charts it is the identity of `M`'s charts. -/
theorem contMDiff_sliceFst :
    @ContMDiff ℝ _ E _ _ H _ I (M × D) _ sliceChartedSpace E _ _ H _ I M _ _ n
      (Prod.fst : M × D → M) := by
  let _ : ChartedSpace H (M × D) := sliceChartedSpace
  have : IsManifold I n (M × D) := isManifold_slice (M := M) (D := D) I n
  rw [contMDiff_iff]
  exact ⟨continuous_fst, fun x y =>
    (contMDiff_iff.1 (contMDiff_id (I := I) (n := n) (M := M))).2 x.1 y⟩

/-- In slice charts `(x, d) ↦ x` has derivative the identity of `E`: written in the charts it is
the identity of `M` written in the charts. -/
theorem hasMFDerivAt_sliceFst (p : M × D) :
    @HasMFDerivAt ℝ _ E _ _ H _ I (M × D) _ sliceChartedSpace E _ _ H _ I M _ _
      (Prod.fst : M × D → M) p (ContinuousLinearMap.id ℝ E) :=
  ⟨continuous_fst.continuousAt, (hasMFDerivAt_id (I := I) p.1).2⟩

/-- In slice charts the derivative of `(x, d) ↦ x` is the identity of `E`. -/
theorem mfderiv_sliceFst (p : M × D) :
    @mfderiv ℝ _ E _ _ H _ I (M × D) _ sliceChartedSpace E _ _ H _ I M _ _
      (Prod.fst : M × D → M) p = ContinuousLinearMap.id ℝ E :=
  @HasMFDerivAt.mfderiv ℝ _ E _ _ H _ I (M × D) _ sliceChartedSpace E _ _ H _ I M _ _ _ _ _
    (hasMFDerivAt_sliceFst (D := D) I p)

end Smooth

end SliceCharts
