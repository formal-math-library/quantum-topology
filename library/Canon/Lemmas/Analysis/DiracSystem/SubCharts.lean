/-
Metric bundles over refined charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.Sections
import Canon.Lemmas.Manifold.RefinedCharts

/-!
# Metric bundles over refined charts

The coordinates of a bundle over the preferred charts of `M` restrict to the refined charts, and
the smooth sections stay the same.

## Main results

* `DiracSystem.SectionCharts.refine`: the bundle over the refined charts.
* `DiracSystem.SectionCharts.mem_sections_refine`: its sections.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (X : SectionCharts I M W F)

/-- The bundle over the refined charts. -/
def refine (U : ∀ x : M, TopologicalSpace.OpenNhdsOf x) :
    SectionCharts I (Manifold.Refined H M U) (fun x => W (Manifold.Refined.toBase x)) F where
  fibre x := X.fibre (Manifold.Refined.toBase x)
  coord c x := X.coord (Manifold.Refined.toBase c) (Manifold.Refined.toBase x)
  vector c x := X.vector (Manifold.Refined.toBase c) (Manifold.Refined.toBase x)
  vector_mem c x hx := X.vector_mem _ _ ((Manifold.Refined.extChartAt_source c).subset hx).1
  coord_vector c x hx := X.coord_vector _ _ ((Manifold.Refined.extChartAt_source c).subset hx).1
  vector_coord c x hx := X.vector_coord _ _ ((Manifold.Refined.extChartAt_source c).subset hx).1
  inner_coord c d x hc hd := X.inner_coord _ _ _ ((Manifold.Refined.extChartAt_source c).subset hc).1
    ((Manifold.Refined.extChartAt_source d).subset hd).1
  contDiffOn_transition c d f O hO hOd hf := by
    have h := X.contDiffOn_transition (Manifold.Refined.toBase c) (Manifold.Refined.toBase d) f O
      (hO.trans (Manifold.Refined.extChartAt_target_subset c))
      (fun y hy => by
        rw [← Manifold.Refined.toBase_extChartAt_symm]
        exact ((Manifold.Refined.extChartAt_source d).subset (hOd y hy)).1) hf
    simp only [← Manifold.Refined.toBase_extChartAt_symm] at h
    exact h
  density x := X.density (Manifold.Refined.toBase x)
  contDiffOn_density c := by
    simp only [Manifold.Refined.chartJac_eq, Manifold.Refined.toBase_extChartAt_symm]
    exact (X.contDiffOn_density _).mono (Manifold.Refined.extChartAt_target_subset c)
  density_pos c x hx := by
    rw [Manifold.Refined.chartJac_eq]
    exact X.density_pos _ _ ((Manifold.Refined.extChartAt_source c).subset hx).1

/-- The reading in a refined chart is the reading in the chart. -/
theorem reading_refine (U : ∀ x : M, TopologicalSpace.OpenNhdsOf x) (c : Manifold.Refined H M U)
    (p : ∀ x, W x) (y : E) :
    (X.refine U).reading c (fun x => p (Manifold.Refined.toBase x)) y =
      X.reading (Manifold.Refined.toBase c) p y :=
  rfl

/-- Refining the charts does not change the smooth sections. -/
theorem mem_sections_refine [I.Boundaryless] (U : ∀ x : M, TopologicalSpace.OpenNhdsOf x)
    (p : ∀ x, W x) :
    (fun x => p (Manifold.Refined.toBase x)) ∈ (X.refine U).sections ↔ p ∈ X.sections := by
  constructor
  · intro h
    refine ⟨fun x => h.1 x, fun c y hy => ContDiffAt.contDiffWithinAt ?_⟩
    set x : Manifold.Refined H M U := Manifold.Refined.toBase.symm ((extChartAt I c).symm y)
      with hx
    set φ := extChartAt I (Manifold.Refined.toBase x)
    set O := (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (extChartAt I x).source with hO
    have hOo : IsOpen O := (continuousOn_extChartAt_symm (I := I) c).isOpen_inter_preimage
      (isOpen_extChartAt_target c) (isOpen_extChartAt_source (I := I) x)
    have hyO : y ∈ O := ⟨hy, mem_extChartAt_source x⟩
    have hg : ContDiffOn ℝ ∞ (fun z => φ ((extChartAt I c).symm z)) O :=
      (contDiffOn_ext_coord_change (I := I) (n := ∞) (Manifold.Refined.toBase x) c).mono
        fun z hz => ⟨hz.1, ((Manifold.Refined.extChartAt_source x).subset hz.2).1⟩
    have hmaps : MapsTo (fun z => φ ((extChartAt I c).symm z)) O (extChartAt I x).target :=
      fun z hz => (extChartAt I x).map_source hz.2
    have hr := X.contDiffOn_transition c (Manifold.Refined.toBase x) _ O inter_subset_left
      (fun z hz => ((Manifold.Refined.extChartAt_source x).subset hz.2).1)
      (((h.2 x).comp hg hmaps))
    refine ((hr.contDiffAt (hOo.mem_nhds hyO)).congr_of_eventuallyEq ?_)
    filter_upwards [hOo.mem_nhds hyO] with z hz
    have hsrc := ((Manifold.Refined.extChartAt_source x).subset hz.2).1
    show X.coord c _ _ = X.coord c _ (X.vector _ _ (X.coord _ (φ.symm (φ _)) (p (φ.symm (φ _)))))
    rw [φ.left_inv hsrc, X.vector_coord _ _ hsrc (p _)
      (h.1 (Manifold.Refined.toBase.symm ((extChartAt I c).symm z)))]
  · intro h
    exact ⟨fun x => h.1 _, fun c => (h.2 _).mono (Manifold.Refined.extChartAt_target_subset c)⟩

end DiracSystem.SectionCharts
