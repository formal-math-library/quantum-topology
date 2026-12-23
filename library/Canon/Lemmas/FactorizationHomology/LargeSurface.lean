/-
Disjoint unions of planes indexed by a type: surfaces whose set of points is not small.
-/
import Mathlib.Logic.Small.Defs
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Gluing
import Canon.FactorizationHomology.Surface

/-!
# Disjoint unions of planes

For a type `I` the disjoint union of the planes `{i} × ℝ²`, `i` in `I`, is an oriented
surface: each plane is open in it and is the domain of a chart, the second projection.  Its set
of points is as large as `I` is, so that a surface of a universe need not have a set of points
that is small in a lower universe.

## Main definitions

* `FactorizationHomology.Surface.copies I`: the disjoint union of `I` planes, as an oriented
  surface.

## Main results

* `FactorizationHomology.Surface.small_copies_iff`: the set of points of the disjoint union of
  `I` planes is small exactly when `I` is.
* `FactorizationHomology.Surface.exists_not_small`: some oriented surface of the universe
  `v + 1` has a set of points that is not `v`-small.
-/

universe u v

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- The set of points of the disjoint union of the planes `{i} × ℝ²`, for `i` in `I`. -/
def Copies (I : Type u) : Type u :=
  Σ _ : I, EuclideanSpace ℝ (Fin 2)

namespace Copies

variable (I : Type u)

/-- The topology of a disjoint union of planes: that of the disjoint union. -/
instance : TopologicalSpace (Copies I) :=
  inferInstanceAs (TopologicalSpace (Σ _ : I, EuclideanSpace ℝ (Fin 2)))

/-- A disjoint union of planes is a Hausdorff space. -/
instance : T2Space (Copies I) :=
  inferInstanceAs (T2Space (Σ _ : I, EuclideanSpace ℝ (Fin 2)))

/-- A disjoint union of planes is paracompact: it is a metric space, two planes being at
distance at least one. -/
instance : ParacompactSpace (Copies I) :=
  let m : MetricSpace (Σ _ : I, EuclideanSpace ℝ (Fin 2)) := Metric.Sigma.metricSpace
  @Metric.instParacompactSpace _ m.toPseudoMetricSpace.toPseudoEMetricSpace

/-- The point `x` of the plane `{i} × ℝ²`. -/
def mk (i : I) (x : EuclideanSpace ℝ (Fin 2)) : Copies I :=
  (⟨i, x⟩ : Σ _ : I, EuclideanSpace ℝ (Fin 2))

/-- The plane of a point. -/
def index (p : Copies I) : I :=
  Sigma.fst (β := fun _ : I => EuclideanSpace ℝ (Fin 2)) p

/-- The coordinates of a point in its plane. -/
def coord (p : Copies I) : EuclideanSpace ℝ (Fin 2) :=
  Sigma.snd (β := fun _ : I => EuclideanSpace ℝ (Fin 2)) p

/-- The chart of the plane `{i} × ℝ²`: the second projection. -/
def chart (i : I) : OpenPartialHomeomorph (Copies I) (EuclideanSpace ℝ (Fin 2)) where
  toFun := coord I
  invFun := mk I i
  source := index I ⁻¹' {i}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨j, x⟩ (rfl : j = i)
    rfl
  right_inv' _ _ := rfl
  open_source := isOpen_sigma_fst_preimage (σ := fun _ : I => EuclideanSpace ℝ (Fin 2)) {i}
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_sigma (σ := fun _ : I => EuclideanSpace ℝ (Fin 2))
    fun _ => continuous_id).continuousOn
  continuousOn_invFun := (continuous_sigmaMk (σ := fun _ : I => EuclideanSpace ℝ (Fin 2))
    (i := i)).continuousOn

/-- A disjoint union of planes is charted over the plane: the chart at a point is the chart of its
plane. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Copies I) where
  atlas := Set.range (chart I)
  chartAt p := chart I (index I p)
  mem_chart_source p := show index I p ∈ ({index I p} : Set I) from rfl
  chart_mem_atlas p := ⟨index I p, rfl⟩

/-- The changes of charts of a disjoint union of planes are restrictions of the identity. -/
instance : IsManifold (𝓡 2) ∞ (Copies I) := by
  refine isManifold_of_contDiffOn (𝓡 2) ∞ (Copies I) ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  refine contDiffOn_id.congr ?_
  intro x _
  rfl

/-- On a disjoint union of planes, the derivative of the change of coordinates between two
preferred charts is the identity. -/
theorem tangentCoordChange_eq (x x₀ : Copies I) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange (𝓡 2) x x₀ x v = v := by
  rw [tangentCoordChange_def]
  have h : fderivWithin ℝ (extChartAt (𝓡 2) x₀ ∘ (extChartAt (𝓡 2) x).symm) (Set.range (𝓡 2))
      (extChartAt (𝓡 2) x x) = fderivWithin ℝ id (Set.range (𝓡 2)) (extChartAt (𝓡 2) x x) := by
    refine fderivWithin_congr ?_ ?_
    · intro y _
      rfl
    · rfl
  rw [h, fderivWithin_id ((𝓡 2).uniqueDiffOn _ (by simp))]
  rfl

/-- The orientation of a disjoint union of planes that is the standard one on each plane. -/
def orientation : Manifold.Orientation (𝓡 2) (Copies I) where
  toFun _ := (Manifold.Orientation.euclidean 2).toFun 0
  locally_const x₀ := Filter.Eventually.of_forall fun x =>
    ⟨LinearEquiv.refl ℝ _, fun v => (tangentCoordChange_eq I x x₀ v).symm,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) _⟩

end Copies

/-- The disjoint union of the planes `{i} × ℝ²`, for `i` in `I`, as an oriented surface: each
plane has its standard orientation. -/
def copies (I : Type u) : Surface.{u} false where
  carrier := Copies I
  model := EuclideanSpace ℝ (Fin 2)
  corners := 𝓡 2
  range_corners := ⟨∅, by simp⟩
  tangential := Copies.orientation I

/-- The set of points of the disjoint union of `I` planes is small exactly when `I` is: it
contains the origins of the planes, and a plane is small. -/
theorem small_copies_iff {I : Type u} : Small.{v} (copies I) ↔ Small.{v} I :=
  ⟨fun hs => @small_of_injective I (copies I) hs (fun i => Copies.mk I i 0)
    fun _ _ hij => congrArg (Copies.index I) hij,
    fun _ => inferInstanceAs (Small.{v} (Σ _ : I, EuclideanSpace ℝ (Fin 2)))⟩

/-- If `I` is not small, the set of points of the disjoint union of `I` planes is not small. -/
theorem not_small_copies {I : Type u} (h : ¬ Small.{v} I) : ¬ Small.{v} (copies I) :=
  fun hs => h (small_copies_iff.1 hs)

/-- Some oriented surface of the universe `v + 1` has a set of points that is not `v`-small:
the disjoint union of as many planes as there are types in the universe `v`. -/
theorem exists_not_small : ∃ M : Surface.{v + 1} false, ¬ Small.{v} M :=
  ⟨copies (Type v), not_small_copies not_small_type.{v, v}⟩

end Surface

end FactorizationHomology
