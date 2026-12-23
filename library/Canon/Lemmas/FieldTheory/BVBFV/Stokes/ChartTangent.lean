/-
Products of charts of configurations and their tangent maps.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Configurations in products of charts

Where the coordinates of all bulk points are off the boundary, a product of charts is a smooth map
from an open set of coordinates.  Its differential carries the coordinate vectors to the frame
`BVBFV.configurationFrame`.  The pull-back of a form along a map of coordinates into a manifold
has as exterior derivative the pull-back of the exterior derivative.

## Main definitions

* `BVBFV.configurationBulkPoint`, `BVBFV.configurationBoundaryPoint`: the points with given
  coordinates.
* `BVBFV.chartTangent`: the differential of the product of charts.
* `BVBFV.IsInteriorCoordinate`: coordinates in the targets, the bulk ones off the boundary.

## Main results

* `BVBFV.configurationFrame_eq_chartTangent`
* `BVBFV.hasMFDerivAt_configurationBulkPoint`, `BVBFV.hasMFDerivAt_configurationBoundaryPoint`
* `BVBFV.extDeriv_pullback_coordinates`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The bulk point with given coordinates in a product of charts. -/
def configurationBulkPoint (c : Fin k → M) (u : ConfigurationVector n k m) (v : Fin k) : M :=
  (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)

/-- The boundary point with given coordinates in a product of charts. -/
def configurationBoundaryPoint (e : Fin m → N) (u : ConfigurationVector n k m) (b : Fin m) : N :=
  (extChartAt (𝓡 n) (e b)).symm (u.2 b)

/-- The differential of the product of charts at given coordinates. -/
def chartTangent (c : Fin k → M) (e : Fin m → N) (u : ConfigurationVector n k m) :
    ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v =>
    ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      tangentCoordChange (𝓡∂ (n + 1)) (c v) (configurationBulkPoint c u v)
        (configurationBulkPoint c u v))).comp
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
  (ContinuousLinearMap.pi fun b =>
    ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) (e b) (configurationBoundaryPoint e u b)
        (configurationBoundaryPoint e u b))).comp
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The frame of the product of charts is the image of the standard vectors. -/
theorem configurationFrame_eq_chartTangent (c : Fin k → M) (e : Fin m → N)
    (u : ConfigurationVector n k m) (i : Fin (k * (n + 1) + m * n)) :
    configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) i =
      chartTangent c e u (match coordinateIndex n k m i with
        | Sum.inl (v, a) => (Pi.single v (EuclideanSpace.single a 1), 0)
        | Sum.inr (b, a) => (0, Pi.single b (EuclideanSpace.single a 1))) := by
  rcases h : coordinateIndex n k m i with ⟨v, a⟩ | ⟨b, a⟩ <;>
    simp only [configurationFrame, h, chartTangent, ContinuousLinearMap.prod_apply, Prod.mk.injEq]
  · constructor
    · funext v'
      by_cases hv : v' = v
      · subst hv; simp
      · simp [Pi.single_eq_of_ne hv]
    · funext b'; simp
  · constructor
    · funext v'; simp
    · funext b'
      by_cases hb : b' = b
      · subst hb; simp
      · simp [Pi.single_eq_of_ne hb]

/-- Coordinates in the targets of the charts, those of bulk points off the boundary. -/
def IsInteriorCoordinate (c : Fin k → M) (e : Fin m → N) (u : ConfigurationVector n k m) : Prop :=
  (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target ∧ 0 < u.1 v 0) ∧
    ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target

/-- The differential at given coordinates of a bulk point. -/
theorem hasMFDerivAt_configurationBulkPoint {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (v : Fin k) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1))
      (fun u => configurationBulkPoint c u v) u
      (((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (chartTangent c e u)) := by
  obtain ⟨hz, h0⟩ := hu.1 v
  have hrange : range (𝓡∂ (n + 1)) ∈ 𝓝 (u.1 v) := by
    refine mem_interior_iff_mem_nhds.mp ?_
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact h0
  have hx : configurationBulkPoint c u v ∈ (chartAt (EuclideanHalfSpace (n + 1)) (c v)).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
    exact (extChartAt (𝓡∂ (n + 1)) (c v)).map_target hz
  have h1 := (mdifferentiableWithinAt_extChartAt_symm
    (I := 𝓡∂ (n + 1)) (x := c v) hz).hasMFDerivWithinAt.hasMFDerivAt hrange
  have e := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ (n + 1)) hx
  rw [show extChartAt (𝓡∂ (n + 1)) (c v) (configurationBulkPoint c u v) = u.1 v from
    (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv hz] at e
  replace h1 := h1.congr_mfderiv e
  have hp : HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun u : ConfigurationVector n k m => u.1 v) u
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)) :=
    ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ
      (Fin k → EuclideanSpace ℝ (Fin (n + 1))) (Fin m → EuclideanSpace ℝ (Fin n)))).hasMFDerivAt
  refine (h1.comp u hp).congr_mfderiv ?_
  ext w
  simp [chartTangent]
  rfl

/-- The differential at given coordinates of a boundary point. -/
theorem hasMFDerivAt_configurationBoundaryPoint {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (b : Fin m) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡 n)
      (fun u => configurationBoundaryPoint e u b) u
      (((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (chartTangent c e u)) := by
  have hz := hu.2 b
  have hx : configurationBoundaryPoint e u b ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) (e b)).source := by
    rw [← extChartAt_source (I := 𝓡 n)]
    exact (extChartAt (𝓡 n) (e b)).map_target hz
  have h1 := (mdifferentiableWithinAt_extChartAt_symm
    (I := 𝓡 n) (x := e b) hz).hasMFDerivWithinAt.hasMFDerivAt
      (by rw [(𝓡 n).range_eq_univ]; exact univ_mem)
  have e' := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hx
  rw [show extChartAt (𝓡 n) (e b) (configurationBoundaryPoint e u b) = u.2 b from
    (extChartAt (𝓡 n) (e b)).right_inv hz] at e'
  replace h1 := h1.congr_mfderiv e'
  have hp : HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun u : ConfigurationVector n k m => u.2 b) u
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)) :=
    ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ
      (Fin k → EuclideanSpace ℝ (Fin (n + 1))) (Fin m → EuclideanSpace ℝ (Fin n)))).hasMFDerivAt
  refine (h1.comp u hp).congr_mfderiv ?_
  ext w
  simp [chartTangent]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- Interior coordinates form an open set. -/
theorem eventually_isInteriorCoordinate {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) :
    ∀ᶠ u' in 𝓝 u, IsInteriorCoordinate c e u' := by
  refine Filter.Eventually.and ?_ ?_
  · refine eventually_all.mpr fun v => ?_
    have hpos : ∀ᶠ z in 𝓝 (u.1 v), (0 : ℝ) < z 0 :=
      ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.continuousAt).eventually_const_lt
        (hu.1 v).2
    have htgt : ∀ᶠ z in 𝓝 (u.1 v), z ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target := by
      have := extChartAt_target_mem_nhdsWithin_of_mem (hu.1 v).1
      rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ?_)] at this
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact (hu.1 v).2
    exact (((continuous_apply v).comp continuous_fst).tendsto u).eventually (htgt.and hpos)
  · refine eventually_all.mpr fun b => ?_
    exact (((continuous_apply b).comp continuous_snd).tendsto u).eventually
      ((isOpen_extChartAt_target (e b)).mem_nhds (hu.2 b))

omit [IsManifold (𝓡 n) ∞ N] in
/-- A bulk point depends smoothly on the coordinates. -/
theorem contMDiffAt_configurationBulkPoint {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (v : Fin k) :
    ContMDiffAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1)) ∞
      (fun u => configurationBulkPoint c u v) u := by
  obtain ⟨hz, h0⟩ := hu.1 v
  have h := (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) (c v) _ hz).contMDiffAt
    (by
      have := extChartAt_target_mem_nhdsWithin_of_mem hz
      rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ?_)] at this
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact h0)
  exact h.comp u (((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ
    (Fin k → EuclideanSpace ℝ (Fin (n + 1))) (Fin m → EuclideanSpace ℝ (Fin n)))).contMDiff u)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary point depends smoothly on the coordinates. -/
theorem contMDiffAt_configurationBoundaryPoint {c : Fin k → M} {e : Fin m → N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (b : Fin m) :
    ContMDiffAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡 n) ∞
      (fun u => configurationBoundaryPoint e u b) u := by
  have h := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (e b) _ (hu.2 b)).contMDiffAt
    ((isOpen_extChartAt_target (e b)).mem_nhds (hu.2 b))
  exact h.comp u (((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ
    (Fin k → EuclideanSpace ℝ (Fin (n + 1))) (Fin m → EuclideanSpace ℝ (Fin n)))).contMDiff u)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {q : ℕ}

/-- The exterior derivative of a form pulled back to coordinates. -/
theorem extDeriv_pullback_coordinates {f : V → X} {u : V}
    (hf : ∀ᶠ u' in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) I ∞ f u')
    {η : (y : X) → TangentSpace I y [⋀^Fin q]→L[ℝ] ℝ}
    (hη : DifferentiableWithinAt ℝ (formInChartB I (f u) η) (range I) (extChartAt I (f u) (f u))) :
    _root_.extDeriv (fun u => show V [⋀^Fin q]→L[ℝ] ℝ from pullback 𝓘(ℝ, V) I f η u) u =
      (show V [⋀^Fin (q + 1)]→L[ℝ] ℝ from pullback 𝓘(ℝ, V) I f (Manifold.extDeriv I η) u) := by
  have h := extDeriv_pullback_apply hf hη
  have e : Manifold.extDeriv 𝓘(ℝ, V) (pullback 𝓘(ℝ, V) I f η) u =
      _root_.extDeriv (fun u => show V [⋀^Fin q]→L[ℝ] ℝ from pullback 𝓘(ℝ, V) I f η u) u := by
    simp only [Manifold.extDeriv, formInChart_modelSpace, modelWithCornersSelf_coe, range_id,
      modelWithCornersSelf_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact congrFun (extDerivWithin_univ _) u
  exact e.symm.trans h

end BVBFV
