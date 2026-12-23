/-
Points collapsing in the interior as moving points.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.InteriorEdges
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.MovingForms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ChartTangent

/-!
# The moving points of a collapse in the interior

At a collapse in the interior the points tend, with their velocities read in the chart there, to
the point of collapse and its velocity.

## Main definitions

* `BVBFV.interiorPointDeriv`: the velocities of the points of a collapse in the chart.

## Main results

* `BVBFV.eventually_mfderiv_interiorPoints`: the velocities at small scales.
* `BVBFV.tendstoWithDeriv_interiorPoints`: their limit.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Points

variable {n j : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The velocity of a point of a collapse at scale `t` in the chart at the point of collapse. -/
def interiorPointDeriv (t : ℝ) (v : Fin (j + 2)) :
    (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearMap.fst ℝ _ _ + t • (interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The velocities tend to that of the point of collapse. -/
theorem tendsto_interiorPointDeriv (v : Fin (j + 2)) :
    Tendsto (fun t => interiorPointDeriv (n := n) t v) (𝓝[>] 0)
      (𝓝 (ContinuousLinearMap.fst ℝ _ _)) := by
  have hc : Continuous fun t : ℝ => interiorPointDeriv (n := n) t v :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hc.tendsto' 0 _ (by simp [interiorPointDeriv])).mono_left nhdsWithin_le_nhds

variable {p : M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (ε : ℝ) (u : ConfigurationVector n j 1)
include hp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- At small scales the coordinates of the points lie in the chart, off the boundary. -/
theorem eventually_interiorPosition :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v,
      extChartAt (𝓡∂ (n + 1)) p p + t • interiorRelative ε u v ∈
          (extChartAt (𝓡∂ (n + 1)) p).target ∧
        0 < (extChartAt (𝓡∂ (n + 1)) p p + t • interiorRelative ε u v) 0 := by
  have h0 : extChartAt (𝓡∂ (n + 1)) p p ∈ interior (range (𝓡∂ (n + 1))) := hp
  have ht : (extChartAt (𝓡∂ (n + 1)) p).target ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) p p) := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) p
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h0)] at this
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h0
  have hpos : ∀ᶠ z in 𝓝 (extChartAt (𝓡∂ (n + 1)) p p), (0 : ℝ) < z 0 :=
    ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.continuousAt).eventually_const_lt h0
  refine eventually_all.2 fun v => ?_
  have hc : Continuous fun t : ℝ => extChartAt (𝓡∂ (n + 1)) p p + t • interiorRelative ε u v := by
    fun_prop
  exact (hc.tendsto' 0 (extChartAt (𝓡∂ (n + 1)) p p) (by simp)).eventually
    (Filter.Eventually.and ht hpos)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The points tend to the point of collapse. -/
theorem tendsto_interiorPoints (v : Fin (j + 2)) :
    Tendsto (fun t => interiorPoints p ε t (0, u) v) (𝓝[>] 0) (𝓝 p) := by
  have hc : Continuous fun t : ℝ => extChartAt (𝓡∂ (n + 1)) p p + t • interiorRelative ε u v := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ => extChartAt (𝓡∂ (n + 1)) p p + t • interiorRelative ε u v)
      (𝓝[>] 0) (𝓝[(extChartAt (𝓡∂ (n + 1)) p).target] (extChartAt (𝓡∂ (n + 1)) p p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
      ((eventually_interiorPosition hp ε u).filter_mono nhdsWithin_le_nhds).mono fun t h => (h v).1⟩
  have h := ((continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) p) _
    (mem_extChartAt_target p)).tendsto.comp hlim
  rw [extChartAt_to_inv] at h
  exact h.congr fun t => by simp [interiorPoints]

/-- **The differential of the points at a small scale**, read in the chart at the point of
collapse. -/
theorem eventually_mfderiv_interiorPoints :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v,
      (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) (𝓡∂ (n + 1))
          (fun z => interiorPoints p ε t z v) (0, u)) =
      (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        tangentCoordChange (𝓡∂ (n + 1)) p (interiorPoints p ε t (0, u) v)
          (interiorPoints p ε t (0, u) v)).comp (interiorPointDeriv t v) := by
  filter_upwards [(eventually_interiorPosition hp ε u).filter_mono nhdsWithin_le_nhds]
    with t ht v
  let A : (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
      ConfigurationVector n (j + 2) 0 :=
    (ContinuousLinearMap.pi fun i => interiorPointDeriv t i).prod 0
  let a : ConfigurationVector n (j + 2) 0 :=
    (fun i => extChartAt (𝓡∂ (n + 1)) p p + t • interiorRelative ε 0 i, 0)
  let e : Fin 0 → EuclideanSpace ℝ (Fin n) := Fin.elim0
  have hval : ∀ z : EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1, ∀ i,
      (a + A z).1 i = extChartAt (𝓡∂ (n + 1)) p p + z.1 + t • interiorRelative ε z.2 i :=
    fun z i => by
      simp only [a, A, Prod.fst_add, Pi.add_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, interiorPointDeriv, add_apply,
        ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd']
      rw [show interiorRelative ε z.2 i = interiorRelative ε 0 i + interiorRelativeDeriv i z.2 by
        simpa using interiorRelative_add ε 0 z.2 i, smul_add]
      abel
  have hfun : (fun z => interiorPoints p ε t z v) =
      fun z => configurationBulkPoint (fun _ => p) (a + A z) v := funext fun z => by
    rw [configurationBulkPoint, hval]; rfl
  have hu : IsInteriorCoordinate (fun _ : Fin (j + 2) => p) e (a + A (0, u)) :=
    ⟨fun i => by rw [hval]; simpa using ht i, fun b => b.elim0⟩
  have hA : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)
      𝓘(ℝ, ConfigurationVector n (j + 2) 0) (fun z => a + A z) (0, u) A :=
    ((A.hasFDerivAt (x := ((0 : EuclideanSpace ℝ (Fin (n + 1))), u))).const_add a).hasMFDerivAt
  have h := ((hasMFDerivAt_configurationBulkPoint hu v).comp ((0 : EuclideanSpace ℝ (Fin (n + 1))), u)
    hA).mfderiv
  rw [hfun]
  refine h.trans ?_
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [chartTangent, configurationBulkPoint, hval]
  rfl

/-- The points tend to the point of collapse with their velocities. -/
theorem tendstoWithDeriv_interiorPoints (v : Fin (j + 2)) :
    TendstoWithDeriv (𝓡∂ (n + 1)) (𝓝[>] (0 : ℝ)) (fun t => interiorPoints p ε t (0, u) v)
      (fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) (𝓡∂ (n + 1))
          (fun z => interiorPoints p ε t z v) (0, u))) p (ContinuousLinearMap.fst ℝ _ _) :=
  ⟨tendsto_interiorPoints hp ε u v, fun t => interiorPointDeriv t v, tendsto_interiorPointDeriv v,
    (eventually_mfderiv_interiorPoints hp ε u).mono fun _ ht => ht v⟩

end Points

end BVBFV
