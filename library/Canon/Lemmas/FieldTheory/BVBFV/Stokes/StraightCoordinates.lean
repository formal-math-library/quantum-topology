/-
Coordinates in which all points near a given configuration of a polarised manifold are linear.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ChartFactors
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Model
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ChartTangent

/-!
# Straight coordinates

At a base configuration each bulk point is read in its chart and each boundary point by the
horizontal coordinates of the chart of the manifold at it, so that every point of a configuration
is a linear function of the coordinates, also where bulk and boundary points meet.

* `BVBFV.straightBulk`, `BVBFV.straightBoundary`: the points with given coordinates.
* `BVBFV.straightTangent`, `BVBFV.straightSign`: the differential and the sign of its frame.
* `BVBFV.straightValue`: a factor read in these coordinates, by `BVBFV.straightValue_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} (P : PolarisedManifold n) (x₀ : Fin k → P.M) (y₀ : Fin m → P.N)

/-- The bulk points with given coordinates. -/
abbrev straightBulk (v : ConfigurationVector n k m) : Fin k → P.M :=
  configurationBulkPoint x₀ v

/-- The boundary points with given coordinates. -/
def straightBoundary (v : ConfigurationVector n k m) : Fin m → P.N :=
  fun b => boundaryParam P (y₀ b) (v.2 b)

/-- The centre of the chart in which a point is read. -/
abbrev straightCentre : Fin k ⊕ Fin m → P.M :=
  configurationPoint P.incl x₀ y₀

/-- The coordinates of configurations in the charts. -/
def straightRegion : Set (ConfigurationVector n k m) :=
  {v | (∀ i, v.1 i ∈ (extChartAt (𝓡∂ (n + 1)) (x₀ i)).target) ∧
    ∀ b, v.2 b ∈ boundaryCoordRange P (y₀ b)}

/-- The coordinates of configurations of distinct points in the charts, those of the boundary also
in the domains of the charts of the boundary manifold. -/
def straightTarget : Set (ConfigurationVector n k m) :=
  {v | v ∈ straightRegion P x₀ y₀ ∧
    (∀ b, straightBoundary P y₀ v b ∈ (extChartAt (𝓡 n) (y₀ b)).source) ∧
    Function.Injective (straightBulk P x₀ v) ∧ Function.Injective (straightBoundary P y₀ v)}

/-- The coordinates of configurations of distinct points with the bulk points off the boundary. -/
def straightInterior : Set (ConfigurationVector n k m) :=
  {v | v ∈ straightTarget P x₀ y₀ ∧ ∀ i, 0 < v.1 i 0}

/-- The differential of the coordinates. -/
def straightTangent (v : ConfigurationVector n k m) :
    ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun i =>
    ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      tangentCoordChange (𝓡∂ (n + 1)) (x₀ i) (straightBulk P x₀ v i)
        (straightBulk P x₀ v i))).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))).prod
  (ContinuousLinearMap.pi fun b =>
    ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y₀ b)) (v.2 b))).comp
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The product over the points of the signs of the frames of the coordinates. -/
def straightSign (v : ConfigurationVector n k m) : ℝ :=
  (∏ i, Manifold.frameSign (P.orientation.toFun (straightBulk P x₀ v i)) fun a =>
      tangentCoordChange (𝓡∂ (n + 1)) (x₀ i) (straightBulk P x₀ v i) (straightBulk P x₀ v i)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) *
    ∏ b, Manifold.frameSign (P.boundaryOrientation.toFun (straightBoundary P y₀ v b)) fun a =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y₀ b)) (v.2 b)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)

/-- A factor read in straight coordinates. -/
def straightValue (G : GaugeData n P.M P.N) (v : ConfigurationVector n k m) :
    (j : PointFactor n k m P.M P.N) → ConfigurationVector n k m [⋀^Fin j.degree]→L[ℝ] ℝ
  | PointFactor.point p _ f =>
      (Manifold.formInChartB (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p) f
        (configurationPosition p v)).compContinuousLinearMap (configurationPosition p)
  | PointFactor.boundary b _ f =>
      (paramForm P (y₀ b) f (v.2 b)).compContinuousLinearMap
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))
  | PointFactor.edge p p' =>
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (straightCentre P x₀ y₀ p, straightCentre P x₀ y₀ p') G.eta
        (configurationPosition p v, configurationPosition p' v)).compContinuousLinearMap
          ((configurationPosition p).prod (configurationPosition p'))
  | PointFactor.pair p p' _ f =>
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (straightCentre P x₀ y₀ p, straightCentre P x₀ y₀ p') f
        (configurationPosition p v, configurationPosition p' v)).compContinuousLinearMap
          ((configurationPosition p).prod (configurationPosition p'))

variable {P x₀ y₀}

/-- A point is the one with its position in the chart at the centre. -/
theorem straightPoint_eq {v : ConfigurationVector n k m} (hv : v ∈ straightRegion P x₀ y₀)
    (p : Fin k ⊕ Fin m) :
    configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p =
      (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p)).symm (configurationPosition p v) := by
  rcases p with i | b
  · rfl
  · exact incl_boundaryParam (hv.2 b)

/-- A position is in the target of the chart at the centre. -/
theorem configurationPosition_mem_target {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) (p : Fin k ⊕ Fin m) :
    configurationPosition p v ∈
      (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p)).target := by
  rcases p with i | b
  · exact hv.1 i
  · exact hv.2 b

/-- The differential of a point in straight coordinates is the change of the chart at its centre
applied to the position. -/
theorem configurationPointDeriv_straightTangent {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) (p : Fin k ⊕ Fin m) (w : ConfigurationVector n k m) :
    configurationPointDeriv P.incl (straightBoundary P y₀ v) p (straightTangent P x₀ y₀ v w) =
      tangentCoordChange (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p)
        (configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p)
        (configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p)
        (configurationPosition p w) := by
  rcases p with i | b
  · simp [configurationPointDeriv, straightTangent, configurationPosition_inl,
      configurationPoint]
  · have hβ := contMDiffAt_boundaryParam (P := P) (hv.2 b)
    have h := (mfderiv_eq_of_eventuallyEq (I := 𝓡∂ (n + 1))
      (f := P.incl ∘ boundaryParam P (y₀ b)) (g := horizontalLift n) (z := v.2 b)
      (x₀ := P.incl (y₀ b)) (horizontalLift n).differentiableAt
      ((isOpen_boundaryCoordRange P (y₀ b)).eventually_mem (hv.2 b))
      (((isOpen_boundaryCoordRange P (y₀ b)).eventually_mem (hv.2 b)).mono fun q hq =>
        incl_boundaryParam hq)).2
    rw [ContinuousLinearMap.fderiv, mfderiv_comp (v.2 b)
      (P.smooth_incl.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))] at h
    exact DFunLike.congr_fun h (w.2 b)

/-- A factor read in straight coordinates is the pull-back of the factor. -/
theorem straightValue_eq {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl)
    {v : ConfigurationVector n k m} (hv : v ∈ straightRegion P x₀ y₀)
    (j : PointFactor n k m P.M P.N) :
    (j.value G (straightBulk P x₀ v) (straightBoundary P y₀ v)).compContinuousLinearMap
        (straightTangent P x₀ y₀ v) = straightValue P x₀ y₀ G v j := by
  have hpt := straightPoint_eq hv
  have hd := configurationPointDeriv_straightTangent hv
  have key : ∀ (p p' : Fin k ⊕ Fin m) (q : ℕ) (f : P.PairForm q),
      ((PointFactor.pair p p' q f).value G (straightBulk P x₀ v)
          (straightBoundary P y₀ v)).compContinuousLinearMap (straightTangent P x₀ y₀ v) =
        straightValue P x₀ y₀ G v (PointFactor.pair p p' q f) := by
    intro p p' q f
    ext w
    have hsrc : ∀ r, configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) r ∈
        (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ r)).source := fun r => by
      rw [hpt]
      exact (extChartAt _ _).map_target (configurationPosition_mem_target hv r)
    have hpair : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (straightCentre P x₀ y₀ p, straightCentre P x₀ y₀ p')).symm
          (configurationPosition p v, configurationPosition p' v) =
        (configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p,
          configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p') := by
      rw [extChartAt_prod, hpt, hpt]
      rfl
    simp only [PointFactor.value, straightValue, Manifold.formInChartB, hincl, hpair]
    refine apply_pullback_congr (congrArg
      (fun X => (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin q]→L[ℝ] ℝ from f X)) ?_) fun i => ?_
    · rw [hincl]
      exact hpair.symm
    · rw [_root_.tangentCoordChange_prod
        (p := (straightCentre P x₀ y₀ p, straightCentre P x₀ y₀ p'))
        ⟨hsrc p, mem_extChartAt_source _⟩ ⟨hsrc p', mem_extChartAt_source _⟩]
      exact Prod.ext (hd p (w i)) (hd p' (w i))
  ext w
  cases j with
  | point p q f =>
    simp only [PointFactor.value, straightValue, Manifold.formInChartB, hincl, ← hpt]
    refine apply_pullback_congr (congrArg
      (fun X => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from f X)) ?_)
      fun i => hd p (w i)
    rw [hincl]
    exact hpt p
  | boundary b q f =>
    simp only [PointFactor.value, straightValue, paramForm, straightBoundary]
    exact apply_pullback_congr rfl fun i => rfl
  | edge p p' => exact DFunLike.congr_fun (key p p' n G.eta) w
  | pair p p' q f => exact DFunLike.congr_fun (key p p' q f) w

end BVBFV
