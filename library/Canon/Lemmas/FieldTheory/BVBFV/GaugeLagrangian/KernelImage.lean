/-
The image of a form under the operator given by a kernel on pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelPairing
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.SliceContraction
import Canon.Manifold.Orientation.Prod

/-!
# The image of a form under a kernel

Let `η` be a form on the pairs of points of a manifold and `a` a form which lives in a ball of the
chart at `c`.  Integrating `η ∧ π₂*a` over the second point gives a form of the first point.

## Main definitions

* `BVBFV.kernelImage η p a c δ`: this form, of degree `p`; `δ` is the radius of the ball.

## Main results

* `BVBFV.formInChartB_kernelImage`: the form read in a chart.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The integral commutes with the pull-back by an isomorphism. -/
theorem integral_compContinuousLinearMap {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} (f : X → E [⋀^Fin p]→L[ℝ] ℝ) {T S : E →L[ℝ] E}
    (hTS : T.comp S = ContinuousLinearMap.id ℝ E) (hST : S.comp T = ContinuousLinearMap.id ℝ E) :
    (∫ x, f x ∂μ).compContinuousLinearMap T = ∫ x, (f x).compContinuousLinearMap T ∂μ := by
  have h : ∀ {A B : E →L[ℝ] E}, A.comp B = ContinuousLinearMap.id ℝ E →
      ∀ g : E [⋀^Fin p]→L[ℝ] ℝ,
        (g.compContinuousLinearMap A).compContinuousLinearMap B = g := fun {A B} hAB g =>
    ContinuousAlternatingMap.ext fun v => congrArg g (funext fun i => DFunLike.congr_fun hAB (v i))
  let L : (E [⋀^Fin p]→L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousAlternatingMap.compContinuousLinearMapCLM T)
      (ContinuousAlternatingMap.compContinuousLinearMapCLM S) (h hTS) (h hST)
  exact (L.integral_comp_comm f).symm

variable {n : ℕ} {P : PolarisedManifold n} {r : ℕ}

/-- The kernel at the point `x` and the point with coordinates `v` in the chart at `c`, its second
vectors read in this chart. -/
def kernelReading (η : P.PairForm n) (c x : P.M) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
  let y := (extChartAt (𝓡∂ (n + 1)) c).symm v
  (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
    η (x, y)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prodMap
        (tangentCoordChange (𝓡∂ (n + 1)) c y y))

/-- The integral of `η ∧ π₂*a` over the second points in the ball of radius `δ` in the chart at
`c`.  Near the boundary of the manifold only a part of the ball consists of such points. -/
def kernelImage (η : P.PairForm n) (p : ℕ) (a : P.PointForm r) (c : P.M) (δ : ℝ) : P.PointForm p :=
  fun x => show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
    ∫ v in closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ ∩ (extChartAt (𝓡∂ (n + 1)) c).target,
      sliceContraction p (kernelReading η c x v) (formInChartB (𝓡∂ (n + 1)) c a v)

variable (η : P.PairForm n) (p : ℕ) (a : P.PointForm r) (c : P.M) (δ : ℝ)

/-- The kernel read in two charts. -/
theorem kernelReading_comp {x₀ : P.M} {u v : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) (hv : v ∈ (extChartAt (𝓡∂ (n + 1)) c).target) :
    (kernelReading η c ((extChartAt (𝓡∂ (n + 1)) x₀).symm u) v).compContinuousLinearMap
      (ContinuousLinearMap.prodMap
        (tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm u)
          ((extChartAt (𝓡∂ (n + 1)) x₀).symm u))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))) =
      formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v) := by
  set x := (extChartAt (𝓡∂ (n + 1)) x₀).symm u with hx
  set y := (extChartAt (𝓡∂ (n + 1)) c).symm v with hy
  have hsymm : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c)).symm (u, v) = (x, y) := by
    rw [extChartAt_prod]; rfl
  have hT := tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := (x₀, c))
    (q := (x, y)) (z := (x, y))
    ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target hu, mem_extChartAt_source x⟩
    ⟨(extChartAt (𝓡∂ (n + 1)) c).map_target hv, mem_extChartAt_source y⟩
  ext w
  show η (x, y) _ = η ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c)).symm (u, v)) _
  rw [hsymm]
  refine congrArg (η (x, y)) (funext fun i => ?_)
  refine Eq.trans ?_ (DFunLike.congr_fun hT (w i)).symm
  rfl

/-- **The image read in a chart**, for any centre and radius. -/
theorem formInChartB_kernelImage_inter {x₀ : P.M} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    formInChartB (𝓡∂ (n + 1)) x₀ (kernelImage η p a c δ) u =
      ∫ v in closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ ∩ (extChartAt (𝓡∂ (n + 1)) c).target,
        sliceContraction p (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v))
          (formInChartB (𝓡∂ (n + 1)) c a v) := by
  set x := (extChartAt (𝓡∂ (n + 1)) x₀).symm u with hx
  have hs : x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source := (extChartAt (𝓡∂ (n + 1)) x₀).map_target hu
  have h : ∀ {b b' : P.M}, x ∈ (extChartAt (𝓡∂ (n + 1)) b).source →
      x ∈ (extChartAt (𝓡∂ (n + 1)) b').source →
      (tangentCoordChange (𝓡∂ (n + 1)) b b' x).comp (tangentCoordChange (𝓡∂ (n + 1)) b' b x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := fun {b b'} hb hb' =>
    ContinuousLinearMap.ext fun w => (tangentCoordChange_comp (I := 𝓡∂ (n + 1))
      ⟨⟨hb', hb⟩, hb'⟩).trans (tangentCoordChange_self hb')
  refine (integral_compContinuousLinearMap _ (h hs (mem_extChartAt_source x))
    (h (mem_extChartAt_source x) hs)).trans ?_
  refine setIntegral_congr_fun (isClosed_closedBall.measurableSet.inter
    (measurableSet_extChartAt_target (𝓡∂ (n + 1)) c)) fun v hv => ?_
  refine (sliceContraction_comp_fst _ _ _).trans ?_
  rw [kernelReading_comp η c hu hv.2]

/-- The image read in a chart, when the ball lies in the chart. -/
theorem formInChartB_kernelImage {x₀ : P.M} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hδ : closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ ⊆ (extChartAt (𝓡∂ (n + 1)) c).target) :
    formInChartB (𝓡∂ (n + 1)) x₀ (kernelImage η p a c δ) u =
      ∫ v in closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ,
        sliceContraction p (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v))
          (formInChartB (𝓡∂ (n + 1)) c a v) := by
  rw [formInChartB_kernelImage_inter η p a c δ hu, inter_eq_left.2 hδ]

end BVBFV
