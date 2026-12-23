/-
The linearised Cauchy-Riemann equation in open parts of vector spaces.
-/
import Canon.Lemmas.BareCurves.Linear.Rigid
import Canon.Lemmas.BareCurves.Tube.Tori

/-!
# The linearised equation in open parts of vector spaces

In an open part of a vector space all tangent spaces are this vector space. There fields along a
curve are functions, and the linearised Cauchy-Riemann equation has the usual form.

## Main results

* `BareCurves.isSmoothAlong_opens_iff`: the smooth fields.
* `BareCurves.linearisedEquation_opens`: the equation.
-/

open Manifold Set SkeinCount TopologicalSpace Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}

/-- All charts of an open part of a vector space are equal. -/
theorem tangentCoordChange_opens (x y z : U) : tangentCoordChange 𝓘(ℝ, E) x y z = .id ℝ E :=
  ContinuousLinearMap.ext fun _ => tangentCoordChange_self (x := x) (by
    rw [extChartAt_source]
    exact mem_chart_source E z)

variable {J : ∀ x : U, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {F : E → E →L[ℝ] E}

theorem structureInChart_opens (hF : ∀ x : U, structureAt J x = F x) (x y : U) :
    structureInChart J x y = F y := by
  have h1 : (extChartAt 𝓘(ℝ, E) x).symm y = y :=
    (extChartAt 𝓘(ℝ, E) x).left_inv (by
      rw [extChartAt_source]
      exact mem_chart_source E y)
  simp only [structureInChart, h1, tangentCoordChange_opens, hF]
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → U}
  {w : S → E}

/-- The smooth fields along a curve are the smooth functions. -/
theorem isSmoothAlong_opens_iff : IsSmoothAlong u w ↔
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w := by
  refine contMDiff_field_iff.trans (forall_and.trans (and_congr_right' (forall_congr' fun p => ?_)))
  simp only [tangentCoordChange_opens]
  rfl

/-- **The linearised equation.** -/
theorem linearisedEquation_opens (hF : ∀ x : U, structureAt J x = F x) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : linearisedEquation J u w p v =
      curveDeriv (E := E) w p v + F (u p) (curveDeriv (E := E) w p (turn v)) +
        fderiv ℝ F (u p) (w p) (curveDeriv u p (turn v)) := by
  have h1 : alongDeriv u w p = curveDeriv w p :=
    congrArg (fun w : S → E => curveDeriv w p) (funext fun q => by
      rw [tangentCoordChange_opens]
      rfl)
  have h2 : structureInChart J (u p) =ᶠ[𝓝 (u p).1] F := by
    filter_upwards [U.isOpen.mem_nhds (u p).2] with y hy
    exact structureInChart_opens hF (u p) ⟨y, hy⟩
  have h3 : extChartAt 𝓘(ℝ, E) (u p) (u p) = (u p).1 := rfl
  simp only [linearisedEquation, h1, hF, h3, h2.fderiv_eq]
  rfl

end BareCurves

end
