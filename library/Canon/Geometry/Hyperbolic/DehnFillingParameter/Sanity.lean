import Canon.Geometry.Hyperbolic.DehnFillingParameter
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the parameter of a Dehn filling

* The parameters lie on a sphere: `ℝ² ∪ {∞}` is homeomorphic to the unit sphere of `ℝ³`
  (`nonempty_homeomorph_sphere`).
* An ordinary slope `(α, β)` gives the point `(α, β)` (`dehnFillingParameter_slope`); only the unfilled cusp
  gives `∞` (`dehnFillingParameter_eq_infty_iff`); every point of the sphere is the parameter of exactly one
  filling datum (`dehnFillingParameter_bijective`).
* The parameter depends continuously on the pair `(a, b)`, and tends to the parameter of the
  unfilled cusp as `(a, b)` leaves every compact set of the plane
  (`continuous_dehnFillingParameter_some`, `tendsto_dehnFillingParameter_none`).
-/

namespace Hyperbolic.DehnFillingParameterSanity

open scoped OnePoint
open Filter Topology

/-- The parameters lie on a sphere `S²`: the one-point compactification of the plane is
homeomorphic to the unit sphere of `ℝ³`. -/
theorem nonempty_homeomorph_sphere :
    Nonempty (OnePoint (ℝ × ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

/-- An ordinary filling slope, a pair of integers `(α, β)`, gives the point `(α, β)`. -/
theorem dehnFillingParameter_slope (α β : ℤ) :
    dehnFillingParameter (some ((α : ℝ), (β : ℝ))) = (((α : ℝ), (β : ℝ)) : ℝ × ℝ) :=
  rfl

/-- The meridian filling `(1, 0)` and the longitude filling `(0, 1)` have different parameters:
the pair is ordered. -/
theorem dehnFillingParameter_one_zero_ne_zero_one :
    dehnFillingParameter (some (1, 0)) ≠ dehnFillingParameter (some (0, 1)) := by
  intro h
  have h1 : ((1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := OnePoint.coe_injective h
  simp at h1

/-- The parameter is `∞` for the unfilled cusp only. -/
theorem dehnFillingParameter_eq_infty_iff (d : Option (ℝ × ℝ)) :
    dehnFillingParameter d = ∞ ↔ d = none := by
  cases d with
  | some p => exact iff_of_false (OnePoint.coe_ne_infty _) (by simp)
  | none => exact iff_of_true rfl rfl

/-- Every point of the sphere is the parameter of exactly one filling datum. -/
theorem dehnFillingParameter_bijective : Function.Bijective dehnFillingParameter := by
  refine ⟨fun d e h => ?_, fun x => ?_⟩
  · cases d with
    | some p =>
      cases e with
      | some q =>
        have h1 : p = q := OnePoint.coe_injective h
        rw [h1]
      | none => exact absurd h (OnePoint.coe_ne_infty _)
    | none =>
      cases e with
      | some q => exact absurd h.symm (OnePoint.coe_ne_infty _)
      | none => rfl
  · induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe p => exact ⟨some p, rfl⟩

/-- The parameter of a filling depends continuously on the pair `(a, b)`. -/
theorem continuous_dehnFillingParameter_some :
    Continuous fun p : ℝ × ℝ => dehnFillingParameter (some p) :=
  OnePoint.continuous_coe

/-- As the pair `(a, b)` leaves every compact set of the plane, the parameter of the filling
tends to the parameter of the unfilled cusp. -/
theorem tendsto_dehnFillingParameter_none :
    Tendsto (fun p : ℝ × ℝ => dehnFillingParameter (some p)) (cocompact (ℝ × ℝ))
      (𝓝 (dehnFillingParameter none)) := by
  rw [← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

end Hyperbolic.DehnFillingParameterSanity
