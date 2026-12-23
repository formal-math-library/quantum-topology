/-
The curved connection on the lines of circle connections of the torus.
-/
import Canon.Lemmas.ChernSimons.CircleAction.TorusTransport
import Canon.Lemmas.ChernSimons.PrequantumConnection

/-!
# The curvature on the lines of circle connections of the torus

For universal data of the circle with the form of the level the cylinder transports on the lines
of the connections of the torus are a unitary connection with curvature form `-2 κ ∫ · ∧ ·`, and
they are not flat: around the square of `(4κ)⁻¹ dx` and `dy` they differ by `-1`.

## Main results

* `ChernSimons.CircleAction.isUnitaryConnection_torus`
* `ChernSimons.CircleAction.hasCurvatureForm_torus`
* `ChernSimons.CircleAction.not_hasCurvatureForm_torus_zero`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff Real
open ChernSimons.CircleTorus (torusBundle torusForm coordVariation flatConnection)

noncomputable section

namespace ChernSimons.CircleAction

attribute [local instance] CircleTorus.torusAction

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {D : UniversalData (𝓡 1) Circle ξ lam}

/-- The transports are a unitary connection. -/
theorem isUnitaryConnection_torus (hD : D.form = CircleLevel.levelForm) :
    IsUnitaryConnection torusBundle (fun A => D.line (torusBundle.field A).surface.orientation
        (torusBundle.field A).connection)
      (fun A => {u : D.line (torusBundle.field A).surface.orientation (torusBundle.field
          A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) (IsTransport D torusBundle) :=
  isUnitaryConnection_isTransport (isAtiyahBottForm_levelScale hD)

/-- `i/2π` times the curvature is `-κ` times the form of the product of coordinates. -/
theorem hasCurvatureForm_torus (hD : D.form = CircleLevel.levelForm) :
    HasCurvatureForm torusBundle (fun A => D.line (torusBundle.field A).surface.orientation
        (torusBundle.field A).connection)
      (fun A => {u : D.line (torusBundle.field A).surface.orientation (torusBundle.field
          A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) (IsTransport D torusBundle)
      (fun _ => -(levelScale • torusForm)) :=
  hasCurvatureForm_isTransport (isAtiyahBottForm_levelScale hD)

/-- The form of the level takes the value `1/2` at `(4κ)⁻¹ dx` and `dy`. -/
theorem smul_torusForm_half : (levelScale • torusForm) ((1 / (4 * levelScale)) • coordVariation 0)
    (coordVariation 1) = 1 / 2 := by
  simp only [LinearMap.smul_apply, map_smul, CircleTorus.torusForm_coordVariation, smul_eq_mul]
  have := levelScale_ne_zero
  field_simp
  ring

/-- The transports are not flat. -/
theorem not_hasCurvatureForm_torus_zero (hD : D.form = CircleLevel.levelForm) :
    ¬ HasCurvatureForm torusBundle (fun A => D.line (torusBundle.field A).surface.orientation
        (torusBundle.field A).connection)
      (fun A => {u : D.line (torusBundle.field A).surface.orientation (torusBundle.field
          A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) (IsTransport D torusBundle) 0 :=
  not_hasCurvatureForm_zero (isAtiyahBottForm_levelScale hD) flatConnection smul_torusForm_half

end ChernSimons.CircleAction

end
