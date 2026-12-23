/-
A loop of circle connections on the two-torus with the transport `i`.
-/
import Canon.Lemmas.ChernSimons.CircleLevel.ConnectionPeriod
import Canon.Lemmas.ChernSimons.CircleTorus
import Canon.Lemmas.ChernSimons.LoopTransport

/-!
# Parallel transport on the lines of circle connections of the torus

For universal data of the circle with the form of the level, that form is a multiple `κ` of the
product of coordinates, and around the loop `A + cos 2πs (r dx) + sin 2πs dy` the transport is
`exp (-4π² κ r i)`.  For `r = -1 / (8πκ)` it is `i`.

## Main definitions

* `ChernSimons.CircleAction.levelScale`: the factor `κ`.
* `ChernSimons.CircleAction.quarterLoop`: the loop.

## Main results

* `ChernSimons.CircleAction.transport_quarterLoop`: the transport is `i`.
* `ChernSimons.CircleAction.quarterLoop_ne`: the loop is not constant.
* `ChernSimons.CircleAction.transport_quarterLoop_ne`: it moves every unit vector.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff Real
open ChernSimons.CircleTorus (torusBundle torusForm coordVariation flatConnection circleForm)
open ChernSimons.SurfaceBundle (circleLoop)

noncomputable section

namespace ChernSimons.CircleAction

attribute [local instance] CircleTorus.torusAction

/-- The factor of the form of the level against the product of coordinates. -/
def levelScale : ℝ :=
  1 / (4 * π ^ 2) / CircleLevel.expSpeed ^ 2

/-- The factor is not zero. -/
theorem levelScale_ne_zero : levelScale ≠ 0 := by
  have := CircleLevel.expSpeed_ne_zero
  unfold levelScale
  positivity

/-- For the form of the level the form `2 ∫ ⟨· ∧ ·⟩` is the factor times that of the product of
coordinates. -/
theorem isAtiyahBottForm_levelScale {pol : LieGroup.invariantForms (𝓡 1) Circle 2}
    (hpol : pol = CircleLevel.levelForm) :
    IsAtiyahBottForm torusBundle pol (-(levelScale • torusForm)) := fun a b => by
  subst hpol
  refine ⟨levelScale • CircleTorus.bracketForm a b,
    (CircleTorus.isSmoothForm_bracketForm a b).const_smul levelScale, fun q u v => ?_, fun y => ?_⟩
  · show levelScale * CircleTorus.bracketForm a b _ _ = _
    rw [CircleTorus.bracketForm_proj]
    show levelScale * (_ - _) = levelScale * circleForm.1 _ - levelScale * circleForm.1 _
    ring
  · show -(levelScale * torusForm a b) = _
    rw [CircleTorus.torusForm_eq_integral a b y, Manifold.chainIntegral_const_smul]
    ring

/-- The form is alternating. -/
theorem torusForm_self (a : torusBundle.Variation) : torusForm a a = 0 := by
  have h : CircleTorus.bracketForm a a = fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from (0 : ℝ) • CircleTorus.area :=
    funext fun x => by
      have e : CircleTorus.bracketCoeff a a x = 0 := by rw [CircleTorus.bracketCoeff]; ring
      rw [CircleTorus.bracketForm, e]
  rw [CircleTorus.torusForm_eq_integral a a CircleTorus.squareCycle, h,
    CircleTorus.chainIntegral_square, mul_zero]

/-- Its multiples are alternating. -/
theorem smul_torusForm_self (a : torusBundle.Variation) : (levelScale • torusForm) a a = 0 := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, torusForm_self, smul_zero]

/-- The loop `A + cos 2πs (r dx) + sin 2πs dy` with `r = -1 / (8πκ)`. -/
def quarterLoop : ℝ → torusBundle.Connection :=
  circleLoop flatConnection ((-(1 / (8 * π * levelScale))) • coordVariation 0) (coordVariation 1)

/-- The loop is smooth. -/
theorem isSmoothFamily_quarterLoop : torusBundle.IsSmoothFamily quarterLoop :=
  SurfaceBundle.isSmoothFamily_circleLoop _ _ _

/-- The loop closes. -/
theorem quarterLoop_one : quarterLoop 1 = quarterLoop 0 :=
  SurfaceBundle.circleLoop_one _ _ _

/-- The loop is not constant. -/
theorem quarterLoop_ne : quarterLoop (1 / 2) ≠ quarterLoop 0 :=
  SurfaceBundle.circleLoop_half_ne _ _ _ fun h => by
    have h4 := congrArg (fun c => torusForm c (coordVariation 1)) h
    simp only [map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply,
      CircleTorus.torusForm_coordVariation, smul_eq_mul] at h4
    have := levelScale_ne_zero
    have := Real.pi_ne_zero
    field_simp at h4
    norm_num at h4

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {D : UniversalData (𝓡 1) Circle ξ lam}

/-- **A transport with the phase `i`.** For universal data of the circle with the form of the
level the transport around the loop multiplies by `i`. -/
theorem transport_quarterLoop (hD : D.form = CircleLevel.levelForm)
    {T : D.line (torusBundle.field (quarterLoop 0)).surface.orientation
        (torusBundle.field (quarterLoop 0)).connection →ₗ[ℂ] D.line
      (torusBundle.field (quarterLoop 1)).surface.orientation
        (torusBundle.field (quarterLoop 1)).connection}
    (hT : IsTransport D torusBundle quarterLoop 0 1 T)
    (σ : D.line (torusBundle.field (quarterLoop 0)).surface.orientation
      (torusBundle.field (quarterLoop 0)).connection)
    (F₀ : PrincipalBundle.connectionMaps D.connection (quarterLoop 0).1)
    (F₁ : PrincipalBundle.connectionMaps D.connection (quarterLoop 1).1) (hF : F₁.1 = F₀.1)
    (y : Manifold.SmoothFundamentalCycle torusBundle.surface.orientation 2) :
    (T σ).1 F₁ y = Complex.I * σ.1 F₀ y := by
  have hw := isAtiyahBottForm_levelScale hD
  have hγ : quarterLoop = circleLoop flatConnection
      ((-(1 / (8 * π * levelScale))) • coordVariation 0) (coordVariation 1) := by
    unfold quarterLoop
    rfl
  have h := IsTransport.circleLoop_apply hw smul_torusForm_self hγ hT σ F₀ F₁ hF y
  rw [h]
  congr 1
  have e : 2 * π ^ 2 * (levelScale • torusForm) ((-(1 / (8 * π * levelScale))) • coordVariation 0)
      (coordVariation 1) = -(π / 2) := by
    simp only [LinearMap.smul_apply, map_smul, CircleTorus.torusForm_coordVariation, smul_eq_mul]
    have := levelScale_ne_zero
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [e]
  push_cast
  rw [neg_neg, Complex.exp_pi_div_two_mul_I]

/-- A classifying map of the first connection of the loop classifies the last. -/
theorem mem_connectionMaps_one (F : PrincipalBundle.connectionMaps D.connection (quarterLoop 0).1) :
    F.1 ∈ PrincipalBundle.connectionMaps D.connection (quarterLoop 1).1 :=
  quarterLoop_one.symm ▸ F.2

/-- The transport around the loop moves every unit vector. -/
theorem transport_quarterLoop_ne (hD : D.form = CircleLevel.levelForm)
    {T : D.line (torusBundle.field (quarterLoop 0)).surface.orientation
        (torusBundle.field (quarterLoop 0)).connection →ₗ[ℂ] D.line
      (torusBundle.field (quarterLoop 1)).surface.orientation
        (torusBundle.field (quarterLoop 1)).connection}
    (hT : IsTransport D torusBundle quarterLoop 0 1 T)
    {σ : D.line (torusBundle.field (quarterLoop 0)).surface.orientation
      (torusBundle.field (quarterLoop 0)).connection} (hσ : IsUnitVector D σ)
    (F : PrincipalBundle.connectionMaps D.connection (quarterLoop 0).1)
    (y : Manifold.SmoothFundamentalCycle torusBundle.surface.orientation 2) :
    (T σ).1 ⟨F.1, mem_connectionMaps_one F⟩ y ≠ σ.1 F y := fun h => by
  rw [transport_quarterLoop hD hT σ F _ rfl y] at h
  have h0 : σ.1 F y ≠ 0 := norm_ne_zero_iff.1 (by rw [hσ F y]; exact one_ne_zero)
  have := congrArg Complex.im ((mul_eq_right₀ h0).1 h)
  simp at this

end ChernSimons.CircleAction

end
