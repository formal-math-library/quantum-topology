import Canon.Geometry.Manifold.Instances.CircleOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Metric Manifold Set Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace UnitCircle

attribute [local instance] factFinrankTwo factFinrankOneAddOne

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- `(t, x) ↦ R_t x` is smooth on `ℝ × 𝕊` as a map into `ℝ²`. -/
theorem contMDiff_rotation_prod :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E2) ∞
      (fun q : ℝ × 𝕊 => stdOr.rotation (q.1 : Real.Angle) (q.2 : E2)) := by
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E2) ∞ (fun q : ℝ × 𝕊 => (q.2 : E2)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × 𝕊 => q.1) := contMDiff_fst
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × 𝕊 => Real.cos q.1) :=
    Real.contDiff_cos.contMDiff.comp ht
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × 𝕊 => Real.sin q.1) :=
    Real.contDiff_sin.contMDiff.comp ht
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E2) ∞
      (fun q : ℝ × 𝕊 => stdOr.rightAngleRotation (q.2 : E2)) :=
    (stdOr.rightAngleRotation.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff).comp
      hx
  simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
  exact (hc.smul hx).add (hs.smul hJ)

/-- V1b, proved: the rotation action `(t, x) ↦ R_t x` of `ℝ` on `𝕊` is smooth. -/
theorem rotSmooth : RotSmooth :=
  contMDiff_rotation_prod.codRestrict_sphere fun q => (rotPt q.1 q.2).2

/-- The counterclockwise vector field `x ↦ (x, circVel x)`, a section of the tangent bundle. -/
def circField (x : 𝕊) : TangentBundle (𝓡 1) 𝕊 :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x (circVel x)

/-- The velocity of `t ↦ R_t x` at `t = 0`, as a continuous linear map `ℝ →L T_x 𝕊`. -/
def rotVelCLM (x : 𝕊) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => rotPt t x) 0

/-- In the trivialization at `x₀`, the field `circField` is the derivative of the rotation family
in tangent coordinates, applied to `1`. -/
theorem circField_coord (x₀ x : 𝕊) (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source) :
    inTangentCoordinates 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : 𝕊 => (0 : ℝ)) (fun x : 𝕊 => rotPt 0 x)
        rotVelCLM x₀ x (1 : ℝ) =
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) x₀ (circField x)).2 := by
  have hy : rotPt 0 x ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (rotPt 0 x₀)).source := by
    rw [rotPt_zero, rotPt_zero]
    exact hx
  rw [inTangentCoordinates_eq (fun _ : 𝕊 => (0 : ℝ)) (fun x : 𝕊 => rotPt 0 x) rotVelCLM
    (mem_univ _) hy, circField,
    ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  simp only [rotPt_zero, TangentBundle.coordChange_model_space, ContinuousLinearMap.comp_apply,
    circVel, rotVelCLM]
  rfl

/-- The field `circField` is continuous: the rotation is jointly smooth (`rotSmooth`), so its
`t`-derivative at `0` is smooth in tangent coordinates. -/
theorem continuous_circField : Continuous circField := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hF : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      (Function.uncurry fun (x : 𝕊) (t : ℝ) => rotPt t x) (x₀, 0) :=
    (rotSmooth.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffAt
  have h : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0
      (inTangentCoordinates 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : 𝕊 => (0 : ℝ)) (fun x : 𝕊 => rotPt 0 x)
        rotVelCLM x₀) x₀ :=
    ContMDiffAt.mfderiv (fun (x : 𝕊) (t : ℝ) => rotPt t x) (fun _ : 𝕊 => (0 : ℝ)) hF
      contMDiffAt_const (by exact_mod_cast le_top)
  have hc := h.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))
  change ContinuousAt (fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x (circVel x)) x₀
  rw [FiberBundle.continuousAt_section]
  refine hc.congr ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 1)) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀)] with x hx
  exact circField_coord x₀ x hx

/-- `circVel x` is a positive vector for `circOr`: its image in `ℝ²` is `J x`, of norm `1`. -/
theorem inner_circVel_pos (x : 𝕊) :
    0 < ⟪stdOr.rightAngleRotation (x : E2),
      mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x (circVel x)⟫ := by
  rw [circVelSpec x, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map,
    norm_eq_of_mem_sphere, one_pow]
  exact one_pos

/-- The single coordinate of `circVel x` in `T_x 𝕊 = ℝ¹`. -/
def circCoord (x : 𝕊) : ℝ := (show EuclideanSpace ℝ (Fin 1) from circVel x).ofLp 0

/-- `circVel x` is its coordinate times the standard unit vector of `ℝ¹`. -/
theorem circCoord_smul (x : 𝕊) :
    circCoord x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
      (circVel x : EuclideanSpace ℝ (Fin 1)) := by
  ext i
  rw [Fin.fin_one_eq_zero i, PiLp.smul_apply, PiLp.single_apply, if_pos rfl,
    smul_eq_mul, mul_one, circCoord]

/-- The coordinate of `circVel x` is nonzero (H2). -/
theorem circCoord_ne_zero (x : 𝕊) : circCoord x ≠ 0 := by
  intro h
  refine circVel_ne_zero x ?_
  have h1 := circCoord_smul x
  rw [h, zero_smul] at h1
  exact h1.symm

/-- The basis `(circVel x)` of the line `T_x 𝕊`, built directly: the standard basis of `ℝ¹`
scaled by the nonzero coordinate `circCoord x`. -/
def circBasis (x : 𝕊) : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x) :=
  ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (circCoord x) (circCoord_ne_zero x)) :
      Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)))

/-- The vector of `circBasis x` is `circVel x`. -/
theorem circBasis_apply (x : 𝕊) (i : Fin 1) : circBasis x i = circVel x := by
  change (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (circCoord x) (circCoord_ne_zero x))
      i = circVel x
  rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    Fin.fin_one_eq_zero i, LinearEquiv.smulOfNeZero_apply]
  exact circCoord_smul x

/-- V2a, proved: the frame condition for `circOr`, with `U = 𝕊`, the field `circField`, the basis
`circBasis` and the sign `true`. -/
theorem circFrame : CircFrame := fun _ =>
  ⟨univ, Filter.univ_mem, fun _ => circField, fun _ => continuous_circField.continuousOn, true,
    fun x _ => ⟨circBasis x, fun i => ⟨rfl, circBasis_apply x i⟩,
      iff_of_true ((isCcwCircle x (circBasis x)).2 (by
        rw [circBasis_apply]
        exact inner_circVel_pos x)) rfl⟩⟩

end UnitCircle
