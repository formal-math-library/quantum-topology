import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Metric Manifold Set Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace UnitCircle

/-- `ℝ²` has dimension `2` (for `Orientation.rotation`); a theorem, installed locally. -/
theorem factFinrankTwo : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- `ℝ²` has dimension `1 + 1` (for the sphere's charts); a theorem, installed locally. -/
theorem factFinrankOneAddOne : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] factFinrankTwo factFinrankOneAddOne

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The standard orientation of `ℝ²`: the standard basis `e₀, e₁` is positive. -/
def stdOr : Orientation ℝ E2 (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The statement pinning `stdOr`: its right-angle rotation sends `e₀` to `e₁` (and not to
`-e₁`, as `-stdOr` would). -/
theorem stdOr_rightAngleRotation_e0 : stdOr.rightAngleRotation !₂[1, 0] = !₂[0, 1] := by
  refine ext_inner_right ℝ fun y => ?_
  rw [Orientation.inner_rightAngleRotation_left, Orientation.areaForm_to_volumeForm,
    stdOr, Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Basis.det_apply, Matrix.det_fin_two]
  simp only [Fin.isValue, Basis.toMatrix_apply, Matrix.cons_val_zero,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, mul_zero, sub_zero, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, mul_one, zero_add]

/-- The rotation of a point of the circle by the angle `t`. -/
def rotPt (t : ℝ) (x : 𝕊) : 𝕊 :=
  ⟨stdOr.rotation (t : Real.Angle) x, mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2)⟩

/-- The rotation by the angle `0` is the identity (the base point of the velocity). -/
theorem rotPt_zero (x : 𝕊) : rotPt 0 x = x := by
  refine Subtype.ext ?_
  simp only [rotPt, Real.Angle.coe_zero, Orientation.rotation_zero, LinearIsometryEquiv.coe_refl,
    id_eq]

/-- `t ↦ R_t x` is smooth as a map into `ℝ²`. -/
theorem contDiff_rotation (x : E2) :
    ContDiff ℝ ∞ (fun t : ℝ => stdOr.rotation (t : Real.Angle) x) := by
  simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
  fun_prop

/-- `t ↦ R_t x` is smooth as a map into the circle. -/
theorem contMDiff_rotPt (x : 𝕊) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => rotPt t x) :=
  ((contDiff_rotation (x : E2)).contMDiff).codRestrict_sphere fun t => (rotPt t x).2

/-- `t ↦ R_t x` is differentiable at `t = 0`. -/
theorem mdifferentiableAt_rotPt (x : 𝕊) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => rotPt t x) 0 :=
  (contMDiff_rotPt x 0).mdifferentiableAt (by decide)

/-- The velocity at `t = 0` of `t ↦ R_t x`: the counterclockwise unit tangent vector at `x`. -/
def circVel (x : 𝕊) : TangentSpace (𝓡 1) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => rotPt t x) 0 (1 : ℝ)

/-- K (the key lemma; proved: `circVelSpec`): the velocity of the rotation maps to `J x` in
`ℝ²`. -/
def CircVelSpec : Prop :=
  ∀ x : 𝕊, mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x (circVel x) = stdOr.rightAngleRotation x

/-- `t ↦ R_t x` has velocity `J x` at `t = 0` in `ℝ²`. -/
theorem hasDerivAt_rotation (x : E2) :
    HasDerivAt (fun t : ℝ => stdOr.rotation (t : Real.Angle) x) (stdOr.rightAngleRotation x) 0 := by
  simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
  have h := ((Real.hasDerivAt_cos 0).smul_const x).add
    ((Real.hasDerivAt_sin 0).smul_const (stdOr.rightAngleRotation x))
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h
  exact h

/-- K, proved: the velocity of the rotation maps to `J x` in `ℝ²`. -/
theorem circVelSpec : CircVelSpec := by
  intro x
  have hγ := mdifferentiableAt_rotPt x
  have hval : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E2) (Subtype.val : 𝕊 → E2) x :=
    (contMDiff_coe_sphere (m := 1) (n := 1) x).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) hval hγ (rotPt_zero x) (1 : ℝ)
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (Subtype.val ∘ fun t : ℝ => rotPt t x) 0 =
      fderiv ℝ (fun t : ℝ => stdOr.rotation (t : Real.Angle) (x : E2)) 0 :=
    mfderiv_eq_fderiv
  rw [hc, (hasDerivAt_rotation (x : E2)).hasFDerivAt.fderiv] at h
  refine (congrArg (NormedSpace.fromTangentSpace (x : E2)) h).symm.trans ?_
  exact one_smul ℝ _

/-- H2, from K: the rotation velocity never vanishes (no chart coordinate is read). -/
theorem circVel_ne_zero (x : 𝕊) : circVel x ≠ 0 := by
  intro h
  have hK := circVelSpec x
  rw [h, map_zero] at hK
  have hn := congrArg norm hK
  rw [norm_zero, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere] at hn
  exact zero_ne_one hn

/-- V1b (proved: `rotSmooth`, in `CircleFrame`): the rotation action `(t, x) ↦ R_t x` of `ℝ` on
`𝕊` is smooth. -/
def RotSmooth : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × 𝕊 => rotPt q.1 q.2)

/-- The `1`-form `v ↦ ⟪J x, dι_x v⟫` on `T_x 𝕊`. -/
def tangentForm (x : 𝕊) : TangentSpace (𝓡 1) x →ₗ[ℝ] ℝ :=
  ((innerSL ℝ (stdOr.rightAngleRotation (x : E2))).comp
    (mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x)).toLinearMap

/-- The `1`-form applied. -/
theorem tangentForm_apply (x : 𝕊) (v : TangentSpace (𝓡 1) x) :
    tangentForm x v =
      ⟪stdOr.rightAngleRotation (x : E2), mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x v⟫ := rfl

/-- The `1`-form is nonzero: `J x` is tangent at `x` and has norm `1`. -/
theorem tangentForm_ne_zero (x : 𝕊) : tangentForm x ≠ 0 := by
  intro h
  have hJ : stdOr.rightAngleRotation (x : E2) ∈
      (mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Orientation.inner_rightAngleRotation_right, Orientation.areaForm_apply_self, neg_zero]
  obtain ⟨v, hv⟩ := hJ
  have h1 := LinearMap.congr_fun h v
  have hv' : mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x v = stdOr.rightAngleRotation (x : E2) := hv
  rw [tangentForm_apply, hv', Orientation.inner_comp_rightAngleRotation,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, LinearMap.zero_apply] at h1
  exact one_ne_zero ((one_pow 2).symm.trans h1)

/-- The `1`-form `tangentForm x` as an alternating map in one variable. -/
def tangentVolume (x : 𝕊) : TangentSpace (𝓡 1) x [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (tangentForm x)

/-- `tangentVolume x` evaluated on a one-vector family. -/
theorem tangentVolume_apply (x : 𝕊) (v : Fin 1 → TangentSpace (𝓡 1) x) :
    tangentVolume x v = tangentForm x (v 0) := rfl

/-- `tangentVolume x` is nonzero. -/
theorem tangentVolume_ne_zero (x : 𝕊) : tangentVolume x ≠ 0 :=
  fun h => tangentForm_ne_zero x (LinearMap.ext fun w => AlternatingMap.congr_fun h fun _ => w)

/-- The counterclockwise orientation of `T_x 𝕊`: the ray of the `1`-form `tangentForm x`. -/
def circOr (x : 𝕊) : Orientation ℝ (TangentSpace (𝓡 1) x) (Fin 1) :=
  rayOfNeZero ℝ (tangentVolume x) (tangentVolume_ne_zero x)

/-- H4 on `𝕊` (this library's convention; the page prints ⸤oriented⸥ and names no orientation of
`S¹`): a basis of `T_x 𝕊` is positive iff its image in `ℝ²` points counterclockwise. -/
def IsCcwCircle : Prop :=
  ∀ (x : 𝕊) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x)),
    b.orientation = circOr x ↔
      0 < ⟪stdOr.rightAngleRotation (x : E2), mvfderiv (𝓡 1) (Subtype.val : 𝕊 → E2) x (b 0)⟫

/-- `tangentForm x` does not vanish on the vector of a basis of `T_x 𝕊`. -/
theorem tangentForm_basis_ne_zero (x : 𝕊) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x)) :
    tangentForm x (b 0) ≠ 0 := by
  intro h0
  refine tangentForm_ne_zero x (LinearMap.ext fun w => ?_)
  rw [← b.sum_repr w, Fin.sum_univ_one, map_smul, h0, smul_zero, LinearMap.zero_apply]

/-- The determinant of a basis `b` of `T_x 𝕊` is `tangentVolume x` divided by its value on `b`. -/
theorem basis_det_eq (x : 𝕊) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x)) :
    b.det = (tangentForm x (b 0))⁻¹ • tangentVolume x := by
  ext v
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, AlternatingMap.smul_apply,
    tangentVolume_apply, smul_eq_mul, Fin.default_eq_zero]
  conv_rhs => rw [← b.sum_repr (v 0), Fin.sum_univ_one, map_smul, smul_eq_mul,
    mul_comm (b.repr (v 0) 0), inv_mul_cancel_left₀ (tangentForm_basis_ne_zero x b)]

/-- H4 on `𝕊`, proved: a basis is positive iff its image points counterclockwise. -/
theorem isCcwCircle : IsCcwCircle := by
  intro x b
  rw [Basis.orientation, circOr, ray_eq_iff, basis_det_eq x b,
    sameRay_smul_left_iff_of_ne (tangentVolume_ne_zero x)
      (inv_ne_zero (tangentForm_basis_ne_zero x b)), inv_pos, tangentForm_apply]

/-- H3 on `𝕊` (the `exists_frame` field for `circOr`). -/
def CircFrame : Prop :=
  ∀ x₀ : 𝕊, ∃ U ∈ nhds x₀, ∃ v : Fin 1 → 𝕊 → TangentBundle (𝓡 1) 𝕊,
    (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x ∈ U,
      ∃ b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x),
        (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧ (b.orientation = circOr x ↔ s)

/-- The counterclockwise tangent orientation of `𝕊`, built directly from `circOr` and a proof of
the frame condition `CircFrame`. -/
def circleOrientationOf (h : CircFrame) : TangentOrientation (𝓡 1) 𝕊 1 :=
  ⟨circOr, h⟩

end UnitCircle
