/-
The half turns of the sphere about two axes, read in the stereographic coordinate.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Half turns of the Riemann sphere

The rotations of the sphere by the angle `π` about the first and about the last axis are the
inversion `z ↦ 1/z` and the negation `z ↦ -z` in the stereographic coordinate; as they are
joined to the identity by rotations they preserve orientation.

## Main results

* `BordismB.StereoSphere.invert`, `BordismB.StereoSphere.negate` with their values.
* `BordismB.StereoSphere.preserves_invert`, `BordismB.StereoSphere.preserves_negate`.
* `BordismB.StereoSphere.height`: the last coordinate, of sign that of `1 - |z|`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Metric Set

noncomputable section

namespace BordismB.StereoSphere

/-- The unit sphere of `ℝ³`. -/
abbrev S2 : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The rotation of space by the angle `θ` in the plane of the coordinates `a`, `b`. -/
def rotateVec (a b : Fin 3) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => if i = a then Real.cos θ * v a - Real.sin θ * v b
    else if i = b then Real.sin θ * v a + Real.cos θ * v b else v i

theorem norm_rotateVec {a b : Fin 3} (hab : a ≠ b) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotateVec a b θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  have h := Real.sin_sq_add_cos_sq θ
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | (simp [rotateVec]
       linear_combination (v 0 ^ 2 + v 1 ^ 2) * h)
    | (simp [rotateVec]
       linear_combination (v 0 ^ 2 + v 2 ^ 2) * h)
    | (simp [rotateVec]
       linear_combination (v 1 ^ 2 + v 2 ^ 2) * h)

theorem rotateVec_mem {a b : Fin 3} (hab : a ≠ b) (θ : ℝ) (p : S2) :
    rotateVec a b θ p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_sphere_zero_iff_norm.2 ((norm_rotateVec hab θ p.1).trans (mem_sphere_zero_iff_norm.1 p.2))

/-- The rotation of the sphere. -/
def rotate (a b : Fin 3) (hab : a ≠ b) (θ : ℝ) (p : S2) : S2 :=
  ⟨rotateVec a b θ p.1, rotateVec_mem hab θ p⟩

theorem rotate_neg (a b : Fin 3) (hab : a ≠ b) (θ : ℝ)
    (p : S2) :
    rotate a b hab (-θ) (rotate a b hab θ p) = p := by
  have h := Real.sin_sq_add_cos_sq θ
  refine Subtype.ext ?_
  ext i
  simp only [rotate, rotateVec, Real.cos_neg, Real.sin_neg]
  by_cases ha : i = a
  · subst ha
    simp [hab.symm]
    linear_combination p.1 i * h
  · by_cases hb : i = b
    · subst hb
      simp [ha]
      linear_combination p.1 i * h
    · simp [ha, hb]

theorem continuous_rotateVec (a b : Fin 3) :
    Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 3) => rotateVec a b x.1 x.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

theorem continuous_rotate (a b : Fin 3) (hab : a ≠ b) :
    Continuous fun x : ℝ × S2 => rotate a b hab x.1 x.2 :=
  ((continuous_rotateVec a b).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem continuous_rotate_apply (a b : Fin 3) (hab : a ≠ b) (θ : ℝ) :
    Continuous (rotate a b hab θ) :=
  ((continuous_rotateVec a b).comp
    (Continuous.prodMk_right θ |>.comp continuous_subtype_val)).subtype_mk _

/-- A rotation as a homeomorphism. -/
def rotateHomeo (a b : Fin 3) (hab : a ≠ b) (θ : ℝ) :
    S2 ≃ₜ S2 where
  toFun := rotate a b hab θ
  invFun := rotate a b hab (-θ)
  left_inv := rotate_neg a b hab θ
  right_inv p := by simpa using rotate_neg a b hab (-θ) p
  continuous_toFun := continuous_rotate_apply a b hab θ
  continuous_invFun := continuous_rotate_apply a b hab (-θ)

theorem preserves_rotateHomeo (a b : Fin 3) (hab : a ≠ b) (θ : ℝ) :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation (rotateHomeo a b hab θ) := by
  have hF : Continuous fun p : I × S2 => rotate a b hab ((p.1 : ℝ) * θ) p.2 :=
    (continuous_rotate a b hab).comp
      (f := fun p : I × S2 => (((p.1 : ℝ) * θ), p.2)) (by fun_prop)
  have h := Surface.homeomorphPreserves_of_isotopy
    (o := (ClosedOrientedManifold.sphere 2).orientation)
    (F := fun t : I => rotateHomeo a b hab ((t : ℝ) * θ)) hF ?_
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  · simpa using h
  · refine Homeomorph.ext fun p => Subtype.ext ?_
    change rotateVec a b (((0 : I) : ℝ) * θ) p.1 = p.1
    ext j
    by_cases h1 : j = a <;> by_cases h2 : j = b <;>
      simp [rotateVec, h1, h2, hab.symm]

/-- The half turn about the first axis. -/
def invert : S2 ≃ₜ S2 :=
  rotateHomeo 1 2 (by decide) Real.pi

/-- The half turn about the last axis. -/
def negate : S2 ≃ₜ S2 :=
  rotateHomeo 0 1 (by decide) Real.pi

theorem preserves_invert : (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
    (ClosedOrientedManifold.sphere 2).orientation invert :=
  preserves_rotateHomeo _ _ _ _

theorem preserves_negate : (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
    (ClosedOrientedManifold.sphere 2).orientation negate :=
  preserves_rotateHomeo _ _ _ _

theorem coe_model (z : ℂ) : (model (z : OnePoint ℂ)).1 =
    (1 + Complex.normSq z)⁻¹ • !₂[2 * z.re, 2 * z.im, 1 - Complex.normSq z] := by
  rw [model_coe]
  change vec (Surface.CircleDomain.planeEquiv z) = _
  ext i
  fin_cases i <;>
    simp [vec, Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply,
      Complex.normSq_apply] <;> ring_nf <;> simp

theorem coe_model_infty : (model OnePoint.infty).1 = !₂[0, 0, -1] :=
  rfl

theorem invert_model {z : ℂ} (hz : z ≠ 0) :
    invert (model (z : OnePoint ℂ)) = model ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  refine Subtype.ext ?_
  rw [coe_model]
  have h := Complex.normSq_pos.2 hz
  ext i
  fin_cases i <;> simp [invert, rotateHomeo, rotate, rotateVec, coe_model] <;> field_simp <;> ring

theorem invert_model_zero : invert (model ((0 : ℂ) : OnePoint ℂ)) = model OnePoint.infty := by
  refine Subtype.ext ?_
  rw [coe_model_infty]
  ext i
  fin_cases i <;> simp [invert, rotateHomeo, rotate, rotateVec, coe_model]

theorem invert_model_infty : invert (model OnePoint.infty) = model ((0 : ℂ) : OnePoint ℂ) := by
  refine Subtype.ext ?_
  rw [coe_model]
  ext i
  fin_cases i <;> simp [invert, rotateHomeo, rotate, rotateVec, coe_model_infty]

theorem negate_model (z : ℂ) :
    negate (model (z : OnePoint ℂ)) = model ((-z : ℂ) : OnePoint ℂ) := by
  refine Subtype.ext ?_
  rw [coe_model]
  ext i
  fin_cases i <;> simp [negate, rotateHomeo, rotate, rotateVec, coe_model]

theorem negate_model_infty : negate (model OnePoint.infty) = model OnePoint.infty := by
  refine Subtype.ext ?_
  rw [coe_model_infty]
  ext i
  fin_cases i <;> simp [negate, rotateHomeo, rotate, rotateVec, coe_model_infty]

/-- The height of a point of the sphere. -/
def height (p : S2) : ℝ :=
  p.1 2

theorem continuous_height : Continuous height :=
  (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val

theorem height_model_infty : height (model OnePoint.infty) = -1 := by
  simp [height, coe_model_infty]

theorem height_model (z : ℂ) :
    height (model (z : OnePoint ℂ)) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
  simp [height, coe_model, Complex.sq_norm, div_eq_inv_mul]

theorem height_model_nonneg (z : ℂ) : 0 ≤ height (model (z : OnePoint ℂ)) ↔ ‖z‖ ≤ 1 := by
  rw [height_model, le_div_iff₀ (by positivity), zero_mul, sub_nonneg, sq_le_one_iff₀
    (norm_nonneg z)]

theorem height_model_pos (z : ℂ) : 0 < height (model (z : OnePoint ℂ)) ↔ ‖z‖ < 1 := by
  rw [height_model, lt_div_iff₀ (by positivity), zero_mul, sub_pos, sq_lt_one_iff₀
    (norm_nonneg z)]

theorem height_invert (p : S2) :
    height (invert p) = -height p := by
  simp [height, invert, rotateHomeo, rotate, rotateVec]

theorem height_negate (p : S2) :
    height (negate p) = height p := by
  simp [height, negate, rotateHomeo, rotate, rotateVec]

end BordismB.StereoSphere
