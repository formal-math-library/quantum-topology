/-
An explicit surgery on an unknotted circle in four-space.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.PlanarDomain.Polar
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Surgery on the unit circle of the `(z₂, z₃)`-plane

The coordinates `X = (|z|² - 1, 2 z₀, 2 z₁)`, `Y = (2 z₂, 2 z₃)` are those of the stereographic
projection of the four-sphere, up to a positive factor.  Outside the circle `X = 0` the pair of
directions `(X / |X|, Y / |X|)` identifies `ℝ⁴` with `S² × S²` without a sphere and a point.

## Main definitions

* `Manifold.CircleSurgery.modelMap`: the identification.
* `Manifold.CircleSurgery.torusChart`: the tube of the circle, `ℝ³ × S¹ → ℝ⁴`.
* `Manifold.CircleSurgery.sphereChart`: the tube of the removed sphere, `S² × ℝ² → S² × S²`.
-/

open Set Function Metric Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold.CircleSurgery

/-- The three coordinates which vanish on the circle. -/
def axisCoord (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) := !₂[‖z‖ ^ 2 - 1, 2 * z 0, 2 * z 1]

/-- The two coordinates along the plane of the circle. -/
def planeCoord (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) := !₂[2 * z 2, 2 * z 3]

/-- The positive number whose vanishing says that `(a, b)` lies on the ray through the pole. -/
def denom (a : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 2)) :
    ℝ := √(‖a‖ ^ 2 + ‖b‖ ^ 2) - a 0

/-- The stereographic projection on pairs of coordinates. -/
def project (a : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) := (denom a b)⁻¹ • !₂[a 1, a 2, b 0, b 1]

/-- The inverse stereographic projection of the plane onto the two-sphere without the south
pole. -/
def toSphere (q : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Schoenflies.sphereRetraction 2 !₂[2 * q 0, 2 * q 1, 1 - ‖q‖ ^ 2]

/-- The stereographic projection from the south pole. -/
def toPlane (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 2) :=
    (1 + (v : EuclideanSpace ℝ (Fin 3)) 2)⁻¹ •
    !₂[(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1]

/-- The axis coordinates are smooth. -/
theorem contDiff_axisCoord : ContDiff ℝ ∞ axisCoord := by
  unfold axisCoord
  rw [contDiff_piLp]
  intro i
  have h : ∀ j, ContDiff ℝ ∞ fun z :
      (EuclideanSpace ℝ (Fin 4)) => z j := fun j => contDiff_piLp_apply 2
  fin_cases i
  · exact (contDiff_norm_sq ℝ).sub contDiff_const
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const.mul (h 1)

/-- The plane coordinates are smooth. -/
theorem contDiff_planeCoord : ContDiff ℝ ∞ planeCoord := by
  unfold planeCoord
  rw [contDiff_piLp]
  intro i
  have h : ∀ j, ContDiff ℝ ∞ fun z :
      (EuclideanSpace ℝ (Fin 4)) => z j := fun j => contDiff_piLp_apply 2
  fin_cases i
  · exact contDiff_const.mul (h 2)
  · exact contDiff_const.mul (h 3)

/-- The square norm in the plane, in coordinates. -/
theorem norm_sq_fin_two (b : EuclideanSpace ℝ (Fin 2)) : ‖b‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The square norm in space, in coordinates. -/
theorem norm_sq_fin_three (a : EuclideanSpace ℝ (Fin 3)) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The square norm in four-space, in coordinates. -/
theorem norm_sq_fin_four (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

/-- The square norms of the two groups of coordinates add up to `(‖z‖² + 1)²`. -/
theorem norm_sq_coords (z : EuclideanSpace ℝ (Fin 4)) :
    ‖axisCoord z‖ ^ 2 + ‖planeCoord z‖ ^ 2 = (‖z‖ ^ 2 + 1) ^ 2 := by
  rw [norm_sq_fin_two, norm_sq_fin_three]
  simp only [axisCoord, planeCoord]
  simp
  linear_combination -4 * norm_sq_fin_four z

/-- The circle lies on the unit sphere. -/
theorem norm_eq_one_of_axisCoord {z : EuclideanSpace ℝ (Fin 4)} (h : axisCoord z = 0) :
    ‖z‖ = 1 := by
  have h0 := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 0) h
  simp [axisCoord] at h0
  nlinarith [norm_nonneg z]

/-- Points off the unit sphere are off the circle. -/
theorem axisCoord_ne_zero {z : EuclideanSpace ℝ (Fin 4)} (h : ‖z‖ ≠ 1) : axisCoord z ≠ 0 :=
  fun h0 => h (norm_eq_one_of_axisCoord h0)

/-- The denominator of the coordinates of a point is two. -/
theorem denom_coords (z : EuclideanSpace ℝ (Fin 4)) : denom (axisCoord z) (planeCoord z) = 2 := by
  rw [denom, norm_sq_coords, Real.sqrt_sq (by positivity)]
  simp [axisCoord]
  ring

/-- The projection of the coordinates of a point is the point. -/
theorem project_coords (z : EuclideanSpace ℝ (Fin 4)) :
    project (axisCoord z) (planeCoord z) = z := by
  rw [project, denom_coords]
  ext i
  fin_cases i <;> simp [axisCoord, planeCoord]

/-- The denominator is non-negative. -/
theorem denom_nonneg (a : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ denom a b := by
  rw [denom, sub_nonneg]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [norm_sq_fin_three a, sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg ‖b‖]

/-- The denominator is positively homogeneous. -/
theorem denom_smul {c : ℝ} (hc : 0 ≤ c) (a : EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 2)) :
    denom (c • a) (c • b) = c * denom a b := by
  rw [denom, denom, norm_smul, norm_smul, Real.norm_of_nonneg hc,
    show (c * ‖a‖) ^ 2 + (c * ‖b‖) ^ 2 = c ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simp
  ring

/-- The projection is invariant under positive scaling. -/
theorem project_smul {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 2)) :
    project (c • a) (c • b) = project a b := by
  rw [project, project, denom_smul hc.le,
    show (!₂[(c • a) 1, (c • a) 2, (c • b) 0, (c • b) 1] : EuclideanSpace ℝ (Fin 4)) =
        c • !₂[a 1, a 2, b 0, b 1] by
      ext i; fin_cases i <;> simp,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The coordinates of a projection are the given pair up to a positive factor. -/
theorem coords_project {a : EuclideanSpace ℝ (Fin 3)} {b : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < denom a b) :
    axisCoord (project a b) = (2 / denom a b) • a ∧
      planeCoord (project a b) = (2 / denom a b) • b := by
  have hs : √(‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn : ‖(!₂[a 1, a 2, b 0, b 1] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
      denom a b * (denom a b + 2 * a 0) := by
    rw [norm_sq_fin_four]
    simp only [denom]
    simp
    linear_combination -hs - norm_sq_fin_three a - norm_sq_fin_two b
  constructor
  · ext i
    fin_cases i
    · simp only [axisCoord, project, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg h.le, hn]
      simp
      field_simp
      ring
    · simp [axisCoord, project]
      ring
    · simp [axisCoord, project]
      ring
  · ext i
    fin_cases i <;> simp [planeCoord, project] <;> ring

/-- The projection is smooth where the denominator is positive. -/
theorem contDiffAt_project {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)}
    (h : 0 < denom p.1 p.2) :
    ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 2)) => project p.1
        p.2) p := by
  have hne : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by
    intro h0
    rw [denom, h0, Real.sqrt_zero] at h
    nlinarith [norm_sq_fin_three p.1, sq_nonneg (p.1 1), sq_nonneg (p.1 2), sq_nonneg ‖p.2‖]
  have h3 : ∀ j, ContDiff ℝ ∞ fun a :
      (EuclideanSpace ℝ (Fin 3)) => a j := fun j => contDiff_piLp_apply 2
  have h2 : ∀ j, ContDiff ℝ ∞ fun b :
      (EuclideanSpace ℝ (Fin 2)) => b j := fun j => contDiff_piLp_apply 2
  have hd : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 2)) => denom
      p.1 p.2) p := by
    have hs : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 2)) => ‖p.1‖
        ^ 2 + ‖p.2‖ ^ 2) p :=
      (contDiffAt_fst.norm_sq ℝ).add (contDiffAt_snd.norm_sq ℝ)
    exact (hs.sqrt hne).sub ((h3 0).comp contDiff_fst).contDiffAt
  refine (hd.inv h.ne').smul ?_
  · refine ContDiff.contDiffAt ?_
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact (h3 1).comp contDiff_fst
    · exact (h3 2).comp contDiff_fst
    · exact (h2 0).comp contDiff_snd
    · exact (h2 1).comp contDiff_snd

/-- The coordinates of a point of the sphere have square sum one. -/
theorem coe_sphere_norm (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (v : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
    (v : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  rw [← norm_sq_fin_three, norm_eq_of_mem_sphere, one_pow]

/-- The retraction to the sphere is invariant under positive scaling. -/
theorem retraction_smul {c : ℝ} (hc : 0 < c) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    Schoenflies.sphereRetraction 2 (c • a) = Schoenflies.sphereRetraction 2 a := by
  refine Subtype.ext ?_
  rw [Schoenflies.coe_sphereRetraction (smul_ne_zero hc.ne' ha),
    Schoenflies.coe_sphereRetraction ha, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The retraction fixes the sphere. -/
theorem retraction_coe (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Schoenflies.sphereRetraction 2 (u : EuclideanSpace ℝ (Fin 3)) = u := by
  refine Subtype.ext ?_
  rw [Schoenflies.coe_sphereRetraction (ne_zero_of_mem_unit_sphere u), norm_eq_of_mem_sphere,
    inv_one, one_smul]

/-- The norm of the vector which defines the inverse stereographic projection. -/
theorem toSphereVector_norm (q : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[2 * q 0, 2 * q 1, 1 - ‖q‖ ^ 2] : EuclideanSpace ℝ (Fin 3))‖ = 1 + ‖q‖ ^ 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_three]
  simp
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  linear_combination -4 * norm_sq_fin_two q

/-- The vector which defines the inverse stereographic projection is not zero. -/
theorem toSphereVector_ne_zero (q : EuclideanSpace ℝ (Fin 2)) :
    (!₂[2 * q 0, 2 * q 1, 1 - ‖q‖ ^ 2] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  rw [← norm_ne_zero_iff, toSphereVector_norm]
  positivity

/-- The inverse stereographic projection, in coordinates. -/
theorem coe_toSphere (q : EuclideanSpace ℝ (Fin 2)) :
    (toSphere q : EuclideanSpace ℝ (Fin 3)) =
        (1 + ‖q‖ ^ 2)⁻¹ • !₂[2 * q 0, 2 * q 1, 1 - ‖q‖ ^ 2] := by
  rw [toSphere, Schoenflies.coe_sphereRetraction (toSphereVector_ne_zero q), toSphereVector_norm]

/-- The height of an inverse stereographic projection. -/
theorem toSphere_third (q : EuclideanSpace ℝ (Fin 2)) :
    1 + (toSphere q : EuclideanSpace ℝ (Fin 3)) 2 = 2 / (1 + ‖q‖ ^ 2) := by
  have : 1 + ‖q‖ ^ 2 ≠ 0 := by positivity
  rw [coe_toSphere]
  simp
  field_simp
  ring

/-- The inverse stereographic projection misses the south pole. -/
theorem toSphere_third_ne (q : EuclideanSpace ℝ (Fin 2)) :
    (toSphere q : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := fun h => by
  have h' := toSphere_third q
  rw [h, add_neg_cancel] at h'
  exact (div_pos two_pos (by positivity : 0 < 1 + ‖q‖ ^ 2)).ne h'

/-- The stereographic projection is left inverse to its inverse. -/
theorem toPlane_toSphere (q : EuclideanSpace ℝ (Fin 2)) : toPlane (toSphere q) = q := by
  have : 1 + ‖q‖ ^ 2 ≠ 0 := by positivity
  rw [toPlane, toSphere_third, coe_toSphere]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- Off the south pole the height exceeds `-1`. -/
theorem one_add_third_pos {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) : 0 < 1 + (v : EuclideanSpace ℝ (Fin 3)) 2 := by
  rcases lt_or_gt_of_ne hv with h | h
  · nlinarith [coe_sphere_norm v, sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 0), sq_nonneg
        ((v : EuclideanSpace ℝ (Fin 3)) 1)]
  · linarith

/-- The square norm of a stereographic projection. -/
theorem norm_sq_toPlane {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) :
    ‖toPlane v‖ ^ 2 = (1 - (v : EuclideanSpace ℝ (Fin 3)) 2) /
        (1 + (v : EuclideanSpace ℝ (Fin 3)) 2) := by
  have hp := one_add_third_pos hv
  rw [norm_sq_fin_two]
  simp [toPlane]
  field_simp
  linear_combination coe_sphere_norm v

/-- The stereographic projection is right inverse to its inverse off the south pole. -/
theorem toSphere_toPlane {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) : toSphere (toPlane v) = v := by
  have hp := one_add_third_pos hv
  refine Subtype.ext ?_
  rw [coe_toSphere, norm_sq_toPlane hv]
  ext i
  fin_cases i <;> simp [toPlane] <;> field_simp <;> ring

/-- The inverse stereographic projection is smooth. -/
theorem contMDiff_toSphere : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ toSphere :=
    fun q => by
  refine (contMDiffAt_sphereRetraction (toSphereVector_ne_zero q)).comp q ?_
  refine ContDiffAt.contMDiffAt ?_
  refine ContDiff.contDiffAt ?_
  rw [contDiff_piLp]
  intro i
  have h : ∀ j, ContDiff ℝ ∞ fun q :
      (EuclideanSpace ℝ (Fin 2)) => q j := fun j => contDiff_piLp_apply 2
  fin_cases i
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const.mul (h 1)
  · exact contDiff_const.sub (contDiff_norm_sq ℝ)

/-- The stereographic projection is smooth off the south pole. -/
theorem contMDiffAt_toPlane {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ toPlane v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have h : ∀ j, ContDiff ℝ ∞ fun a :
      (EuclideanSpace ℝ (Fin 3)) => a j := fun j => contDiff_piLp_apply 2
  have h1 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 3) => (1 + a 2)⁻¹ •
      (!₂[a 0, a 1] : EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 3)) := by
    refine ((contDiffAt_const.add (h 2).contDiffAt).inv (one_add_third_pos hv).ne').smul ?_
    refine ContDiff.contDiffAt ?_
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
  exact h1.contMDiffAt.comp v contMDiff_coe_sphere.contMDiffAt

/-- The negation of one coordinate of space. -/
def negCoord (i : Fin 3) : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The coordinates of the negation of one coordinate. -/
theorem negCoord_apply (i : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    negCoord i a j = if j = i then -a j else a j := by
  simp only [negCoord, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> rfl

/-- The sphere reflected in a coordinate plane. -/
def flipSphere (i : Fin 3) :
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  ⟨sphereEquiv (negCoord i), (contMDiff_sphereEquiv (n := 2) _).of_le le_top,
    (contMDiff_sphereEquiv (n := 2) (negCoord i).symm).of_le le_top⟩

/-- The reflection of the sphere is that of space. -/
theorem coe_flipSphere (i : Fin 3) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (flipSphere i v : EuclideanSpace ℝ (Fin 3)) = negCoord i v := rfl

/-- The reflection of the sphere is an involution. -/
theorem flipSphere_flipSphere (i : Fin 3) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    flipSphere i (flipSphere i v) = v := by
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [coe_flipSphere, negCoord_apply, coe_flipSphere, negCoord_apply]
  split <;> simp

/-- Inversion of the plane is reflection of the sphere in the equator. -/
theorem flipSphere_toSphere {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    flipSphere 2 (toSphere ((‖q‖ ^ 2)⁻¹ • q)) = toSphere q := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [coe_flipSphere, negCoord_apply, coe_toSphere, coe_toSphere, norm_smul, norm_inv, norm_pow,
    norm_norm]
  fin_cases j <;> simp <;> field_simp <;> ring

/-- The identification of `ℝ⁴` without the circle with `S² × S²` without a sphere and a point. -/
def modelMap (z : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Schoenflies.sphereRetraction 2 (axisCoord z), toSphere (‖axisCoord z‖⁻¹ • planeCoord z))

/-- Its inverse. -/
def modelInv (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    : EuclideanSpace ℝ (Fin 4) := project p.1 (toPlane p.2)

/-- The image of `modelMap`. -/
def modelTarget : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 ∧ 0 < denom p.1 (toPlane p.2)}

/-- The identification is injective off the circle, with the given inverse. -/
theorem modelInv_modelMap {z : EuclideanSpace ℝ (Fin 4)} (hz : axisCoord z ≠ 0) :
    modelInv (modelMap z) = z := by
  show project (Schoenflies.sphereRetraction 2 (axisCoord z) : EuclideanSpace ℝ (Fin 3))
      (toPlane (toSphere _)) = z
  rw [toPlane_toSphere, Schoenflies.coe_sphereRetraction hz,
    project_smul (inv_pos.2 (norm_pos_iff.2 hz)), project_coords]

/-- The identification lands in its image. -/
theorem modelMap_mem {z : EuclideanSpace ℝ (Fin 4)} (hz : axisCoord z ≠ 0) :
    modelMap z ∈ modelTarget := by
  refine ⟨toSphere_third_ne _, ?_⟩
  show 0 < denom (Schoenflies.sphereRetraction 2 (axisCoord z) : EuclideanSpace ℝ (Fin 3))
      (toPlane (toSphere _))
  rw [toPlane_toSphere, Schoenflies.coe_sphereRetraction hz, denom_smul (by positivity),
    denom_coords]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hz)) two_pos

/-- The inverse lands off the circle. -/
theorem axisCoord_modelInv {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∈ modelTarget) : axisCoord (modelInv p) ≠ 0 := by
  rw [modelInv, (coords_project hp.2).1]
  exact smul_ne_zero (div_pos two_pos hp.2).ne' (ne_zero_of_mem_unit_sphere p.1)

/-- The inverse is a right inverse on the image. -/
theorem modelMap_modelInv {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∈ modelTarget) : modelMap (modelInv p) = p := by
  have hc : 0 < 2 / denom p.1 (toPlane p.2) := div_pos two_pos hp.2
  refine Prod.ext ?_ ?_
  · show Schoenflies.sphereRetraction 2 (axisCoord _) = _
    rw [modelInv, (coords_project hp.2).1, retraction_smul hc (ne_zero_of_mem_unit_sphere p.1),
      retraction_coe]
  · show toSphere _ = _
    rw [modelInv, (coords_project hp.2).1, (coords_project hp.2).2, norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul, toSphere_toPlane hp.1]

/-- The image of the identification is open. -/
theorem isOpen_modelTarget : IsOpen modelTarget := by
  have h2 : Continuous fun p :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
      (p.2 : EuclideanSpace ℝ (Fin 3)) 2 :=
    (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_snd)
  have ho : IsOpen {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) | (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1} :=
      isOpen_ne_fun h2 continuous_const
  have hc : ContinuousOn (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => denom p.1 (toPlane p.2))
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) |
          (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1} := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    have h : ContinuousAt (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => toPlane p.2) p :=
      ((contMDiffAt_toPlane hp).continuousAt).comp continuous_snd.continuousAt
    have h0 : ContinuousAt (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => (p.1 : EuclideanSpace ℝ (Fin 3))) p :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    exact ((h0.norm.pow 2).add (h.norm.pow 2)).sqrt.sub
      (((PiLp.continuous_apply 2 _ 0).continuousAt).comp h0)
  exact hc.isOpen_inter_preimage ho isOpen_Ioi

/-- The complement of the circle is open. -/
theorem isOpen_axisCoord_ne : IsOpen {z : (EuclideanSpace ℝ (Fin 4)) | axisCoord z ≠ 0} :=
  isOpen_ne_fun contDiff_axisCoord.continuous continuous_const

/-- The identification is smooth off the circle. -/
theorem contMDiffAt_modelMap {z : EuclideanSpace ℝ (Fin 4)} (hz : axisCoord z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ modelMap z := by
  refine ((contMDiffAt_sphereRetraction hz).comp z
    contDiff_axisCoord.contDiffAt.contMDiffAt).prodMk (contMDiff_toSphere.contMDiffAt.comp z ?_)
  exact (((contDiffAt_norm ℝ hz).comp z contDiff_axisCoord.contDiffAt).inv
    (norm_ne_zero_iff.2 hz)).smul contDiff_planeCoord.contDiffAt |>.contMDiffAt

/-- The inverse is smooth on the image. -/
theorem contMDiffAt_modelInv {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∈ modelTarget) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ modelInv p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  refine (contDiffAt_project (p := ((p.1 : EuclideanSpace ℝ (Fin 3)), toPlane p.2))
      hp.2).contMDiffAt.comp p
    (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => ((p.1 : EuclideanSpace ℝ (Fin 3)), toPlane
        p.2)) ?_
  have h : ContMDiffAt ((𝓡 2).prod (𝓡 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          => ((p.1 : EuclideanSpace ℝ (Fin 3)), toPlane p.2)) p :=
    ((contMDiff_coe_sphere.contMDiffAt).comp p contMDiffAt_fst).prodMk
      ((contMDiffAt_toPlane hp.1).comp p contMDiffAt_snd)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

/-- The identification as a partial diffeomorphism. -/
def modelDiffeo : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2))
    (EuclideanSpace ℝ (Fin 4)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ where
  toFun := modelMap
  invFun := modelInv
  source := {z | axisCoord z ≠ 0}
  target := modelTarget
  map_source' _ hz := modelMap_mem hz
  map_target' _ hp := axisCoord_modelInv hp
  left_inv' _ hz := modelInv_modelMap hz
  right_inv' _ hp := modelMap_modelInv hp
  open_source := isOpen_axisCoord_ne
  open_target := isOpen_modelTarget
  contMDiffOn_toFun := fun _ hz => (contMDiffAt_modelMap hz).contMDiffWithinAt
  contMDiffOn_invFun := fun _ hp => (contMDiffAt_modelInv hp).contMDiffWithinAt

/-- The identification is a local diffeomorphism off the circle. -/
theorem isLocalDiffeomorphAt_modelMap {z : EuclideanSpace ℝ (Fin 4)} (hz : axisCoord z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ modelMap z :=
  ⟨modelDiffeo, hz, fun _ _ => rfl⟩

/-- The identification is injective off the circle. -/
theorem injOn_modelMap : InjOn modelMap {z | axisCoord z ≠ 0} := fun z hz w hw h => by
  rw [← modelInv_modelMap hz, h, modelInv_modelMap hw]

/-- The inversion of four-space in the unit sphere. -/
theorem inversion_fin_four (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanGeometry.inversion 0 1 y = (‖y‖ ^ 2)⁻¹ • y := by
  simp [EuclideanGeometry.inversion, dist_eq_norm]

/-- The coordinates of an inverted point. -/
theorem coords_inversion {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) :
    axisCoord (EuclideanGeometry.inversion 0 1 y) = (‖y‖ ^ 2)⁻¹ • negCoord 0 (axisCoord y) ∧
      planeCoord (EuclideanGeometry.inversion 0 1 y) = (‖y‖ ^ 2)⁻¹ • planeCoord y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  rw [inversion_fin_four]
  constructor
  · refine PiLp.ext fun j => ?_
    rw [PiLp.smul_apply, negCoord_apply]
    fin_cases j
    · simp [axisCoord, norm_smul]
      field_simp
    · simp [axisCoord]
      ring
    · simp [axisCoord]
      ring
  · ext j
    fin_cases j <;> simp [planeCoord] <;> ring

/-- The same identification read at infinity: the disc at the missing point. -/
def poleMap (y : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (flipSphere 0 (modelMap y).1, (modelMap y).2)

/-- The identification after inversion is the map at the pole. -/
theorem modelMap_inversion {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) (h : axisCoord y ≠ 0) :
    modelMap (EuclideanGeometry.inversion 0 1 y) = poleMap y := by
  have hc : 0 < (‖y‖ ^ 2)⁻¹ := by
    have := norm_pos_iff.2 hy
    positivity
  have hne : negCoord 0 (axisCoord y) ≠ 0 := fun e =>
    h ((negCoord 0).injective (e.trans (map_zero _).symm))
  rw [modelMap, (coords_inversion hy).1, (coords_inversion hy).2, retraction_smul hc hne,
    norm_smul, Real.norm_of_nonneg hc.le, LinearIsometryEquiv.norm_map, smul_smul]
  refine Prod.ext ?_ ?_
  · refine Subtype.ext ?_
    rw [Schoenflies.coe_sphereRetraction hne, LinearIsometryEquiv.norm_map]
    show _ = negCoord 0 (Schoenflies.sphereRetraction 2 (axisCoord y) : EuclideanSpace ℝ (Fin 3))
    rw [Schoenflies.coe_sphereRetraction h, map_smul]
  · show toSphere _ = toSphere _
    congr 1
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The map at the pole is a local diffeomorphism off the circle. -/
theorem isLocalDiffeomorphAt_poleMap {y : EuclideanSpace ℝ (Fin 4)} (hy : axisCoord y ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ poleMap y :=
  IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_modelMap hy)
    (((flipSphere 0).prodCongr (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∞)).isLocalDiffeomorph _)

/-- The map at the pole is injective off the circle. -/
theorem injOn_poleMap : InjOn poleMap {y | axisCoord y ≠ 0} := fun _ hz _ hw h =>
  injOn_modelMap hz hw (Prod.ext ((flipSphere 0).injective (Prod.ext_iff.1 h).1)
    (Prod.ext_iff.1 h).2)

/-- The value of the map at the pole at the origin. -/
theorem poleMap_zero : (((poleMap 0).1 : EuclideanSpace ℝ (Fin 3)) 0 = 1) ∧ toPlane (poleMap 0).2 =
    0 := by
  have h : axisCoord (0 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := axisCoord_ne_zero (by simp)
  constructor
  · show negCoord 0 (Schoenflies.sphereRetraction 2 (axisCoord 0) : EuclideanSpace ℝ (Fin 3)) 0 = 1
    have hn : ‖axisCoord (0 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_three]
      simp [axisCoord]
    rw [negCoord_apply, Schoenflies.coe_sphereRetraction h, hn]
    simp [axisCoord]
  · show toPlane (toSphere _) = 0
    rw [toPlane_toSphere]
    ext j
    fin_cases j <;> simp [planeCoord]

/-- Off the removed sphere the image of `modelMap` misses only the centre of the disc at
infinity. -/
theorem mem_modelTarget_iff {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    p ∈ modelTarget ↔ (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 ∧ p ≠ poleMap 0 := by
  refine ⟨fun hp => ⟨hp.1, fun e => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  · have h := hp.2
    rw [e, denom, poleMap_zero.2, norm_zero, norm_eq_of_mem_sphere, poleMap_zero.1] at h
    norm_num at h
  · refine lt_of_le_of_ne (denom_nonneg _ _) fun e => h2 ?_
    rw [denom, eq_comm, sub_eq_zero, norm_eq_of_mem_sphere] at e
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 ^ 2 + ‖toPlane p.2‖ ^ 2 by positivity)
    rw [e] at hs
    have hp1 := coe_sphere_norm p.1
    have h0 : 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 0 := e ▸ Real.sqrt_nonneg _
    have hb : ‖toPlane p.2‖ ^ 2 = 0 ∧ (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 ∧
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 0 :=
      ⟨by nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 1),
          sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2)],
        by nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2), sq_nonneg ‖toPlane p.2‖],
        by nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 1), sq_nonneg ‖toPlane p.2‖]⟩
    refine Prod.ext (Subtype.ext (PiLp.ext fun j => ?_)) ?_
    · have hq := coe_sphere_norm (poleMap 0).1
      have e0 : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by nlinarith
      fin_cases j
      · simpa [poleMap_zero.1] using e0
      · have : ((poleMap 0).1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
          rw [poleMap_zero.1] at hq
          nlinarith [sq_nonneg (((poleMap 0).1 : EuclideanSpace ℝ (Fin 3)) 2)]
        simpa [this] using hb.2.1
      · have : ((poleMap 0).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
          rw [poleMap_zero.1] at hq
          nlinarith [sq_nonneg (((poleMap 0).1 : EuclideanSpace ℝ (Fin 3)) 1)]
        simpa [this] using hb.2.2
    · rw [← toSphere_toPlane h1, ← toSphere_toPlane (v := (poleMap 0).2)
        (modelMap_mem (z := 0) (axisCoord_ne_zero (by simp))).1]
      exact congrArg toSphere ((norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hb.1)).trans
        poleMap_zero.2.symm)

/-- The plane coordinates of a point of the circle. -/
def circleVector (θ : Circle) :
    EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr (θ : ℂ)

/-- The points of the circle have norm one. -/
theorem norm_circleVector (θ : Circle) : ‖circleVector θ‖ = 1 := by
  rw [circleVector, LinearIsometryEquiv.norm_map, Circle.norm_coe]

/-- The plane coordinates of the circle are smooth. -/
theorem contMDiff_circleVector : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ circleVector :=
  Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The denominator is positive along the tube of the circle. -/
theorem denom_circle_pos (a : EuclideanSpace ℝ (Fin 3)) (θ : Circle) :
    0 < denom a (circleVector θ) := by
  rw [denom, sub_pos, norm_circleVector]
  refine lt_of_le_of_lt (le_abs_self _) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (by nlinarith [norm_sq_fin_three a, sq_nonneg (a 1), sq_nonneg (a 2)])

/-- The tube of the circle. -/
def torusChart (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    EuclideanSpace ℝ (Fin 4) := project p.1 (circleVector p.2)

/-- The inverse of the tube of the circle. -/
def torusInv (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × Circle :=
  (‖planeCoord z‖⁻¹ • axisCoord z,
    PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm (planeCoord z)))

/-- The tube of the circle avoids the axis. -/
theorem planeCoord_torusChart (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    planeCoord (torusChart p) ≠ 0 := by
  rw [torusChart, (coords_project (denom_circle_pos p.1 p.2)).2]
  refine smul_ne_zero (div_pos two_pos (denom_circle_pos p.1 p.2)).ne' ?_
  rw [← norm_ne_zero_iff, norm_circleVector]
  exact one_ne_zero

/-- The inverse of the tube is a left inverse. -/
theorem torusInv_torusChart (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    torusInv (torusChart p) = p := by
  have hc : 0 < 2 / denom p.1 (circleVector p.2) := div_pos two_pos (denom_circle_pos p.1 p.2)
  rw [torusInv, torusChart, (coords_project (denom_circle_pos p.1 p.2)).1,
    (coords_project (denom_circle_pos p.1 p.2)).2, norm_smul, norm_circleVector, mul_one,
    Real.norm_of_nonneg hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, map_smul]
  refine Prod.ext rfl ?_
  show PlanarDomain.dir _ = p.2
  rw [circleVector, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul]
  exact PlanarDomain.dir_mul_coe hc p.2

/-- The inverse of the tube is a right inverse off the axis. -/
theorem torusChart_torusInv {z : EuclideanSpace ℝ (Fin 4)} (hz : planeCoord z ≠ 0) :
    torusChart (torusInv z) = z := by
  have hz' : Complex.orthonormalBasisOneI.repr.symm (planeCoord z) ≠ 0 := fun e =>
    hz (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
  have h : circleVector (torusInv z).2 = ‖planeCoord z‖⁻¹ • planeCoord z := by
    show Complex.orthonormalBasisOneI.repr (PlanarDomain.dir _ : ℂ) = _
    rw [PlanarDomain.coe_dir hz', LinearIsometryEquiv.norm_map, div_eq_inv_mul,
      ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]
  rw [torusChart, h]
  show project (_ • _) _ = z
  rw [project_smul (inv_pos.2 (norm_pos_iff.2 hz)), project_coords]

/-- The tube of the circle as a partial diffeomorphism. -/
def torusDiffeo :
    PartialDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 3) × Circle) (EuclideanSpace ℝ (Fin 4)) ∞ where
  toFun := torusChart
  invFun := torusInv
  source := univ
  target := {z | planeCoord z ≠ 0}
  map_source' p _ := planeCoord_torusChart p
  map_target' _ _ := mem_univ _
  left_inv' p _ := torusInv_torusChart p
  right_inv' _ hz := torusChart_torusInv hz
  open_source := isOpen_univ
  open_target := isOpen_ne_fun contDiff_planeCoord.continuous continuous_const
  contMDiffOn_toFun := fun p _ => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contDiffAt_project (p := (p.1, circleVector p.2))
      (denom_circle_pos p.1 p.2)).contMDiffAt.comp p
      (f := fun p : EuclideanSpace ℝ (Fin 3) × Circle => (p.1, circleVector p.2)) ?_
    have h : ContMDiffAt ((𝓡 3).prod (𝓡 1))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (fun p : EuclideanSpace ℝ (Fin 3) × Circle => (p.1, circleVector p.2)) p :=
      contMDiffAt_fst.prodMk (contMDiff_circleVector.contMDiffAt.comp p contMDiffAt_snd)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  contMDiffOn_invFun := fun z hz => by
    have hz' : Complex.orthonormalBasisOneI.repr.symm (planeCoord z) ≠ 0 := fun e =>
      hz (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
    · exact (((contDiffAt_norm ℝ hz).comp z contDiff_planeCoord.contDiffAt).inv
        (norm_ne_zero_iff.2 hz)).smul contDiff_axisCoord.contDiffAt |>.contMDiffAt
    · exact (PlanarDomain.contMDiffAt_dir hz').comp z
        ((Complex.orthonormalBasisOneI.repr.symm.contDiff.comp
          contDiff_planeCoord).contDiffAt.contMDiffAt)

/-- The tube of the circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusChart :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ torusChart := fun p =>
  ⟨torusDiffeo, mem_univ p, fun _ _ => rfl⟩

/-- The tube of the circle is injective. -/
theorem injective_torusChart : Injective torusChart :=
  LeftInverse.injective torusInv_torusChart

/-- The tube of the circle covers the complement of the axis. -/
theorem range_torusChart : range torusChart = {z | planeCoord z ≠ 0} :=
  subset_antisymm (range_subset_iff.2 planeCoord_torusChart)
    fun _ hz => ⟨_, torusChart_torusInv hz⟩

/-- The circle is the core of its tube. -/
theorem axisCoord_torusChart_eq_zero_iff {p : EuclideanSpace ℝ (Fin 3) × Circle} :
    axisCoord (torusChart p) = 0 ↔ p.1 = 0 := by
  rw [torusChart, (coords_project (denom_circle_pos p.1 p.2)).1, smul_eq_zero]
  exact or_iff_right (div_pos two_pos (denom_circle_pos p.1 p.2)).ne'

/-- The circle lies in its tube. -/
theorem mem_range_of_axisCoord_eq_zero {z : EuclideanSpace ℝ (Fin 4)} (h : axisCoord z = 0) :
    z ∈ range torusChart := by
  rw [range_torusChart]
  intro h'
  have h2 := norm_sq_coords z
  rw [h, h', norm_zero, norm_zero] at h2
  nlinarith [sq_nonneg ‖z‖]

/-- The tube of the removed sphere. -/
def sphereChart (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (p.1, flipSphere 2 (toSphere p.2))

/-- The tube of the removed sphere as a partial diffeomorphism. -/
def sphereDiffeo :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ where
  toFun := sphereChart
  invFun p := (p.1, toPlane (flipSphere 2 p.2))
  source := univ
  target := {p | (flipSphere 2 p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1}
  map_source' p _ := by
    show (flipSphere 2 (flipSphere 2 (toSphere p.2)) : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1
    rw [flipSphere_flipSphere]
    exact toSphere_third_ne _
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    show (p.1, toPlane (flipSphere 2 (flipSphere 2 (toSphere p.2)))) = p
    rw [flipSphere_flipSphere, toPlane_toSphere]
  right_inv' p hp := by
    show (p.1, flipSphere 2 (toSphere (toPlane (flipSphere 2 p.2)))) = p
    rw [toSphere_toPlane hp, flipSphere_flipSphere]
  open_source := isOpen_univ
  open_target := isOpen_ne_fun ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp
    ((flipSphere 2).continuous.comp continuous_snd))) continuous_const
  contMDiffOn_toFun := (contMDiff_fst.prodMk ((flipSphere 2).contMDiff.comp
    (contMDiff_toSphere.comp contMDiff_snd))).contMDiffOn
  contMDiffOn_invFun := fun p hp => (contMDiffAt_fst.prodMk ((contMDiffAt_toPlane hp).comp p
    ((flipSphere 2).contMDiff.contMDiffAt.comp p contMDiffAt_snd))).contMDiffWithinAt

/-- The tube of the sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sphereChart :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ((𝓡 2).prod (𝓡 2)) ∞
        sphereChart := fun p =>
  ⟨sphereDiffeo, mem_univ p, fun _ _ => rfl⟩

/-- The tube of the sphere is injective. -/
theorem injective_sphereChart : Injective sphereChart := fun _ _ h => by
  have h' := congrArg sphereDiffeo.invFun h
  exact (sphereDiffeo.left_inv' (mem_univ _)).symm.trans (h'.trans
    (sphereDiffeo.left_inv' (mem_univ _)))

/-- The image of the tube of the sphere. -/
theorem range_sphereChart : range sphereChart = {p | (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := by
  have h : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (flipSphere 2 v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 ↔ (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 :=
      fun v => by
    rw [coe_flipSphere, negCoord_apply]
    simp [neg_inj]
  refine subset_antisymm (range_subset_iff.2 fun p => ?_) fun p hp => ?_
  · exact (h _).1 (sphereDiffeo.map_source' (mem_univ p))
  · exact ⟨_, sphereDiffeo.right_inv' ((h _).2 hp)⟩

/-- The two tubes correspond by exchanging the meridians. -/
theorem modelMap_torusChart {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) (θ : Circle) :
    modelMap (torusChart (a, θ)) =
        sphereChart (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ) := by
  have hc : 0 < 2 / denom a (circleVector θ) := div_pos two_pos (denom_circle_pos a θ)
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hne : circleVector θ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_circleVector]
    exact one_ne_zero
  refine Prod.ext ?_ ?_
  · show Schoenflies.sphereRetraction 2 (axisCoord (project a (circleVector θ))) =
        Schoenflies.sphereRetraction 2 a
    rw [(coords_project (denom_circle_pos a θ)).1, retraction_smul hc ha]
  · show toSphere (‖axisCoord (project a (circleVector θ))‖⁻¹ •
        planeCoord (project a (circleVector θ))) = flipSphere 2 (toSphere (‖a‖ • circleVector θ))
    rw [(coords_project (denom_circle_pos a θ)).1, (coords_project (denom_circle_pos a θ)).2,
      norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one,
      ← flipSphere_toSphere (smul_ne_zero hn.ne' hne), flipSphere_flipSphere]
    congr 1
    rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hn.le, smul_smul]
    congr 1
    field_simp

/-- The complement of the circle is preconnected. -/
theorem isPreconnected_axisCoord_ne :
    IsPreconnected {z : (EuclideanSpace ℝ (Fin 4)) | axisCoord z ≠ 0} := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hp : IsPreconnected (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (univ : Set Circle)) :=
    ((isConnected_compl_singleton_of_one_lt_rank (one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; norm_num)) 0).isPreconnected).prod isPreconnected_univ
  have him : torusChart '' (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (univ : Set Circle)) =
      {z | axisCoord z ≠ 0} ∩ {z | planeCoord z ≠ 0} := by
    refine subset_antisymm ?_ fun z hz => ⟨_, ⟨?_, mem_univ _⟩, torusChart_torusInv hz.2⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨fun e => hp.1 (axisCoord_torusChart_eq_zero_iff.1 e), planeCoord_torusChart p⟩
    · exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hz.2)) hz.1
  refine (hp.image torusChart
    isLocalDiffeomorph_torusChart.contMDiff.continuous.continuousOn).subset_closure
    (him.symm ▸ inter_subset_left) ?_
  rw [him]
  have hd : Dense {z : (EuclideanSpace ℝ (Fin 4)) | planeCoord z ≠ 0} := by
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz : planeCoord z = 0
    · refine ⟨z + EuclideanSpace.single 2 (ε / 2), fun e => ?_, ?_⟩
      · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hz
        have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) e
        simp [planeCoord] at h0 h1
        linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, PiLp.norm_single, Real.norm_of_nonneg
          (by linarith)]
        linarith
    · exact ⟨z, hz, by simpa using hε⟩
  exact (hd.open_subset_closure_inter isOpen_axisCoord_ne).trans (by rfl)

end Manifold.CircleSurgery
