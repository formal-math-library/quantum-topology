/-
Smooth maps of the plane as maps of its copy in any universe.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.FactorizationHomology.ModelDisk
import Canon.Lemmas.FactorizationHomology.Orthant
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Maps of the copy of the plane from smooth maps of `ℝ²`

The plane, as a surface, is a copy, in any universe, of `ℝ² = EuclideanSpace ℝ (Fin 2)`.  This
file transports maps of `ℝ²` to the copy and computes with two families of them.

* `ModelDisk.toPlane`, `ModelDisk.ofPlane`: the coordinates of the copy of the plane.
* `ModelDisk.planeMap F`: the map of the copy of the plane given by a map `F` of `ℝ²`; it is
  smooth when `F` is, and its differential is that of `F` (`ModelDisk.mfderiv_planeMap`); it is
  a local diffeomorphism when the Jacobian determinant of `F` does not vanish, and it preserves
  the constant orientations when this determinant is positive.
* `PlaneMap.prod a b`: the map `(x, y) ↦ (a x, b y)`, for instance the reflection
  `(x, y) ↦ (x, -y)`, whose Jacobian determinant is `-1`; `PlaneMap.rot θ`: the rotation by
  `θ`.
-/

universe u

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace FactorizationHomology

namespace ModelDisk

/-- The plane is a model without boundary. -/
instance boundaryless_orthantCorners_empty : (orthantCorners ∅).Boundaryless :=
  ⟨by
    rw [range_orthantCorners]
    ext y
    simp⟩

/-- The point of the plane `ℝ²` under a point of its copy in the universe `u`. -/
def toPlane (x : ModelDisk.{u} (Orthant ∅)) : EuclideanSpace ℝ (Fin 2) :=
  (down x).val

/-- The point of the copy of the plane in the universe `u` over a point of the plane `ℝ²`. -/
def ofPlane (y : EuclideanSpace ℝ (Fin 2)) : ModelDisk.{u} (Orthant ∅) :=
  up ⟨y, fun i hi => absurd hi (Finset.notMem_empty i)⟩

@[simp] theorem toPlane_ofPlane (y : EuclideanSpace ℝ (Fin 2)) : toPlane (ofPlane.{u} y) = y :=
  rfl

@[simp] theorem ofPlane_toPlane (x : ModelDisk.{u} (Orthant ∅)) : ofPlane (toPlane x) = x :=
  rfl

theorem continuous_toPlane :
    Continuous (toPlane : ModelDisk.{u} (Orthant ∅) → EuclideanSpace ℝ (Fin 2)) :=
  Orthant.continuous_val.comp continuous_down

theorem continuous_ofPlane :
    Continuous (ofPlane : EuclideanSpace ℝ (Fin 2) → ModelDisk.{u} (Orthant ∅)) :=
  continuous_up.comp (Continuous.subtype_mk continuous_id _)

/-- The inverse of the model with corners of the plane is the identity. -/
theorem orthantCorners_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    (orthantCorners ∅).symm y = ⟨y, fun i hi => absurd hi (Finset.notMem_empty i)⟩ := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change (if i ∈ (∅ : Finset (Fin 2)) then max (y i) 0 else y i) = y i
  rw [if_neg (Finset.notMem_empty i)]

theorem contMDiff_toPlane (n : WithTop ℕ∞) :
    ContMDiff (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) n
      (toPlane : ModelDisk.{u} (Orthant ∅) → EuclideanSpace ℝ (Fin 2)) :=
  (ModelWithCorners.contMDiff (orthantCorners ∅)).comp (contMDiff_down (orthantCorners ∅) n)

theorem contMDiff_ofPlane (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (orthantCorners ∅) n
      (ofPlane : EuclideanSpace ℝ (Fin 2) → ModelDisk.{u} (Orthant ∅)) := by
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (orthantCorners ∅) n
      (orthantCorners ∅).symm := by
    rw [← contMDiffOn_univ, ← (orthantCorners ∅).range_eq_univ]
    exact ModelWithCorners.contMDiffOn_symm (orthantCorners ∅)
  refine ((contMDiff_up (orthantCorners ∅) n).comp h).congr fun y => ?_
  change ofPlane y = up ((orthantCorners ∅).symm y)
  rw [orthantCorners_symm_apply]
  rfl

/-- The map of the copy of the plane given by a map of the plane `ℝ²`. -/
def planeMap (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : ModelDisk.{u} (Orthant ∅)) : ModelDisk.{u} (Orthant ∅) :=
  ofPlane (F (toPlane x))

@[simp] theorem toPlane_planeMap (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : ModelDisk.{u} (Orthant ∅)) : toPlane (planeMap F x) = F (toPlane x) :=
  rfl

theorem planeMap_injective {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : Function.Injective F) : Function.Injective (planeMap.{u} F) := fun x y h => by
  have h1 : toPlane x = toPlane y := hF (congrArg toPlane h)
  exact congrArg ofPlane h1

theorem contMDiff_planeMap {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {n : WithTop ℕ∞} (hF : ContDiff ℝ n F) :
    ContMDiff (orthantCorners ∅) (orthantCorners ∅) n (planeMap.{u} F) :=
  (contMDiff_ofPlane n).comp (hF.contMDiff.comp (contMDiff_toPlane n))

theorem continuous_planeMap {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : Continuous F) : Continuous (planeMap.{u} F) :=
  continuous_ofPlane.comp (hF.comp continuous_toPlane)

/-- The differential of the map of the copy of the plane given by a map `F` of `ℝ²` is the
derivative of `F`. -/
theorem mfderiv_planeMap {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 1 F) (x : ModelDisk.{u} (Orthant ∅)) :
    mfderiv (orthantCorners ∅) (orthantCorners ∅) (planeMap.{u} F) x =
      fderiv ℝ F (toPlane x) := by
  have hd : MDifferentiableAt (orthantCorners ∅) (orthantCorners ∅) (planeMap.{u} F) x :=
    ((contMDiff_planeMap hF) x).mdifferentiableAt one_ne_zero
  have hw : writtenInExtChartAt (orthantCorners ∅) (orthantCorners ∅) x (planeMap.{u} F) =
      F := by
    funext y
    change F (toPlane (up ((orthantCorners ∅).symm y))) = F y
    rw [orthantCorners_symm_apply]
    rfl
  rw [hd.mfderiv, hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
  rfl

/-- A linear map of the plane with nonzero determinant is bijective. -/
theorem bijective_of_det_ne_zero
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    Function.Bijective A :=
  (LinearEquiv.ofIsUnitDet
    (f := (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (v := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (by
      rw [LinearMap.det_toMatrix]
      exact isUnit_iff_ne_zero.2 h)).bijective

/-- A smooth map of the plane with nowhere vanishing Jacobian determinant gives a local
diffeomorphism of the copy of the plane. -/
theorem isLocalDiffeomorph_planeMap {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ p, LinearMap.det
      (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞ (planeMap.{u} F) := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contMDiff_planeMap hF y) ?_
  rw [mfderiv_planeMap (hF.of_le (by simp))]
  exact bijective_of_det_ne_zero _ (hdet _)

/-- A continuously differentiable map of the plane with positive Jacobian determinant gives an
orientation preserving map of the copy of the plane, for every constant orientation. -/
theorem preserves_planeMap {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 1 F)
    (hdet : ∀ p, 0 < LinearMap.det
      (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (orientation.{u} (orthantCorners ∅) o).Preserves (orientation.{u} (orthantCorners ∅) o)
      (planeMap.{u} F) := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  have hb := bijective_of_det_ne_zero (fderiv ℝ F (toPlane x)) (hdet _).ne'
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective
      (fderiv ℝ F (toPlane x) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hb
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_planeMap hF]
    rfl
  · exact (_root_.Orientation.map_eq_iff_det_pos o A (by simp)).2 (hdet _)

end ModelDisk

namespace PlaneMap

/-- The determinant of the linear map of the plane given by a matrix is that of the matrix. -/
theorem det_toEuclideanCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = M.det := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

theorem toEuclideanCLM_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  change (M.mulVec (WithLp.ofLp v)) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem toEuclideanCLM_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  change (M.mulVec (WithLp.ofLp v)) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Jacobian determinant of the identity of the plane is positive. -/
theorem det_fderiv_id_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [fderiv_id]
  exact (LinearMap.det_id (M := EuclideanSpace ℝ (Fin 2)) (A := ℝ)).symm ▸ one_pos

/-- The map of the plane that applies `a` to the first coordinate and `b` to the second. -/
def prod (a b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a (p 0), b (p 1)]

@[simp] theorem prod_apply_zero (a b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    prod a b p 0 = a (p 0) :=
  rfl

@[simp] theorem prod_apply_one (a b : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    prod a b p 1 = b (p 1) :=
  rfl

theorem prod_id : prod id id = id := by
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i <;> rfl

theorem contDiff_prod {a b : ℝ → ℝ} {n : WithTop ℕ∞} (ha : ContDiff ℝ n a)
    (hb : ContDiff ℝ n b) : ContDiff ℝ n (prod a b) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ha.comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  · exact hb.comp
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

theorem injective_prod {a b : ℝ → ℝ} (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (prod a b) := fun p q h => by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact ha (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
  · exact hb (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)

/-- The derivative of `(x, y) ↦ (a x, b y)` is the diagonal matrix of the derivatives of `a`
and `b`. -/
theorem hasFDerivAt_prod {a b : ℝ → ℝ} {a' b' : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (ha : HasDerivAt a a' (p 0)) (hb : HasDerivAt b b' (p 1)) :
    HasFDerivAt (prod a b)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![a', b'])) p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have h := ha.comp_hasFDerivAt p
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change a' * v 0 =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![a', b']) v 0
    rw [toEuclideanCLM_apply_zero]
    simp
  · have h := hb.comp_hasFDerivAt p
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change b' * v 1 =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![a', b']) v 1
    rw [toEuclideanCLM_apply_one]
    simp

/-- The Jacobian determinant of `(x, y) ↦ (a x, b y)` is the product of the derivatives of
`a` and `b`. -/
theorem det_fderiv_prod {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (p : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (prod a b) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        deriv a (p 0) * deriv b (p 1) := by
  rw [(hasFDerivAt_prod (ha _).hasDerivAt (hb _).hasDerivAt).fderiv, det_toEuclideanCLM,
    Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

/-- The reflection `(x, y) ↦ (x, -y)` of the plane is smooth. -/
theorem contDiff_reflection {n : WithTop ℕ∞} : ContDiff ℝ n (prod id Neg.neg) :=
  contDiff_prod contDiff_id contDiff_neg

/-- The reflection `(x, y) ↦ (x, -y)` of the plane is injective. -/
theorem injective_reflection : Function.Injective (prod id Neg.neg) :=
  injective_prod Function.injective_id neg_injective

/-- The Jacobian determinant of the reflection `(x, y) ↦ (x, -y)` is `-1`. -/
theorem det_fderiv_reflection (p : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (prod id Neg.neg) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  rw [det_fderiv_prod differentiable_id differentiable_neg]
  have h1 : deriv (Neg.neg : ℝ → ℝ) (p 1) = -1 := by
    have h2 : (Neg.neg : ℝ → ℝ) = fun x => -x := rfl
    rw [h2]
    exact deriv_neg (p 1)
  rw [h1, deriv_id]
  ring

/-- The rotation of the plane by the angle `θ`, counterclockwise:
`(x, y) ↦ (x cos θ - y sin θ, x sin θ + y cos θ)`. -/
def rot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1]

theorem rot_eq_toEuclideanCLM (θ : ℝ) :
    rot θ = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i
  · refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ p).symm
    change Real.cos θ * p 0 - Real.sin θ * p 1 = _
    simp
    ring
  · refine Eq.trans ?_ (toEuclideanCLM_apply_one _ p).symm
    change Real.sin θ * p 0 + Real.cos θ * p 1 = _
    simp

theorem contDiff_rot (θ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (rot θ) := by
  rw [rot_eq_toEuclideanCLM]
  exact ContinuousLinearMap.contDiff _

/-- The rotation by `-θ` undoes the rotation by `θ`. -/
theorem rot_neg_rot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : rot (-θ) (rot θ p) = p := by
  refine PiLp.ext fun i => ?_
  have h := Real.cos_sq_add_sin_sq θ
  fin_cases i
  · change Real.cos (-θ) * (Real.cos θ * p 0 - Real.sin θ * p 1) -
      Real.sin (-θ) * (Real.sin θ * p 0 + Real.cos θ * p 1) = p 0
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (p 0) * h
  · change Real.sin (-θ) * (Real.cos θ * p 0 - Real.sin θ * p 1) +
      Real.cos (-θ) * (Real.sin θ * p 0 + Real.cos θ * p 1) = p 1
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (p 1) * h

theorem injective_rot (θ : ℝ) : Function.Injective (rot θ) :=
  Function.LeftInverse.injective (rot_neg_rot θ)

/-- The Jacobian determinant of a rotation is `1`. -/
theorem det_fderiv_rot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (rot θ) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  rw [rot_eq_toEuclideanCLM, ContinuousLinearMap.fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination Real.cos_sq_add_sin_sq θ

theorem rot_zero : rot 0 = id := by
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change Real.cos 0 * p 0 - Real.sin 0 * p 1 = p 0
    simp
  · change Real.sin 0 * p 0 + Real.cos 0 * p 1 = p 1
    simp

theorem rot_two_pi : rot (2 * Real.pi) = id := by
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change Real.cos (2 * Real.pi) * p 0 - Real.sin (2 * Real.pi) * p 1 = p 0
    simp
  · change Real.sin (2 * Real.pi) * p 0 + Real.cos (2 * Real.pi) * p 1 = p 1
    simp

/-- The rotations depend continuously on the angle and the point. -/
theorem continuous_rot : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) => rot q.1 q.2 := by
  unfold rot
  fun_prop

end PlaneMap

end FactorizationHomology
