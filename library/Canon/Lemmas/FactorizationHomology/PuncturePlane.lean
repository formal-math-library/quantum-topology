/-
The plane as a collar of the puncture of the punctured plane.
-/
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A collar of a puncture of the plane

The map `(x, y) ↦ exp (-x - y²) • (-1, arctan y)` embeds the plane, preserving the
orientation, in the sector to the left of the origin; when `x` grows, or `y` leaves every
bounded set with `x` bounded below, its value tends to the origin.

* `PlaneMap.shear`, `PlaneMap.sector`: the two non-product factors of this map.
* `Surface.punctureMap`: the map, as an oriented embedding of the plane in itself.
-/

universe u

open scoped ContDiff
open Module CategoryTheory

noncomputable section

namespace FactorizationHomology

namespace PlaneMap

/-- The shear `(x, y) ↦ (x + y², y)`. -/
def shear (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 + p 1 ^ 2, p 1]

/-- The map `(x, y) ↦ exp (-x) • (-1, y)` onto the left half-plane. -/
def sector (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.exp (-p 0), Real.exp (-p 0) * p 1]

theorem contDiff_shear : ContDiff ℝ ∞ shear := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).add
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)
  · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

theorem contDiff_sector : ContDiff ℝ ∞ sector := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := (∞ : WithTop ℕ∞))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_exp.comp h0.neg).neg
  · exact (Real.contDiff_exp.comp h0.neg).mul
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

theorem injective_shear : Function.Injective shear := fun p q h => by
  have h0 : p 0 + p 1 ^ 2 = q 0 + q 1 ^ 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : p 1 = q 1 := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h :)
  refine PiLp.ext fun i => ?_
  fin_cases i
  · rw [h1] at h0
    exact add_right_cancel h0
  · exact h1

theorem injective_sector : Function.Injective sector := fun p q h => by
  have h0 : -Real.exp (-p 0) = -Real.exp (-q 0) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : Real.exp (-p 0) * p 1 = Real.exp (-q 0) * q 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have e : p 0 = q 0 := neg_injective (Real.exp_injective (neg_injective h0))
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact e
  · rw [e] at h1
    exact mul_left_cancel₀ (Real.exp_ne_zero _) h1

theorem hasFDerivAt_shear (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt shear
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 2 * p 1; 0, 1]) p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  fin_cases i
  · refine (h0.add (h1.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ v).symm
    simp
  · refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (toEuclideanCLM_apply_one _ v).symm
    simp

theorem hasFDerivAt_sector (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sector
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        !![Real.exp (-p 0), 0; -(Real.exp (-p 0) * p 1), Real.exp (-p 0)]) p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  fin_cases i
  · refine h0.neg.exp.neg.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ v).symm
    simp
  · refine (h0.neg.exp.mul h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (toEuclideanCLM_apply_one _ v).symm
    simp
    ring

theorem det_fderiv_shear_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ shear p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [(hasFDerivAt_shear p).fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp

theorem det_fderiv_sector_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ sector p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [(hasFDerivAt_sector p).fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp [Real.exp_pos]

end PlaneMap

namespace IncreasingMap

theorem arctan_mem : ContDiff ℝ ∞ Real.arctan ∧ ∀ x, 0 < deriv Real.arctan x :=
  ⟨Real.contDiff_arctan, fun x => by
    rw [(Real.hasDerivAt_arctan x).deriv]
    positivity⟩

/-- The arctangent, an increasing map of the line onto `(-π/2, π/2)`. -/
def arctan : IncreasingMap :=
  ⟨Real.arctan, arctan_mem⟩

theorem bounded_mem : ContDiff ℝ ∞ (fun x => 2 / Real.pi * Real.arctan x) ∧
    ∀ x, 0 < deriv (fun x => 2 / Real.pi * Real.arctan x) x :=
  ⟨contDiff_const.mul Real.contDiff_arctan, fun x => by
    rw [((Real.hasDerivAt_arctan x).const_mul _).deriv]
    positivity⟩

/-- The map `x ↦ 2 arctan x / π` of the line onto `(-1, 1)`, which fixes `0`. -/
def bounded : IncreasingMap :=
  ⟨fun x => 2 / Real.pi * Real.arctan x, bounded_mem⟩

theorem bounded_zero : bounded 0 = 0 := by
  change 2 / Real.pi * Real.arctan 0 = 0
  simp

theorem abs_bounded_lt (x : ℝ) : |bounded x| < 1 := by
  change |2 / Real.pi * Real.arctan x| < 1
  have hπ := Real.pi_pos
  rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one hπ]
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have h : |Real.arctan x| < Real.pi / 2 := abs_lt.2 ⟨by linarith, h1⟩
  linarith

end IncreasingMap

namespace Surface

/-- The oriented embedding `(x, y) ↦ exp (-x - y²) • (-1, arctan y)` of the plane in itself:
a collar of the origin, seen as the end `x = +∞`, lying in the sector to its left. -/
def punctureMap : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeHom PlaneMap.shear PlaneMap.contDiff_shear PlaneMap.injective_shear
      PlaneMap.det_fderiv_shear_pos ≫
    planeProd IncreasingMap.id IncreasingMap.arctan ≫
      planeHom PlaneMap.sector PlaneMap.contDiff_sector PlaneMap.injective_sector
        PlaneMap.det_fderiv_sector_pos

/-- The values of the collar of the puncture in the coordinates of the plane. -/
theorem toPlane_punctureMap (q : Surface.plane.{u} false) :
    ModelDisk.toPlane ((Surface.forget false).map punctureMap.{u} q) =
      !₂[-Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)),
        Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)) *
          Real.arctan (ModelDisk.toPlane q 1)] :=
  rfl

end Surface

end FactorizationHomology
