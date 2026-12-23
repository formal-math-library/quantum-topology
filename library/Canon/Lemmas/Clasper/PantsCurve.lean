/-
Smooth curves that run once around each of the two punctures of the plane without two points.
-/
import Canon.Lemmas.Clasper.TorusStrand
import Canon.Lemmas.Surface.PointPush.Centre

/-!
# Curves around the punctures of the plane without two points

The curves of this file are the strands of the examples of string links with one strand in the
thickened plane without the points `0` and `1`.

* `Clasper.PantsCurve.curveZero`: the curve `t ↦ exp (2π i ramp t) / 2`; it rests at the point
  `1/2` up to the time `1 / 4` and from the time `3 / 4` on, and runs once around the point `0`
  in between.
* `Clasper.PantsCurve.curveOne`: the curve `t ↦ 1 - exp (2π i ramp t) / 2`; it rests at the
  point `1/2` up to the time `1 / 4` and from the time `3 / 4` on, and runs once around the
  point `1` in between.

## Main statements

* `Clasper.PantsCurve.contMDiff_curveZero`, `Clasper.PantsCurve.contMDiff_curveOne`: the two
  curves are smooth.
* `Clasper.PantsCurve.homotopic_pantsLoopZero`, `Clasper.PantsCurve.homotopic_pantsLoopOne`: a
  loop at `1/2` that follows one of the two curves between the times `0` and `1` is homotopic
  to the loop around `0`, respectively around `1`, of `Surface.PointPush`.
* `Clasper.PantsCurve.mem_interior`: the plane without two points has no boundary.
* `Clasper.PantsCurve.point`: the point `1/2`, as the family of the end points of a string link
  with one strand.
-/

open Set Surface.PointPush
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper.PantsCurve

/-- The curve `t ↦ exp (2π i ramp t) / 2` in the plane without the points `0` and `1`: it rests
at `1/2` up to the time `1 / 4` and from the time `3 / 4` on, and runs once around `0` in
between. -/
def curveZero (t : ℝ) : ↥twicePuncturedPlane :=
  ⟨(1 / 2 : ℂ) * (TorusStrand.turn 1 t : ℂ), half_mul_mem _⟩

/-- The curve `t ↦ 1 - exp (2π i ramp t) / 2` in the plane without the points `0` and `1`: it
rests at `1/2` up to the time `1 / 4` and from the time `3 / 4` on, and runs once around `1` in
between. -/
def curveOne (t : ℝ) : ↥twicePuncturedPlane :=
  ⟨1 + (1 / 2 : ℂ) * (TorusStrand.turn (Circle.exp π) t : ℂ), one_add_half_mul_mem _⟩

theorem curveZero_of_le {t : ℝ} (h : t ≤ 1 / 4) : curveZero t = pantsBase := by
  rw [curveZero]
  simp only [TorusStrand.turn_of_le _ h]
  exact Subtype.ext (by simp [pantsBase])

theorem curveZero_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : curveZero t = pantsBase := by
  rw [curveZero]
  simp only [TorusStrand.turn_of_ge _ h]
  exact Subtype.ext (by simp [pantsBase])

theorem curveOne_of_le {t : ℝ} (h : t ≤ 1 / 4) : curveOne t = pantsBase := by
  rw [curveOne]
  simp only [TorusStrand.turn_of_le _ h]
  exact Subtype.ext (by simp [pantsBase]; norm_num)

theorem curveOne_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : curveOne t = pantsBase := by
  rw [curveOne]
  simp only [TorusStrand.turn_of_ge _ h]
  exact Subtype.ext (by simp [pantsBase]; norm_num)

/-- The curve `t ↦ z * exp (2π i ramp t)` is smooth as a curve in the plane. -/
theorem contDiff_coe_turn (z : Circle) :
    ContDiff ℝ ∞ fun t : ℝ => (TorusStrand.turn z t : ℂ) := by
  have h : (fun t : ℝ => (TorusStrand.turn z t : ℂ)) = fun t : ℝ =>
      (z : ℂ) * Complex.exp (((2 * π * TorusStrand.ramp t : ℝ) : ℂ) * Complex.I) := by
    funext t
    rw [TorusStrand.turn, Circle.coe_mul, Circle.coe_exp]
  rw [h]
  exact contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul TorusStrand.contDiff_ramp)).mul contDiff_const))

/-- The curve around `0` is smooth. -/
theorem contMDiff_curveZero : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ curveZero :=
  (ContMDiff.subtypeVal_comp_iff twicePuncturedPlane curveZero).1
    (contDiff_const.mul (contDiff_coe_turn 1)).contMDiff

/-- The curve around `1` is smooth. -/
theorem contMDiff_curveOne : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ curveOne :=
  (ContMDiff.subtypeVal_comp_iff twicePuncturedPlane curveOne).1
    (contDiff_const.add (contDiff_const.mul (contDiff_coe_turn _))).contMDiff

/-- The change of parameter of the unit interval given by `ramp`. -/
def rampMap : C(unitInterval, unitInterval) where
  toFun t := ⟨TorusStrand.ramp t, TorusStrand.ramp_nonneg _, TorusStrand.ramp_le_one _⟩
  continuous_toFun :=
    (TorusStrand.contDiff_ramp.continuous.comp continuous_subtype_val).subtype_mk _

theorem rampMap_zero : rampMap 0 = 0 :=
  Subtype.ext (TorusStrand.ramp_of_le (by norm_num))

theorem rampMap_one : rampMap 1 = 1 :=
  Subtype.ext (TorusStrand.ramp_of_ge (by norm_num))

/-- A loop at `1/2` that follows the curve around `0` between the times `0` and `1` is homotopic
to the loop `t ↦ exp (2πit) / 2`: it is this loop with another parameter. -/
theorem homotopic_pantsLoopZero {p : Path pantsBase pantsBase}
    (hp : ∀ t : unitInterval, p t = curveZero t) : p.Homotopic pantsLoopZero := by
  have h : p = pantsLoopZero.reparam rampMap rampMap.continuous rampMap_zero rampMap_one := by
    ext t
    rw [hp t]
    show ((1 / 2 : ℂ) * (TorusStrand.turn 1 t : ℂ)) =
      (1 / 2 : ℂ) * (Circle.loop 0 1 (rampMap t) : ℂ)
    rw [← Circle.exp_zero, TorusStrand.turn_exp]
    show _ = (1 / 2 : ℂ) * (Circle.exp (0 + ((1 : ℤ) : ℝ) * TorusStrand.ramp t * (2 * π)) : ℂ)
    congr 3
    push_cast
    ring
  rw [h]
  exact (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ _ rampMap.continuous rampMap_zero
    rampMap_one⟩)

/-- A loop at `1/2` that follows the curve around `1` between the times `0` and `1` is homotopic
to the loop `t ↦ 1 - exp (2πit) / 2`: it is this loop with another parameter. -/
theorem homotopic_pantsLoopOne {p : Path pantsBase pantsBase}
    (hp : ∀ t : unitInterval, p t = curveOne t) : p.Homotopic pantsLoopOne := by
  have h : p = pantsLoopOne.reparam rampMap rampMap.continuous rampMap_zero rampMap_one := by
    ext t
    rw [hp t]
    show (1 + (1 / 2 : ℂ) * (TorusStrand.turn (Circle.exp π) t : ℂ)) =
      1 + (1 / 2 : ℂ) * (Circle.loop π 1 (rampMap t) : ℂ)
    rw [TorusStrand.turn_exp]
    show _ = 1 + (1 / 2 : ℂ) *
      (Circle.exp (π + ((1 : ℤ) : ℝ) * TorusStrand.ramp t * (2 * π)) : ℂ)
    congr 4
    push_cast
    ring
  rw [h]
  exact (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ _ rampMap.continuous rampMap_zero
    rampMap_one⟩)

/-- The plane without two points has no boundary: each of its points is an interior point. -/
theorem mem_interior (z : ↥twicePuncturedPlane) :
    z ∈ 𝓘(ℝ, ℂ).interior ↥twicePuncturedPlane := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ z

/-- The point `1/2` of the plane without the points `0` and `1`, as the family of the end points
of a string link with one strand. -/
def point : Fin 1 ↪ 𝓘(ℝ, ℂ).interior ↥twicePuncturedPlane :=
  ⟨fun _ => ⟨pantsBase, mem_interior _⟩, fun i j _ => Subsingleton.elim i j⟩

theorem coe_point (i : Fin 1) : (point i : ↥twicePuncturedPlane) = pantsBase := rfl

end Clasper.PantsCurve
