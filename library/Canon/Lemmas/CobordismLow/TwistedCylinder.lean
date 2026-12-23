import Canon.CobordismLow.Framed.Bordism
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.Axis
import Canon.Lemmas.CobordismLow.Submanifold
import Canon.Lemmas.CobordismLow.Turning
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A cylinder on a framed circle, with twisted framings

The product of the line of heights with the circle of radius one about the time `2` in the plane
of the time and the first coordinate of `ℓ²`, framed by its coordinate vector fields, is a framed
bordism from the empty manifold to itself. For a function `φ` of the height, the coordinate frame
turned by the angle `φ` is another framing of the cylinder.

## Main results

* `CobordismLow.TwistedCylinder.twistAngle_eq`: if a diffeomorphism which is the identity far out
  carries the framing turned by `φ` to one that is isotopic to the coordinate framing relative to
  the ends, then `φ` takes the same value far below and far above: the tangent of the image of a
  line does not turn.
-/

open Set Topology Filter Complex
open scoped ContDiff Real

noncomputable section

namespace CobordismLow.TwistedCylinder

/-- A multiple of the first coordinate vector has the factor as first coordinate. -/
theorem axisCoord_smul_axis (a : ℝ) : axisCoord 0 (a • axis 0) = a := by
  simp

/-- The position on the circle, as a complex number. -/
def circlePoint (q : SurfaceSpace) : ℂ :=
  ((q.2.1 - 2 : ℝ) : ℂ) + (axisCoord 0 q.2.2 : ℝ) * I

/-- The cylinder: the line times a circle. -/
def cylinderSet : Set SurfaceSpace :=
  {q | (q.2.1 - 2) ^ 2 + axisCoord 0 q.2.2 ^ 2 = 1 ∧ q.2.2 = axisCoord 0 q.2.2 • axis 0}

/-- The chart of the cylinder around a unit position `(c, d)` on the circle. -/
def chart (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) : SubmanifoldChart 2 cylinderSet where
  domain := {v | v 1 ^ 2 < 1}
  source := {q | 0 < c * (q.2.1 - 2) + d * axisCoord 0 q.2.2 ∧
    (c * axisCoord 0 q.2.2 - d * (q.2.1 - 2)) ^ 2 < 1}
  param v := (v 0, (2 + (c * Real.sqrt (1 - v 1 ^ 2) - d * v 1),
    (d * Real.sqrt (1 - v 1 ^ 2) + c * v 1) • axis 0))
  coord q := ![q.1, c * axisCoord 0 q.2.2 - d * (q.2.1 - 2)]
  isOpen_domain := isOpen_lt (by fun_prop) continuous_const
  isOpen_source := (isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : SurfaceSpace ↦
        c * (q.2.1 - 2) + d * axisCoord 0 q.2.2)).inter
    (isOpen_lt (by fun_prop : Continuous fun q : SurfaceSpace ↦
        (c * axisCoord 0 q.2.2 - d * (q.2.1 - 2)) ^ 2) continuous_const)
  contDiffOn_param := fun v hv ↦ by
    have hv' : (1 : ℝ) - v 1 ^ 2 ≠ 0 := (sub_pos.2 (show v 1 ^ 2 < 1 from hv)).ne'
    have hs : ContDiffAt ℝ ∞ (fun w : Fin 2 → ℝ ↦ Real.sqrt (1 - w 1 ^ 2)) v :=
      (contDiffAt_const.sub ((contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt.pow 2)).sqrt hv'
    have h1 : ContDiffAt ℝ ∞ (fun w : Fin 2 → ℝ ↦ w 1) v :=
      (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt
    exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt.prodMk
      ((contDiffAt_const.add ((contDiffAt_const.mul hs).sub (contDiffAt_const.mul h1))).prodMk
        (((contDiffAt_const.mul hs).add (contDiffAt_const.mul h1)).smul
          contDiffAt_const))).contDiffWithinAt
  contDiffOn_coord := (contDiff_pi.2 fun i ↦ by
    fin_cases i
    · exact contDiff_fst
    · exact (contDiff_const.mul ((axisCoord 0).contDiff.comp (contDiff_snd.comp contDiff_snd))).sub
        (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).contDiffOn
  param_mem v hv := by
    have hpos : (0 : ℝ) < 1 - v 1 ^ 2 := sub_pos.2 hv
    have hsq := Real.sq_sqrt hpos.le
    have hsp := Real.sqrt_pos.2 hpos
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [axisCoord_smul_axis]
      linear_combination (c ^ 2 + d ^ 2) * hsq + h
    · simp only [axisCoord_smul_axis]
    · simp only [axisCoord_smul_axis]
      nlinarith
    · simp only [axisCoord_smul_axis]
      rw [show c * (d * Real.sqrt (1 - v 1 ^ 2) + c * v 1) -
        d * (2 + (c * Real.sqrt (1 - v 1 ^ 2) - d * v 1) - 2) = v 1 by
          linear_combination v 1 * h]
      exact hv
  coord_mem q hq := hq.2
  coord_param v hv := by
    ext i
    fin_cases i
    · simp
    · simp only [axisCoord_smul_axis]
      change c * (d * Real.sqrt (1 - v 1 ^ 2) + c * v 1) -
        d * (2 + (c * Real.sqrt (1 - v 1 ^ 2) - d * v 1) - 2) = v 1
      linear_combination v 1 * h
  param_coord q hq := by
    obtain ⟨⟨h1, h2⟩, hpos, hlt⟩ := hq
    set x := q.2.1 - 2 with hx
    set y := axisCoord 0 q.2.2 with hy
    have hroot : Real.sqrt (1 - (c * y - d * x) ^ 2) = c * x + d * y := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) hpos.le]
      linear_combination (-1 : ℝ) * (c ^ 2 + d ^ 2) * h1 - h
    change ((![q.1, c * y - d * x] : Fin 2 → ℝ) 0, (_, _)) = q
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hroot]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change 2 + (c * (c * x + d * y) - d * (c * y - d * x)) = q.2.1
      linear_combination x * h + hx
    · change (d * (c * x + d * y) + c * (c * y - d * x)) • axis 0 = q.2.2
      rw [show d * (c * x + d * y) + c * (c * y - d * x) = y by linear_combination y * h]
      exact h2.symm

/-- A point of the cylinder lies in the chart around its own position. -/
theorem mem_chart_source {q : SurfaceSpace} (hq : q ∈ cylinderSet) :
    q ∈ (chart (q.2.1 - 2) (axisCoord 0 q.2.2) hq.1).source := by
  refine ⟨by nlinarith [hq.1], ?_⟩
  rw [show (q.2.1 - 2) * axisCoord 0 q.2.2 - axisCoord 0 q.2.2 * (q.2.1 - 2) = 0 by ring]
  norm_num

/-- The cylinder is a smooth surface. -/
theorem isSubmanifold_cylinderSet : IsSubmanifold 2 cylinderSet := fun _ hq ↦
  ⟨_, mem_chart_source hq⟩

/-- The velocity of the rotation of the circle. -/
def rotation (q : SurfaceSpace) : SurfaceSpace :=
  (0, (-axisCoord 0 q.2.2, (q.2.1 - 2) • axis 0))

/-- The coordinate frame turned by the angle `φ`, which depends on the height. -/
def turnedFrame (φ : ℝ → ℝ) (q : SurfaceSpace) : Fin 2 → SurfaceSpace :=
  ![Real.cos (φ q.1) • ((1 : ℝ), (0 : ℝ × Ambient)) + Real.sin (φ q.1) • rotation q,
    -Real.sin (φ q.1) • ((1 : ℝ), (0 : ℝ × Ambient)) + Real.cos (φ q.1) • rotation q]

/-- A tangent vector of the cylinder in the coordinates of height and angle, as a complex
number. -/
def tangentCoord (q v : SurfaceSpace) : ℂ :=
  (v.1 : ℂ) + (((q.2.1 - 2) * axisCoord 0 v.2.2 - axisCoord 0 q.2.2 * v.2.1 : ℝ) : ℂ) * I

/-- The coordinates of a vector depend continuously on point and vector. -/
theorem continuous_tangentCoord :
    Continuous fun x : SurfaceSpace × SurfaceSpace ↦ tangentCoord x.1 x.2 := by
  unfold tangentCoord
  fun_prop

/-- The coordinates are additive in the vector. -/
theorem tangentCoord_add (q v w : SurfaceSpace) :
    tangentCoord q (v + w) = tangentCoord q v + tangentCoord q w := by
  simp [tangentCoord]
  ring

/-- The coordinates are homogeneous in the vector. -/
theorem tangentCoord_smul (q : SurfaceSpace) (a : ℝ) (v : SurfaceSpace) :
    tangentCoord q (a • v) = a * tangentCoord q v := by
  simp [tangentCoord]
  ring

/-- The height vector has coordinate one. -/
theorem tangentCoord_height (q : SurfaceSpace) :
    tangentCoord q ((1 : ℝ), (0 : ℝ × Ambient)) = 1 := by
  simp [tangentCoord]

/-- The velocity of the rotation has coordinate `I`. -/
theorem tangentCoord_rotation {q : SurfaceSpace} (hq : q ∈ cylinderSet) :
    tangentCoord q (rotation q) = I := by
  have h := hq.1
  simp only [tangentCoord, rotation, axisCoord_smul_axis, ofReal_zero, zero_add]
  rw [show (q.2.1 - 2) * (q.2.1 - 2) - axisCoord 0 q.2.2 * -axisCoord 0 q.2.2 = 1 by linarith]
  simp

/-- The first turned vector has coordinate `exp (φ I)`. -/
theorem tangentCoord_turnedFrame_zero {q : SurfaceSpace} (hq : q ∈ cylinderSet) (φ : ℝ → ℝ) :
    tangentCoord q (turnedFrame φ q 0) = exp (φ q.1 * I) := by
  simp only [turnedFrame, Matrix.cons_val_zero]
  rw [tangentCoord_add, tangentCoord_smul, tangentCoord_smul, tangentCoord_height,
    tangentCoord_rotation hq, exp_mul_I, ofReal_cos, ofReal_sin, mul_one]

/-- The second turned vector has coordinate `I exp (φ I)`. -/
theorem tangentCoord_turnedFrame_one {q : SurfaceSpace} (hq : q ∈ cylinderSet) (φ : ℝ → ℝ) :
    tangentCoord q (turnedFrame φ q 1) = I * exp (φ q.1 * I) := by
  simp only [turnedFrame, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [tangentCoord_add, tangentCoord_smul, tangentCoord_smul, tangentCoord_height,
    tangentCoord_rotation hq, exp_mul_I, ofReal_neg, ofReal_cos, ofReal_sin]
  linear_combination (-Complex.sin (φ q.1)) * I_mul_I

/-- The velocity of the rotation is tangent to the cylinder. -/
theorem rotation_mem_tangentSpan {q : SurfaceSpace} (hq : q ∈ cylinderSet) :
    rotation q ∈ Submodule.span ℝ (tangentConeAt ℝ cylinderSet q) := by
  set x := q.2.1 - 2
  set y := axisCoord 0 q.2.2
  set c : ℝ → SurfaceSpace := fun θ ↦
    (q.1, (2 + (x * Real.cos θ - y * Real.sin θ), (x * Real.sin θ + y * Real.cos θ) • axis 0))
  have hc : HasDerivAt c (rotation q) 0 := by
    have h1 : HasDerivAt (fun θ ↦ 2 + (x * Real.cos θ - y * Real.sin θ)) (-y) 0 := by
      simpa using (((Real.hasDerivAt_cos 0).const_mul x).sub
        ((Real.hasDerivAt_sin 0).const_mul y)).const_add 2
    have h2 : HasDerivAt (fun θ ↦ (x * Real.sin θ + y * Real.cos θ) • axis 0) (x • axis 0) 0 := by
      simpa using ((((Real.hasDerivAt_sin 0).const_mul x).add
        ((Real.hasDerivAt_cos 0).const_mul y))).smul_const (axis 0)
    exact (hasDerivAt_const 0 q.1).prodMk (h1.prodMk h2)
  have hmaps : MapsTo c univ cylinderSet := fun θ _ ↦ by
    refine ⟨?_, by simp [c]⟩
    simp only [c, axisCoord_smul_axis]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ + hq.1
  have h0 : c 0 = q := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [c, x]
    · simpa [c, y] using hq.2.symm
  have := mapsTo_span_tangentConeAt (v := (1 : ℝ)) hc.hasFDerivAt.hasFDerivWithinAt hmaps
    (Submodule.subset_span (by rw [tangentConeAt_of_mem_nhds univ_mem]; trivial))
  simpa [h0] using this

/-- The height vector is tangent to the cylinder. -/
theorem height_mem_tangentSpan {q : SurfaceSpace} (hq : q ∈ cylinderSet) :
    ((1 : ℝ), (0 : ℝ × Ambient)) ∈ Submodule.span ℝ (tangentConeAt ℝ cylinderSet q) := by
  refine Submodule.subset_span ?_
  have hseg : segment ℝ q (q + ((1 : ℝ), (0 : ℝ × Ambient))) ⊆ cylinderSet := by
    rw [segment_eq_image']
    rintro _ ⟨r, -, rfl⟩
    simpa [cylinderSet] using hq
  simpa using mem_tangentConeAt_of_segment_subset hseg

/-- The turned frame is a frame of the cylinder. -/
theorem isTangentFrame_turnedFrame {q : SurfaceSpace} (hq : q ∈ cylinderSet) (φ : ℝ → ℝ) :
    IsTangentFrame cylinderSet q (turnedFrame φ q) := by
  refine ⟨hq, ?_, fun i ↦ ?_⟩
  · suffices LinearIndependent ℝ ![turnedFrame φ q 0, turnedFrame φ q 1] by
      have he : ![turnedFrame φ q 0, turnedFrame φ q 1] = turnedFrame φ q := by
        funext i
        fin_cases i <;> rfl
      rwa [he] at this
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    have hab' : a • turnedFrame φ q 0 + b • turnedFrame φ q 1 = 0 := hab
    have h := congrArg (tangentCoord q) hab'
    rw [tangentCoord_add, tangentCoord_smul, tangentCoord_smul] at h
    rw [tangentCoord_turnedFrame_zero hq, tangentCoord_turnedFrame_one hq,
      show tangentCoord q (0 : SurfaceSpace) = 0 by simp [tangentCoord]] at h
    have h' : ((a : ℂ) + b * I) * exp (φ q.1 * I) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · simpa [Complex.ext_iff] using h''
    · exact absurd h'' (exp_ne_zero _)
  · fin_cases i <;>
      exact add_mem (Submodule.smul_mem _ _ (height_mem_tangentSpan hq))
        (Submodule.smul_mem _ _ (rotation_mem_tangentSpan hq))

/-- The frame turned by a smooth angle is smooth. -/
theorem contDiff_turnedFrame {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (turnedFrame φ) := by
  have hs : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ Real.sin (φ q.1) :=
    Real.contDiff_sin.comp (hφ.comp contDiff_fst)
  have hc : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ Real.cos (φ q.1) :=
    Real.contDiff_cos.comp (hφ.comp contDiff_fst)
  have hr : ContDiff ℝ ∞ rotation :=
    contDiff_const.prodMk
        ((((axisCoord 0).contDiff.comp (contDiff_snd.comp contDiff_snd)).neg).prodMk
      (((contDiff_fst.comp contDiff_snd).sub contDiff_const).smul contDiff_const))
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  · exact (hc.smul contDiff_const).add (hs.smul hr)
  · exact (hs.neg.smul contDiff_const).add (hc.smul hr)

open scoped Classical in
/-- The cylinder with the coordinate frame turned by the angle `φ`. -/
def turned (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : FramedSurface where
  carrier := cylinderSet
  frame := cylinderSet.indicator (turnedFrame φ)
  isSubmanifold := isSubmanifold_cylinderSet
  contDiffOn_frame :=
    (contDiff_turnedFrame hφ).contDiffOn.congr fun _ hq ↦ indicator_of_mem hq _
  isTangentFrame q hq := by
    rw [indicator_of_mem hq]
    exact isTangentFrame_turnedFrame hq φ
  frame_eq_zero _ hq := indicator_of_notMem hq _

/-- The cylinder with the coordinate frame. -/
def straight : FramedSurface :=
  turned 0 contDiff_const

/-- Cylinders turned by equal angles at a height agree at that height. -/
theorem turned_congr {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {q : SurfaceSpace} (h : φ q.1 = ψ q.1) :
    (q ∈ (turned φ hφ).carrier ↔ q ∈ (turned ψ hψ).carrier) ∧
      (turned φ hφ).frame q = (turned ψ hψ).frame q := by
  refine ⟨Iff.rfl, ?_⟩
  by_cases hq : q ∈ cylinderSet <;> simp [turned, hq, turnedFrame, h]

/-- Turning commutes with translation in height. -/
theorem turned_translate {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : ℝ) :
    (turned φ hφ).translate a 0 =
      turned (fun s ↦ φ (s - a)) (hφ.comp (contDiff_id.sub contDiff_const)) := by
  have hmem : ∀ q : SurfaceSpace, q - (a, ((0, 0) : ℝ × Ambient)) ∈ cylinderSet ↔
      q ∈ cylinderSet := fun q ↦ by simp [cylinderSet]
  refine FramedSurface.ext (Set.ext hmem) (funext fun q ↦ ?_)
  change cylinderSet.indicator (turnedFrame φ) (q - (a, ((0, 0) : ℝ × Ambient))) = _
  by_cases hq : q ∈ cylinderSet
  · simp [turned, hq, (hmem q).2 hq, turnedFrame, rotation]
  · simp [turned, hq, mt (hmem q).1 hq]

/-- The cylinder lies over the times from one to three. -/
theorem time_mem_Icc {q : SurfaceSpace} (hq : q ∈ cylinderSet) : q.2.1 ∈ Icc (1 : ℝ) 3 :=
  ⟨by nlinarith [hq.1], by nlinarith [hq.1]⟩

/-- The position on the circle has modulus one. -/
theorem norm_circlePoint {q : SurfaceSpace} (hq : q ∈ cylinderSet) : ‖circlePoint q‖ = 1 := by
  rw [circlePoint, norm_add_mul_I, hq.1, Real.sqrt_one]

/-- The cylinder is compact over compact parts of the plane. -/
theorem isCompact_cylinder_inter {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact (cylinderSet ∩ heightTime ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set c : ℝ × ℝ → SurfaceSpace := fun x ↦
    (x.1, (2 + Real.cos x.2, Real.sin x.2 • axis 0))
  have hcl : IsClosed (heightTime ⁻¹' K) := hK.isClosed.preimage continuous_heightTime
  have heq : cylinderSet ∩ heightTime ⁻¹' K =
      c '' (Icc (-R) R ×ˢ Icc (-π) π) ∩ heightTime ⁻¹' K := by
    ext q
    refine ⟨fun ⟨hq, hqK⟩ ↦ ⟨?_, hqK⟩, fun ⟨hq, hqK⟩ ↦ ⟨?_, hqK⟩⟩
    · have hs : |q.1| ≤ R := (norm_fst_le (heightTime q)).trans
        (mem_closedBall_zero_iff.1 (hR hqK))
      refine ⟨(q.1, (circlePoint q).arg), ⟨abs_le.1 hs, (Complex.neg_pi_lt_arg _).le,
        Complex.arg_le_pi _⟩, ?_⟩
      have hre := Complex.cos_arg (x := circlePoint q)
        (norm_ne_zero_iff.1 (by rw [norm_circlePoint hq]; exact one_ne_zero))
      have him := Complex.sin_arg (circlePoint q)
      rw [norm_circlePoint hq, div_one] at hre him
      simp only [c, hre, him]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp [circlePoint]
      · simpa [circlePoint] using hq.2.symm
    · obtain ⟨x, -, rfl⟩ := hq
      exact ⟨by simp [c], by simp [c]⟩
  rw [heq]
  exact ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).inter_right hcl

/-- Before time one the turned cylinder is empty. -/
theorem agreeOn_before {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    FramedSurface.AgreeOn (FramedSurface.beforeTime 1) (turned φ hφ) FramedPoints.empty.sheet :=
  fun q hq ↦ by
    have hq' : q ∉ cylinderSet := fun h ↦ (time_mem_Icc h).1.not_gt hq
    refine ⟨by simp [turned, hq', FramedPoints.sheet, FramedPoints.empty], ?_⟩
    funext i
    simp [turned, hq', FramedPoints.sheet, FramedPoints.empty, Prod.ext_iff]

/-- After time three the turned cylinder is empty. -/
theorem agreeOn_after {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    FramedSurface.AgreeOn (FramedSurface.afterTime 3) (turned φ hφ) FramedPoints.empty.sheet :=
  fun q hq ↦ by
    have hq' : q ∉ cylinderSet := fun h ↦ (time_mem_Icc h).2.not_gt hq
    refine ⟨by simp [turned, hq', FramedPoints.sheet, FramedPoints.empty], ?_⟩
    funext i
    simp [turned, hq', FramedPoints.sheet, FramedPoints.empty, Prod.ext_iff]

/-- The framed circle, as a bordism from the empty manifold to itself. -/
def circle : FramedBordism FramedPoints.empty FramedPoints.empty where
  length := 4
  toSurface := straight
  length_nonneg := by norm_num
  isHeightInvariant a := turned_translate _ a
  isCompact_slab := isCompact_cylinder_inter (isCompact_singleton.prod isCompact_Icc)
  exists_collar := ⟨1, one_pos, agreeOn_before _, by
    rw [show (4 : ℝ) - 1 = 3 by norm_num]; exact agreeOn_after _⟩

/-- A tangent vector at a point of the cylinder is given by its two coordinates. -/
theorem eq_of_mem_tangentSpan {q v : SurfaceSpace} (hq : q ∈ cylinderSet)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ cylinderSet q)) :
    (q.2.1 - 2) * v.2.1 + axisCoord 0 q.2.2 * axisCoord 0 v.2.2 = 0 ∧
      v.2.2 = axisCoord 0 v.2.2 • axis 0 := by
  have hlin : HasFDerivAt (fun p : SurfaceSpace ↦ p.2.2 - axisCoord 0 p.2.2 • axis 0) _ q :=
    (hasFDerivAt_snd.comp q hasFDerivAt_snd).sub
      (((axisCoord 0).hasFDerivAt.comp q (hasFDerivAt_snd.comp q hasFDerivAt_snd)).smul_const
          (axis 0))
  have hquad : HasFDerivAt (fun p : SurfaceSpace ↦ (p.2.1 - 2) ^ 2 + axisCoord 0 p.2.2 ^ 2) _ q :=
    (((hasFDerivAt_fst.comp q hasFDerivAt_snd).sub_const 2).pow 2).add
      (((axisCoord 0).hasFDerivAt.comp q (hasFDerivAt_snd.comp q hasFDerivAt_snd)).pow 2)
  have hlin₀ : HasFDerivWithinAt (fun p : SurfaceSpace ↦ p.2.2 - axisCoord 0 p.2.2 • axis 0)
      (0 : SurfaceSpace →L[ℝ] Ambient) cylinderSet q :=
    (hasFDerivWithinAt_const (0 : Ambient) q cylinderSet).congr'
      (fun _ h ↦ sub_eq_zero.2 h.2) hq
  have hquad₀ : HasFDerivWithinAt (fun p : SurfaceSpace ↦ (p.2.1 - 2) ^ 2 + axisCoord 0 p.2.2 ^ 2)
      (0 : SurfaceSpace →L[ℝ] ℝ) cylinderSet q :=
    (hasFDerivWithinAt_const (1 : ℝ) q cylinderSet).congr' (fun _ h ↦ h.1) hq
  have h1 := eqOn_span_tangentConeAt hlin.hasFDerivWithinAt hlin₀ hv
  have h2 := eqOn_span_tangentConeAt hquad.hasFDerivWithinAt hquad₀ hv
  refine ⟨?_, ?_⟩
  · simp at h2
    linarith
  · simpa [sub_eq_zero] using h1


/-- A tangent vector of the cylinder with both coordinates zero is zero. -/
theorem eq_zero_of_tangentCoord {q v : SurfaceSpace} (hq : q ∈ cylinderSet)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ cylinderSet q)) (h : tangentCoord q v = 0) :
    v = 0 := by
  obtain ⟨h1, h2⟩ := eq_of_mem_tangentSpan hq hv
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [tangentCoord] at hre him
  have ht : v.2.1 = 0 := by
    linear_combination (q.2.1 - 2) * h1 - axisCoord 0 q.2.2 * him - v.2.1 * hq.1
  have hy : axisCoord 0 v.2.2 = 0 := by
    linear_combination axisCoord 0 q.2.2 * h1 + (q.2.1 - 2) * him - axisCoord 0 v.2.2 * hq.1
  refine Prod.ext hre (Prod.ext ht ?_)
  rw [h2, hy, zero_smul]
  rfl

/-- The line of heights on the cylinder at angle zero. -/
def line (s : ℝ) : SurfaceSpace :=
  (s, (3, 0))

/-- The line lies on the cylinder. -/
theorem line_mem (s : ℝ) : line s ∈ cylinderSet := by
  simp [line, cylinderSet]
  norm_num

/-- The velocity of the line is the height vector. -/
theorem hasDerivAt_line (s : ℝ) : HasDerivAt line ((1 : ℝ), (0 : ℝ × Ambient)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s ((3 : ℝ), (0 : Ambient)))

/-- The tangent of the image of the line under a map of the cylinder that has the properties of a
diffeomorphism fixed far out does not turn. -/
theorem winding_tangentCoord_eq_zero {γ : ℝ → SurfaceSpace} {R : ℝ}
    (hγd : ContDiff ℝ 1 γ) (hγ : ∀ s, γ s ∈ cylinderSet) (hinj : Function.Injective γ)
    (h0 : ∀ s, tangentCoord (γ s) (deriv γ s) ≠ 0) (hfar : ∀ s, R ≤ |s| → γ s = line s) :
    winding (fun s ↦ tangentCoord (γ s) (deriv γ s)) (-(R + 1)) (R + 1) = 0 := by
  have hd : ∀ s, HasDerivAt γ (deriv γ s) s := fun s ↦
    ((hγd.differentiable one_ne_zero) s).hasDerivAt
  have hh : ∀ s, HasDerivAt (fun t ↦ (γ t).1) (deriv γ s).1 s := fun s ↦
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).hasFDerivAt.comp_hasDerivAt s (hd s)
  have hz : ∀ s, HasDerivAt (fun t ↦ circlePoint (γ t))
      (((deriv γ s).2.1 : ℂ) + (axisCoord 0 (deriv γ s).2.2 : ℂ) * I) s := fun s ↦
    ((((ContinuousLinearMap.fst ℝ ℝ Ambient).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).hasFDerivAt.comp_hasDerivAt s
        (hd s)).sub_const 2).ofReal_comp.add
      ((((axisCoord 0).comp ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))).hasFDerivAt.comp_hasDerivAt s
          (hd s)).ofReal_comp.mul_const I)
  have hcoord : ∀ s, tangentCoord (γ s) (deriv γ s) = ((deriv (fun t ↦ (γ t).1) s : ℝ) : ℂ) +
      (starRingEnd ℂ (circlePoint (γ s)) * deriv (fun t ↦ circlePoint (γ t)) s).im * I :=
    fun s ↦ by
      rw [(hh s).deriv, (hz s).deriv]
      simp [tangentCoord, circlePoint, sub_eq_add_neg]
  have hcircle : ContDiff ℝ 1 circlePoint :=
    (ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).add
      ((ofRealCLM.contDiff.comp ((axisCoord 0).contDiff.comp (contDiff_snd.comp contDiff_snd))).mul
        contDiff_const)
  simp only [hcoord]
  refine winding_cylinder_eq_zero (R := R) (contDiff_fst.comp hγd) (hcircle.comp hγd)
    (fun s ↦ norm_circlePoint (hγ s)) (fun a b h ↦ hinj ?_) (fun s h ↦ h0 s ?_) (fun s hs ↦ ?_)
    (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [circlePoint, Complex.ext_iff] at h2
    simp at h2
    refine Prod.ext h1 (Prod.ext h2.1 ?_)
    rw [(hγ a).2, (hγ b).2, h2.2]
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
    rw [hcoord, h1, h2]
    simp
  · have hev : γ =ᶠ[𝓝 s] line := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
        using hfar t (le_of_lt ht)
    refine ⟨by rw [hfar s hs.le]; rfl, ?_⟩
    rw [(hh s).deriv, (hz s).deriv, ((hd s).congr_of_eventuallyEq hev.symm).unique
        (hasDerivAt_line s)]
    simp

/-- The height vector at a point of the line in terms of the turned frame there. -/
theorem height_eq_turnedFrame (φ : ℝ → ℝ) (s : ℝ) :
    ((1 : ℝ), (0 : ℝ × Ambient)) = Real.cos (φ s) • turnedFrame φ (line s) 0 +
      (-Real.sin (φ s)) • turnedFrame φ (line s) 1 := by
  simp only [turnedFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    show (line s).1 = s from rfl, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul,
    show Real.cos (φ s) * Real.cos (φ s) + -Real.sin (φ s) * -Real.sin (φ s) = 1 by
      linear_combination Real.sin_sq_add_cos_sq (φ s),
    show Real.cos (φ s) * Real.sin (φ s) + -Real.sin (φ s) * Real.cos (φ s) = 0 by ring,
    one_smul, zero_smul, add_zero]

/-- The height vector at angle zero in a frame turned by `a` has the coordinate `exp (-a I)`. -/
theorem cos_sub_sin_mul_I (a : ℝ) :
    (Real.cos a : ℂ) * 1 - (Real.sin a : ℂ) * (I * 1) = exp ((-a : ℝ) * I) := by
  rw [exp_mul_I, ofReal_neg, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]
  ring

/-- A combination of the coordinates of two vectors by the cosine and the sine of an angle. -/
def turnBack (θ : ℝ) (q : SurfaceSpace) (v : Fin 2 → SurfaceSpace) : ℂ :=
  (Real.cos θ : ℂ) * tangentCoord q (v 0) - (Real.sin θ : ℂ) * tangentCoord q (v 1)

/-- The combination is the coordinate of the combined vector. -/
theorem turnBack_eq (θ : ℝ) (q : SurfaceSpace) (v : Fin 2 → SurfaceSpace) :
    turnBack θ q v = tangentCoord q (Real.cos θ • v 0 + (-Real.sin θ) • v 1) := by
  rw [tangentCoord_add, tangentCoord_smul, tangentCoord_smul, turnBack, ofReal_neg]
  ring

/-- For a tangent frame the combination does not vanish. -/
theorem turnBack_ne_zero {q : SurfaceSpace} {v : Fin 2 → SurfaceSpace}
    (hv : IsTangentFrame cylinderSet q v) (θ : ℝ) : turnBack θ q v ≠ 0 := fun h ↦ by
  obtain ⟨hq, hli, hmem⟩ := hv
  have h2 := eq_zero_of_tangentCoord hq
    (add_mem (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
    ((turnBack_eq θ q v).symm.trans h)
  have h3 := Fintype.linearIndependent_iff.1 hli ![Real.cos θ, -Real.sin θ]
    (by simpa [Fin.sum_univ_two] using h2)
  have hc := h3 0
  have hs := h3 1
  simp at hc hs
  simpa [hc, hs] using Real.sin_sq_add_cos_sq θ

/-- On the coordinate frame the combination is `exp (-θ I)`. -/
theorem turnBack_turnedFrame_zero {q : SurfaceSpace} (hq : q ∈ cylinderSet) (θ : ℝ) :
    turnBack θ q (turnedFrame 0 q) = exp ((-θ : ℝ) * I) := by
  rw [turnBack, tangentCoord_turnedFrame_zero hq, tangentCoord_turnedFrame_one hq]
  simp only [Pi.zero_apply, ofReal_zero, zero_mul, exp_zero]
  exact cos_sub_sin_mul_I θ

/-- The combination along a curve and an isotopy is continuous. -/
theorem continuous_turnBack {φ : ℝ → ℝ} (hφ : Continuous φ) {γ : ℝ → SurfaceSpace}
    (hγc : Continuous γ) (hγ : ∀ s, γ s ∈ cylinderSet)
    {H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace}
    (hH : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2) (univ ×ˢ cylinderSet)) :
    Continuous fun x : ℝ × ℝ ↦ turnBack (φ x.2) (γ x.2) (H x.1 (γ x.2)) := by
  have hpt : Continuous fun x : ℝ × ℝ ↦ γ x.2 := hγc.comp continuous_snd
  have hHc : Continuous fun x : ℝ × ℝ ↦ H x.1 (γ x.2) :=
    hH.comp_continuous (continuous_fst.prodMk hpt) fun x ↦ ⟨trivial, hγ _⟩
  have hc : ∀ i, Continuous fun x : ℝ × ℝ ↦ tangentCoord (γ x.2) (H x.1 (γ x.2) i) := fun i ↦
    continuous_tangentCoord.comp (hpt.prodMk ((continuous_apply i).comp hHc))
  exact ((continuous_ofReal.comp (Real.continuous_cos.comp (hφ.comp continuous_snd))).mul
    (hc 0)).sub
      ((continuous_ofReal.comp (Real.continuous_sin.comp (hφ.comp continuous_snd))).mul (hc 1))

/-- If mutually inverse maps of the cylinder, the identity at heights beyond `R` in absolute
value, carry the frame turned by `φ` to one isotopic to the coordinate frame relative to those
heights, then `φ` takes the same value below and above. -/
theorem twistAngle_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (hR : 0 < R)
    {f g : SurfaceSpace → SurfaceSpace} {H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace}
    (hf : MapsTo f cylinderSet cylinderSet) (hgf : LeftInvOn g f cylinderSet)
    (hfs : ContDiffOn ℝ ∞ f cylinderSet)
    (hfK : ∀ p ∈ cylinderSet, R ≤ |p.1| → f p = p)
    (hH : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2) (univ ×ˢ cylinderSet))
    (hH' : ∀ τ, ∀ p ∈ cylinderSet, IsTangentFrame cylinderSet p (H τ p))
    (hHK : ∀ τ, ∀ p ∈ cylinderSet, R ≤ |p.1| → H τ p = turnedFrame 0 p)
    (hH0 : ∀ p ∈ cylinderSet, ∀ i,
      H 0 (f p) i = fderivWithin ℝ f cylinderSet p (turnedFrame φ p i))
    (hH1 : ∀ p ∈ cylinderSet, H 1 p = turnedFrame 0 p) :
    φ (-(R + 1)) = φ (R + 1) := by
  set γ : ℝ → SurfaceSpace := fun s ↦ f (line s)
  have hγ : ∀ s, γ s ∈ cylinderSet := fun s ↦ hf (line_mem s)
  have hinj : Function.Injective γ := fun a b h ↦
    congrArg Prod.fst (hgf.injOn (line_mem a) (line_mem b) h)
  have hfar : ∀ s : ℝ, R ≤ |s| → γ s = line s := fun s hs ↦ hfK _ (line_mem s) hs
  have hγd : ContDiff ℝ 1 γ :=
    (hfs.of_le (by simp)).comp_contDiff (contDiff_id.prodMk contDiff_const) line_mem
  have hγc : Continuous γ := hγd.continuous
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ → ℝ → ℂ, ∀ τ s, J τ s = turnBack (φ s) (γ s) (H τ (γ s)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hJ : Continuous fun x : ℝ × ℝ ↦ J x.1 x.2 := by
    simp only [hJdef]
    exact continuous_turnBack hφ.continuous hγc hγ hH
  have hJne : ∀ τ s, J τ s ≠ 0 := fun τ s ↦
    hJdef τ s ▸ turnBack_ne_zero (hH' τ (γ s) (hγ s)) (φ s)
  have hJend : ∀ τ s, R ≤ |s| → J τ s = exp ((-φ s : ℝ) * I) := fun τ s hs ↦ by
    rw [hJdef, hHK τ (γ s) (hγ s) (by rw [hfar s hs]; exact hs),
      turnBack_turnedFrame_zero (hγ s)]
  have hJ1 : ∀ s, J 1 s = exp ((-φ s : ℝ) * I) := fun s ↦ by
    rw [hJdef, hH1 (γ s) (hγ s), turnBack_turnedFrame_zero (hγ s)]
  have hvel : ∀ s, HasDerivAt γ
      (fderivWithin ℝ f cylinderSet (line s) ((1 : ℝ), (0 : ℝ × Ambient))) s := fun s ↦
    ((hfs _ (line_mem s)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivAt s
      (hasDerivAt_line s) (Filter.Eventually.of_forall line_mem)
  have hJ0 : ∀ s, tangentCoord (γ s)
      (fderivWithin ℝ f cylinderSet (line s) ((1 : ℝ), (0 : ℝ × Ambient))) = J 0 s := fun s ↦ by
    rw [hJdef, turnBack_eq, height_eq_turnedFrame φ s, map_add, map_smul, map_smul,
      ← hH0 _ (line_mem s), ← hH0 _ (line_mem s)]
  have hR' : ∀ s, |s| = R + 1 → R ≤ |s| := fun s hs ↦ by linarith
  have hneg : |-(R + 1)| = R + 1 := by rw [abs_neg, abs_of_pos (by linarith)]
  have hv : (fun s ↦ tangentCoord (γ s) (deriv γ s)) = J 0 :=
    funext fun s ↦ (congrArg (tangentCoord (γ s)) (hvel s).deriv).trans (hJ0 s)
  have h0 : winding (J 0) (-(R + 1)) (R + 1) = 0 :=
    hv ▸ winding_tangentCoord_eq_zero hγd hγ hinj (fun s ↦ congrFun hv s ▸ hJne 0 s) hfar
  have h1 := winding_eq_of_homotopy (a := -(R + 1)) (b := R + 1) hJ hJne
    (fun τ ↦ (hJend τ _ (hR' _ hneg)).trans (hJend 0 _ (hR' _ hneg)).symm)
    (fun τ ↦ (hJend τ _ (hR' _ (abs_of_pos (by linarith)))).trans
      (hJend 0 _ (hR' _ (abs_of_pos (by linarith)))).symm) 1
  rw [h0, winding_polar (r := fun _ ↦ 1) (θ := fun s ↦ -φ s) continuous_const (fun _ ↦ one_pos)
    hφ.continuous.neg fun s ↦ by rw [hJ1 s]; simp, div_eq_zero_iff] at h1
  rcases h1 with h | h
  · linarith
  · exact absurd h Real.two_pi_pos.ne'


end CobordismLow.TwistedCylinder
