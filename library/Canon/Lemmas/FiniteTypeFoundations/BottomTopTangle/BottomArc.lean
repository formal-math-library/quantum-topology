/-
The geometry of an unknotted arc on the bottom face of the cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# An unknotted arc on the bottom face of the cube

The tube about the half circle in the plane of middle depth from the right bottom point to the
left one, with the blackboard framing, and the turning of its disc coordinate.  No definition of
tangles is used.

## Main definitions

* `FiniteTypeFoundations.bottomArc`: the tube.
* `FiniteTypeFoundations.twistDisc n`: the disc coordinate turned `n` times.
-/

open Set Topology Metric

noncomputable section

namespace FiniteTypeFoundations

/-- The parameters of the tube: the position along the arc and the disc coordinate. -/
abbrev ArcParam : Type :=
  unitInterval × closedBall (0 : ℂ) 2

/-- The point with parameters `(t, w)` of the tube around the trivial bottom component: at the
angle `π t` on the half circle of radius `1/4 + w.im / 12` about the middle of the bottom line,
moved to the viewer by `w.re / 12`. -/
def bottomArcPoint (p : ArcParam) : Space :=
  !₂[(1 / 4 + (p.2 : ℂ).im / 12) * Real.cos (Real.pi * p.1), -((p.2 : ℂ).re / 12),
    -1 + (1 / 4 + (p.2 : ℂ).im / 12) * Real.sin (Real.pi * p.1)]

theorem bottomArcPoint_bounds (p : ArcParam) :
    (p.2 : ℂ).re ∈ Icc (-2 : ℝ) 2 ∧ 1 / 12 ≤ 1 / 4 + (p.2 : ℂ).im / 12 ∧
      1 / 4 + (p.2 : ℂ).im / 12 ≤ 5 / 12 ∧ 0 ≤ Real.sin (Real.pi * p.1) := by
  have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hw)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hw)
  exact ⟨h1, by linarith, by linarith,
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [p.1.2.1, Real.pi_pos])
      (by nlinarith [p.1.2.2, Real.pi_pos])⟩

theorem bottomArcPoint_mem (p : ArcParam) : bottomArcPoint p ∈ standardCube := by
  obtain ⟨⟨h1, h1'⟩, h2, h3, h6⟩ := bottomArcPoint_bounds p
  have h4 := Real.cos_le_one (Real.pi * p.1)
  have h4' := Real.neg_one_le_cos (Real.pi * p.1)
  have h5 := Real.sin_le_one (Real.pi * p.1)
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    simp [bottomArcPoint] <;> nlinarith

/-- The tube around the trivial bottom component. -/
def bottomArc : C(ArcParam, ↥standardCube) :=
  ⟨fun p => ⟨bottomArcPoint p, bottomArcPoint_mem p⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> fun_prop⟩

theorem bottomArc_injective : Function.Injective bottomArc := by
  intro p p' h
  have hx := congrArg (fun q : ↥standardCube => (q : Space) 0) h
  have hy := congrArg (fun q : ↥standardCube => (q : Space) 1) h
  have hz := congrArg (fun q : ↥standardCube => (q : Space) 2) h
  simp [bottomArc, bottomArcPoint] at hx hy hz
  obtain ⟨-, hR, -, -⟩ := bottomArcPoint_bounds p
  obtain ⟨-, hR', -, -⟩ := bottomArcPoint_bounds p'
  set R := 1 / 4 + (p.2 : ℂ).im / 12 with hRdef
  set R' := 1 / 4 + (p'.2 : ℂ).im / 12 with hR'def
  simp only [one_div] at hRdef hR'def
  rw [← hRdef, ← hR'def] at hx hz
  have hsq : R ^ 2 = R' ^ 2 := by
    linear_combination (R * Real.cos (Real.pi * p.1) + R' * Real.cos (Real.pi * p'.1)) * hx +
      (R * Real.sin (Real.pi * p.1) + R' * Real.sin (Real.pi * p'.1)) * hz -
      R ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * p.1) +
      R' ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * p'.1)
  have hRR := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hsq
  have him : (p.2 : ℂ).im = (p'.2 : ℂ).im := by rw [hRdef, hR'def] at hRR; linarith
  rw [hRR] at hx
  have mem : ∀ q : ArcParam, Real.pi * q.1 ∈ Icc 0 Real.pi := fun q =>
    ⟨by nlinarith [q.1.2.1, Real.pi_pos], by nlinarith [q.1.2.2, Real.pi_pos]⟩
  have ht := Real.injOn_cos (mem p) (mem p') (mul_left_cancel₀ (by linarith) hx)
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero ht))
    (Subtype.ext (Complex.ext (by linarith) him))

/-- The disc coordinate turned `n` times along the component. -/
def twistDisc (n : ℤ) : C(ArcParam, ArcParam) :=
  ⟨fun p => (p.1, ⟨Circle.exp (2 * Real.pi * n * p.1) * (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 p.2.2⟩), by fun_prop⟩

theorem twistDisc_injective (n : ℤ) : Function.Injective (twistDisc n) := by
  rintro ⟨t, w⟩ ⟨t', w'⟩ h
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero _)
    (congrArg Subtype.val h2)))

theorem twistDisc_zero (n : ℤ) (w : closedBall (0 : ℂ) 2) : twistDisc n (0, w) = (0, w) :=
  Prod.ext rfl (Subtype.ext (by simp [twistDisc]))

theorem twistDisc_one (n : ℤ) (w : closedBall (0 : ℂ) 2) : twistDisc n (1, w) = (1, w) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (Circle.exp (2 * Real.pi * n * ((1 : unitInterval) : ℝ)) : ℂ) * w = w
  rw [Set.Icc.coe_one, mul_one, show 2 * Real.pi * n = (n : ℝ) * (2 * Real.pi) by ring,
    Circle.exp_int_mul_two_pi]
  simp

/-- The initial disc of the arc is the standard one. -/
theorem bottomArc_zero (w : closedBall (0 : ℂ) 2) :
    bottomArc (0, w) = cubeParam (endPoint (Sum.inr 0 : ArcIndex 0 1) false w) := by
  refine Subtype.ext ?_
  obtain ⟨⟨h1, h1'⟩, h2, h3, -⟩ := bottomArcPoint_bounds (0, w)
  change bottomArcPoint (0, w) = (endPoint _ false (w : ℂ) : Space)
  refine PiLp.ext fun i => ?_
  simp only [endPoint, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd, pairPoint,
    ArcIndex.isTop, facePoint, squarePoint, modelBottom]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ContinuousMap.coe_mk]
  rw [projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 by simp; constructor <;> linarith),
    projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
  fin_cases i <;> simp [bottomArcPoint, vertical] <;> ring

/-- The final disc of the arc is the standard one. -/
theorem bottomArc_one (w : closedBall (0 : ℂ) 2) :
    bottomArc (1, w) = cubeParam (endPoint (Sum.inr 0 : ArcIndex 0 1) true w) := by
  refine Subtype.ext ?_
  obtain ⟨⟨h1, h1'⟩, h2, h3, -⟩ := bottomArcPoint_bounds (1, w)
  change bottomArcPoint (1, w) = (endPoint _ true (w : ℂ) : Space)
  refine PiLp.ext fun i => ?_
  simp only [endPoint, ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd, pairPoint,
    ArcIndex.isTop, facePoint, squarePoint, modelBottom]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, ContinuousMap.coe_mk]
  rw [projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 by simp; constructor <;> linarith),
    projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
  fin_cases i <;> simp [bottomArcPoint, vertical] <;> ring

/-- Between its ends the arc misses the boundary of the cube. -/
theorem bottomArc_notMem_boundary (t : unitInterval) (w : closedBall (0 : ℂ) 2) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : bottomArc (t, w) ∉ TopManifold.boundary 3 standardCube := by
  rw [mem_boundary_standardCube, not_not]
  obtain ⟨⟨a1, a1'⟩, a2, a3, -⟩ := bottomArcPoint_bounds (t, w)
  have c := Real.cos_le_one (Real.pi * t)
  have c' := Real.neg_one_le_cos (Real.pi * t)
  have d := Real.sin_le_one (Real.pi * t)
  have d' : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)))
    (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)))
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
    simp [bottomArc, bottomArcPoint] <;> nlinarith

end FiniteTypeFoundations
