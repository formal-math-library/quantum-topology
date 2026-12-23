/-
Examples of links in a thickened manifold: vertical arcs, and the braids made by two points of the
plane turning about the origin.
-/
import Canon.Lemmas.Clasper.SweptLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Vertical arcs and turning braids

Over a manifold without boundary the constant paths sweep the link of vertical arcs
`{x i} × [0, 1]`, the trivial string link.

In the thickened plane `ℂ × [0, 1]` the two points `-1` and `1`, turned about the origin by the
angle `2π θ(t)` at the time `t`, sweep a link of two arcs, `Clasper.turnLink θ`.  The angles
`Clasper.stepAngle m` (`m` full turns) and `Clasper.twoStepAngle a b` (`a` full turns during the
first half of the time, then `b` full turns) are flat at the ends, so that the corresponding
braids can be stacked smoothly.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- On a manifold without boundary the constant function `1` vanishes on the boundary. -/
theorem exists_boundary_function [BoundarylessManifold I S] (y y' : S) :
    ∃ ρ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ z ∈ I.boundary S, ρ z = 0) ∧ ρ y ≠ 0 ∧ ρ y' ≠ 0 := by
  refine ⟨fun _ => 1, contMDiff_const, fun z hz => ?_, one_ne_zero, one_ne_zero⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
  exact absurd hz (notMem_empty z)

/-- The trivial string link over distinct points `x 0, …, x (n - 1)` of a manifold without
boundary: the `i`-th arc is `{x i} × [0, 1]`, run upwards. -/
def trivialStringLink [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S] (x : Fin n → S)
    (hx : Function.Injective x) :
    Link (I.prod (𝓡∂ 1)) (S × unitInterval)
      (fun e : Fin n × Bool => (x e.1, if e.2 then (1 : unitInterval) else 0)) 0 :=
  ofPaths (fun i _ => x i) (fun _ => contMDiff_const) (fun _ _ _ h => hx h)
    (fun i t => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun i => exists_boundary_function (x i) (x i))

/-- The `i`-th arc of the trivial string link is `t ↦ (x i, t)`. -/
theorem trivialStringLink_arc [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
    (x : Fin n → S) (hx : Function.Injective x) (i : Fin n) (t : unitInterval) :
    (trivialStringLink (I := I) x hx).arc i t = (x i, t) := rfl

/-- Two points of the plane turning about the origin: at the time `t` they sit at
`∓ exp (2π i θ(t))`. -/
def turnPath (θ : ℝ → ℝ) (i : Fin 2) (t : ℝ) : ℂ :=
  (if i = 0 then -1 else 1) * Complex.exp ((2 * Real.pi * θ t : ℝ) * Complex.I)

theorem contDiff_turnPath {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (i : Fin 2) :
    ContDiff ℝ ∞ (turnPath θ i) := by
  unfold turnPath
  refine contDiff_const.mul (ContDiff.cexp ?_)
  refine ContDiff.mul ?_ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hθ)

/-- The two turning points never meet. -/
theorem turnPath_ne (θ : ℝ → ℝ) (i j : Fin 2) (t : ℝ) (h : turnPath θ i t = turnPath θ j t) :
    i = j := by
  unfold turnPath at h
  have he := Complex.exp_ne_zero ((2 * Real.pi * θ t : ℝ) * Complex.I)
  have h2 := mul_right_cancel₀ he h
  fin_cases i <;> fin_cases j <;> simp at h2 ⊢
  · have : (2 : ℂ) = 0 := by linear_combination -h2
    norm_num at this
  · have : (2 : ℂ) = 0 := by linear_combination h2
    norm_num at this

/-- The link in the thickened plane swept by the two turning points. -/
def turnLink (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)
      (fun e : Fin 2 × Bool =>
        (turnPath θ e.1 ((if e.2 then (1 : unitInterval) else 0 : unitInterval) : ℝ),
          if e.2 then (1 : unitInterval) else 0)) 0 :=
  ofPaths (fun i (t : unitInterval) => turnPath θ i t)
    (fun i => (contDiff_turnPath hθ i).contMDiff.comp contMDiff_subtypeVal_Icc)
    (fun i j t h => turnPath_ne θ i j t h)
    (fun i t => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun i => exists_boundary_function _ _)

/-- The `i`-th arc of the link swept by the turning points. -/
theorem turnLink_arc (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (i : Fin 2) (t : unitInterval) :
    (turnLink θ hθ).arc i t = (turnPath θ i t, t) := rfl

/-- When the angle is a whole number of turns the two points are at `-1` and `1`. -/
theorem turnPath_of_int {θ : ℝ → ℝ} {t : ℝ} {m : ℤ} (h : θ t = m) (i : Fin 2) :
    turnPath θ i t = if i = 0 then -1 else 1 := by
  unfold turnPath
  rw [h]
  have : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I = m * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The two points `-1` and `1` of the plane. -/
def basePoints (i : Fin 2) : ℂ := if i = 0 then -1 else 1

/-- The angle of `m` full turns made along the smooth step. -/
def stepAngle (m : ℤ) (t : ℝ) : ℝ := m * Real.smoothTransition t

theorem contDiff_stepAngle (m : ℤ) : ContDiff ℝ ∞ (stepAngle m) :=
  contDiff_const.mul Real.smoothTransition.contDiff

/-- The angle of `a` full turns made in the first half of the time followed by `b` full turns in
the second half. -/
def twoStepAngle (a b : ℤ) (t : ℝ) : ℝ :=
  a * Real.smoothTransition (2 * t) + b * Real.smoothTransition (2 * t - 1)

theorem contDiff_twoStepAngle (a b : ℤ) : ContDiff ℝ ∞ (twoStepAngle a b) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- Angles that differ by a whole number of turns give the same position. -/
theorem turnPath_add_int {θ θ' : ℝ → ℝ} (i : Fin 2) {t t' : ℝ} (m : ℤ)
    (h : θ' t' = m + θ t) : turnPath θ' i t' = turnPath θ i t := by
  unfold turnPath
  rw [h]
  have : ((2 * Real.pi * ((m : ℝ) + θ t) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * θ t : ℝ) : ℂ) * Complex.I + m * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem smoothTransition_half_mem : 0 < Real.smoothTransition (1 / 2) ∧
    Real.smoothTransition (1 / 2) < 1 :=
  ⟨Real.smoothTransition.pos_of_pos (by norm_num),
    Real.smoothTransition.lt_one_of_lt_one (by norm_num)⟩

/-- A rotation by a proper fraction of a turn is not the identity. -/
theorem exp_ne_one_of_mem_Ioo {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have h2 : (s : ℂ) = m := by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    apply mul_right_cancel₀ hpi
    rw [← hm]
    push_cast
    ring
  have h3 : s = m := by exact_mod_cast h2
  rw [h3] at h0 h1
  have h4 : (0 : ℤ) < m := by exact_mod_cast h0
  have h5 : m < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- After half a turn the point that started at `-1` is at `1`. -/
theorem turnPath_halfAngle_one : turnPath (fun t => t / 2) 0 1 = 1 := by
  unfold turnPath
  have h2 : ((2 * Real.pi * ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  rw [h2, Complex.exp_pi_mul_I]
  norm_num

/-- Without any turn the two points stay at `-1` and `1`. -/
theorem turnPath_stepAngle_zero (i : Fin 2) (t : ℝ) : turnPath (stepAngle 0) i t = basePoints i :=
  turnPath_of_int (m := 0) (by simp [stepAngle]) i

/-- A quarter of the time into a full turn made during the first half of the time, the first
point has left its initial position `-1`. -/
theorem turnPath_twoStepAngle_quarter_ne : turnPath (twoStepAngle 1 0) 0 (1 / 4) ≠ -1 := by
  intro h1
  unfold turnPath twoStepAngle at h1
  have h4 : Real.smoothTransition (2 * (1 / 4) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h5 : (2 * (1 / 4) : ℝ) = 1 / 2 := by norm_num
  rw [h4, h5] at h1
  simp only [Int.cast_zero, mul_zero, Int.cast_one, one_mul, add_zero, if_true] at h1
  have h6 := exp_ne_one_of_mem_Ioo smoothTransition_half_mem.1 smoothTransition_half_mem.2
  apply h6
  have h7 : (-1 : ℂ) * Complex.exp
      ((2 * Real.pi * Real.smoothTransition (1 / 2) : ℝ) * Complex.I) = -1 * 1 := by
    rw [h1]; norm_num
  exact mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0) h7

end Clasper
