/-
Pure braids of two points of the plane turning about the origin, as links of two arcs in the
thickened plane that run from the points `(∓1, 0)` to the points `(∓1, 1)` above them.
-/
import Canon.Lemmas.Clasper.TurnLink

/-!
# Turning braids over the points `-1` and `1`

The link `Clasper.turnLink θ` swept by the two turning points has the pattern given by the
positions of the points at the times `0` and `1`.  When the angle `θ` is a whole number of turns
at both times, these positions are `-1` and `1`, and the same arcs form a link of the pattern
that places both ends of the `i`-th arc over `Clasper.basePoints i`.  This file names these links
for the angles `Clasper.stepAngle m` and `Clasper.twoStepAngle a b`:

* `Clasper.Link.withPattern`: a link seen as a link of another pattern with the same end points;
* `Clasper.turnBraid m`: the pure braid of `m` full turns;
* `Clasper.twoTurnBraid a b`: the pure braid of `a` full turns made during the first half of the
  time followed by `b` full turns made during the second half.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-- A link seen as a link of another pattern: if the arcs of `γ` start at the points `P' (i, false)`
and end at the points `P' (i, true)`, then the same arcs and circles form a link of the pattern
`P'`. -/
def Link.withPattern {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {a c : ℕ} {P : Fin a × Bool → M} (γ : Link I M P c)
    (P' : Fin a × Bool → M) (h0 : ∀ i, γ.arc i (0 : unitInterval) = P' (i, false))
    (h1 : ∀ i, γ.arc i (1 : unitInterval) = P' (i, true)) : Link I M P' c :=
  { γ with arc_zero' := h0, arc_one' := h1 }

/-- A link seen as a link of another pattern has the same arcs. -/
theorem Link.withPattern_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {a c : ℕ} {P : Fin a × Bool → M} (γ : Link I M P c)
    (P' : Fin a × Bool → M) (h0 : ∀ i, γ.arc i (0 : unitInterval) = P' (i, false))
    (h1 : ∀ i, γ.arc i (1 : unitInterval) = P' (i, true)) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    (γ.withPattern P' h0 h1).arc i t = γ.arc i t := rfl

/-- The angle of `m` full turns along the smooth step vanishes at the time `0`. -/
theorem stepAngle_zero (m : ℤ) : stepAngle m 0 = 0 := by
  simp [stepAngle]

/-- The angle of `m` full turns along the smooth step is `m` at the time `1`. -/
theorem stepAngle_one (m : ℤ) : stepAngle m 1 = m := by
  simp [stepAngle]

/-- The angle of `a` full turns followed by `b` full turns vanishes at the time `0`. -/
theorem twoStepAngle_zero (a b : ℤ) : twoStepAngle a b 0 = 0 := by
  unfold twoStepAngle
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (2 * 0 : ℝ) ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by norm_num : (2 * 0 - 1 : ℝ) ≤ 0)]
  ring

/-- The angle of `a` full turns followed by `b` full turns is `a + b` at the time `1`. -/
theorem twoStepAngle_one (a b : ℤ) : twoStepAngle a b 1 = ((a + b : ℤ) : ℝ) := by
  unfold twoStepAngle
  rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1)]
  push_cast
  ring

/-- The pure braid of `m` full turns: the link of two arcs in the thickened plane swept by the
points `∓ exp (2π i m s(t))`, where `s` is the smooth step, seen as a link whose `i`-th arc runs
from `(basePoints i, 0)` to `(basePoints i, 1)`. -/
def turnBraid (m : ℤ) :
    Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)
      (fun e : Fin 2 × Bool => (basePoints e.1, if e.2 then (1 : unitInterval) else 0)) 0 :=
  (turnLink (stepAngle m) (contDiff_stepAngle m)).withPattern _
    (fun i => Prod.ext (turnPath_of_int (m := 0) (by simpa using stepAngle_zero m) i) rfl)
    (fun i => Prod.ext (turnPath_of_int (m := m) (by simpa using stepAngle_one m) i) rfl)

/-- The `i`-th arc of the pure braid of `m` full turns. -/
theorem turnBraid_arc (m : ℤ) (i : Fin 2) (t : unitInterval) :
    (turnBraid m).arc i t = (turnPath (stepAngle m) i t, t) := rfl

/-- The pure braid of `a` full turns made during the first half of the time followed by `b` full
turns made during the second half, seen as a link whose `i`-th arc runs from `(basePoints i, 0)`
to `(basePoints i, 1)`. -/
def twoTurnBraid (a b : ℤ) :
    Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)
      (fun e : Fin 2 × Bool => (basePoints e.1, if e.2 then (1 : unitInterval) else 0)) 0 :=
  (turnLink (twoStepAngle a b) (contDiff_twoStepAngle a b)).withPattern _
    (fun i => Prod.ext (turnPath_of_int (m := 0) (by simpa using twoStepAngle_zero a b) i) rfl)
    (fun i => Prod.ext (turnPath_of_int (m := a + b) (by simpa using twoStepAngle_one a b) i) rfl)

/-- The `i`-th arc of the pure braid of `a` full turns followed by `b` full turns. -/
theorem twoTurnBraid_arc (a b : ℤ) (i : Fin 2) (t : unitInterval) :
    (twoTurnBraid a b).arc i t = (turnPath (twoStepAngle a b) i t, t) := rfl

/-- Halfway through a full turn made along the smooth step the first of the two turning points
is not at `-1`. -/
theorem turnPath_stepAngle_one_half_ne : turnPath (stepAngle 1) 0 (1 / 2) ≠ -1 := by
  intro h1
  unfold turnPath stepAngle at h1
  simp only [Int.cast_one, one_mul, if_true] at h1
  apply exp_ne_one_of_mem_Ioo smoothTransition_half_mem.1 smoothTransition_half_mem.2
  have h7 : (-1 : ℂ) * Complex.exp
      ((2 * Real.pi * Real.smoothTransition (1 / 2) : ℝ) * Complex.I) = -1 * 1 := by
    rw [h1]; norm_num
  exact mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0) h7

end Clasper
