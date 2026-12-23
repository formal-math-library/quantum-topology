/-
The standard square of a vertex of a banded graph in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The standard vertex

A vertex of a planar banded graph is drawn in the square `[-1, 1]²` with three windows on its
boundary: the slot `0` at the middle of the bottom edge and the slots `1` and `2` around `1 / 2`
and `-1 / 2` on the top edge.  A band is read in the coordinate `z = t + s i`, `t` along it and
`s` across it; near its two ends it continues the square straight out of the window, with
positive Jacobian.  The width `|s| ≤ 2` is a window of half width `1 / 5`.

At the vertex of a loop the slots `1` and `2` are the two ends of the loop.  The two curves that
follow the loop on its outer and on its inner side are, in the square, the level `1` of two
gauges: vertical lines above, arcs of circles below, and a short flat piece at the bottom.

## Main definitions

* `Standardisation.stdSquare`, `Standardisation.stateRect`: the square and the inner rectangle.
* `Standardisation.windowCentre`, `Standardisation.slotSign`, `Standardisation.arm`: windows.
* `Standardisation.uGauge`, `Standardisation.outerGauge`, `Standardisation.innerGauge`.
-/

noncomputable section

open Set Complex
open scoped ContDiff

namespace Standardisation

/-- The closed square `[-1, 1]²`. -/
def stdSquare : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1

/-- The rectangle `[-3 / 5, 3 / 5] × [-1 / 2, 1 / 2]` inside the square. -/
def stateRect : Set ℂ := Icc (-(3 / 5) : ℝ) (3 / 5) ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)

/-- The outward direction of a slot along the second axis. -/
def slotSign : Fin 3 → ℝ := ![-1, 1, 1]

/-- The first coordinate of the middle of the window of a slot. -/
def slotX : Fin 3 → ℝ := ![0, 1 / 2, -(1 / 2)]

/-- The middle of the window of a slot. -/
def windowCentre (k : Fin 3) : ℂ := ⟨slotX k, slotSign k⟩

/-- The coordinate of a band, continued straight out of the window of the slot `k` at its
beginning (`b = false`, the band at `re z ≥ 0`) or at its end (`b = true`, at `re z ≤ 1`). -/
def arm (k : Fin 3) (b : Bool) (z : ℂ) : ℂ :=
  ⟨slotX k + slotSign k * (if b then 1 else -1) * z.im / 10,
    slotSign k + slotSign k * (if b then 1 - z.re else z.re)⟩

/-- The straight strip from the inner rectangle out to the window of a slot, of half width
`1 / 10`. -/
def armRect (k : Fin 3) : Set ℂ :=
  {z | |z.re - slotX k| ≤ 1 / 10 ∧ slotSign k * z.im ∈ Icc (1 / 2 : ℝ) 1}

/-- The cut-off that is `1` in directions pointing up and `0` in those well below the axis. -/
def sideWeight (z : ℂ) : ℝ := Real.smoothTransition (1 + 2 * z.im / ‖z‖)

/-- The cut-off that is `1` in directions near the downward one and `0` away from them. -/
def flatWeight (z : ℂ) : ℝ := Real.smoothTransition (-40 * z.im / ‖z‖ - 191 / 5)

/-- A gauge whose level `1` is the two lines `|re z| = w` above and the circle of radius `r`
below, flattened near the bottom. -/
def uGauge (w r : ℝ) (z : ℂ) : ℝ :=
  sideWeight z * (|z.re| / w) +
    (1 - sideWeight z) * ((flatWeight z * -z.im + (1 - flatWeight z) * ‖z‖) / r)

/-- The gauge of the curve outside a loop at its vertex. -/
def outerGauge (z : ℂ) : ℝ := uGauge (13 / 20) (4 / 5) z

/-- The gauge of the curve inside a loop at its vertex. -/
def innerGauge (z : ℂ) : ℝ := uGauge (7 / 20) (1 / 4) (z - ((4 / 5 : ℝ) : ℂ) * I)

/-- The part in the square of the curve outside a loop. -/
def outerArc : Set ℂ := {z | z.im ≤ 1 ∧ outerGauge z = 1}

/-- The part in the square of the curve inside a loop. -/
def innerArc : Set ℂ := {z | z.im ≤ 1 ∧ innerGauge z = 1}

/-- The slots have unit direction. -/
theorem slotSign_mul_self (k : Fin 3) : slotSign k * slotSign k = 1 := by
  fin_cases k <;> simp [slotSign]

/-- An arm takes the two ends of the band to the window. -/
theorem arm_end (k : Fin 3) (b : Bool) (s : ℝ) :
    (arm k b ⟨if b then 1 else 0, s⟩).im = slotSign k := by
  cases b <;> simp [arm]

/-- An arm is smooth. -/
theorem contDiff_arm (k : Fin 3) (b : Bool) : ContDiff ℝ ∞ (arm k b) := by
  have h : arm k b = fun z =>
      ((slotX k + slotSign k * (if b then 1 else -1) * z.im / 10 : ℝ) : ℂ) +
        ((slotSign k + slotSign k * (if b then 1 - z.re else z.re) : ℝ) : ℂ) * I := by
    funext z
    apply Complex.ext <;> simp [arm]
  rw [h]
  refine (ofRealCLM.contDiff.comp (contDiff_const.add
    ((contDiff_const.mul imCLM.contDiff).div_const _))).add
    ((ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul ?_))).mul contDiff_const)
  cases b
  · exact reCLM.contDiff
  · exact contDiff_const.sub reCLM.contDiff

/-- An arm is injective. -/
theorem arm_injective (k : Fin 3) (b : Bool) : Function.Injective (arm k b) := by
  intro z z' h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  cases b <;> fin_cases k <;> simp [arm, slotSign] at hre him <;>
    exact Complex.ext (by linarith) (by linarith)

/-- The weights lie in `[0, 1]`. -/
theorem sideWeight_mem (z : ℂ) : sideWeight z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weights lie in `[0, 1]`. -/
theorem flatWeight_mem (z : ℂ) : flatWeight z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- At and above the axis only the vertical lines are seen. -/
theorem uGauge_of_im_nonneg {w r : ℝ} {z : ℂ} (hz : 0 ≤ z.im) : uGauge w r z = |z.re| / w := by
  have h : sideWeight z = 1 :=
    Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right (by positivity))
  simp [uGauge, h]

end Standardisation
