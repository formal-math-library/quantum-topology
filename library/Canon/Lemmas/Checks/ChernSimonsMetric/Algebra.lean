/-
Traceless matrices as motions of hyperbolic space at the base point.
-/
import Canon.Lemmas.Hyperbolic.GaugeVolumeForm
import Mathlib.Analysis.Complex.Basic

/-!
# Traceless matrices and infinitesimal motions

A triple `(a, b, c)` of complex numbers stands for the traceless matrix with the rows `(a, b)` and
`(c, -a)`.  As an infinitesimal motion of hyperbolic space it has a velocity at the base point and
a rotation of the tangent space there, linear maps `velocity` and `rotation`.

## Main results

* `Checks.ChernSimonsMetric.velocity_bracket`: the velocity of a commutator.
* `Checks.ChernSimonsMetric.trace_rotation_eq`: the Chern–Simons polynomial of the rotations of
  three matrices is eight times the real part of `-1/2 tr (X [Y, Z])`.
-/

open Hyperbolic.GaugeVolumeForm

noncomputable section

namespace Checks.ChernSimonsMetric

/-- The commutator of two traceless matrices. -/
def bracket (X Y : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (X.2.1 * Y.2.2 - Y.2.1 * X.2.2, 2 * (X.1 * Y.2.1 - Y.1 * X.2.1), 2 * (X.2.2 * Y.1 - Y.2.2 * X.1))

/-- The entry `(0, 1)` of a traceless matrix. -/
def upperEntry : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

/-- The entry `(1, 0)` of a traceless matrix. -/
def lowerEntry : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

/-- The velocity at the base point of the motion of a traceless matrix. -/
def velocity : Fin 3 → ℂ × ℂ × ℂ →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (upperEntry + lowerEntry), Complex.imCLM.comp (upperEntry - lowerEntry),
    (2 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))]

/-- The rotation at the base point of the motion of a traceless matrix. -/
def rotation : Fin 3 → Fin 3 → ℂ × ℂ × ℂ →L[ℝ] ℝ :=
  let A := (2 : ℝ) • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))
  let B := Complex.reCLM.comp (upperEntry - lowerEntry)
  let C := Complex.imCLM.comp (upperEntry + lowerEntry)
  ![![0, -A, -B], ![A, 0, -C], ![B, C, 0]]

/-- The rotation is skew. -/
theorem rotation_skew (k j : Fin 3) (X : ℂ × ℂ × ℂ) : rotation k j X = -rotation j k X := by
  fin_cases k <;> fin_cases j <;> simp [rotation]

/-- The velocity of a commutator. -/
theorem velocity_bracket (k : Fin 3) (X Y : ℂ × ℂ × ℂ) :
    velocity k (bracket X Y) =
      ∑ j, (rotation k j X * velocity j Y - rotation k j Y * velocity j X) := by
  fin_cases k <;>
    simp [Fin.sum_univ_three, velocity, rotation, bracket, upperEntry, lowerEntry] <;> ring

/-- The polynomial of `tr (ω ∧ dω + (2/3) ω ∧ ω ∧ ω)` for the rotation `ω` of three matrices, with
the differential of `ω` given by the commutators. -/
theorem trace_rotation_eq (X Y Z : ℂ × ℂ × ℂ) :
    ∑ i, ∑ j, (rotation i j X * -rotation j i (bracket Y Z) -
        rotation i j Y * -rotation j i (bracket X Z) +
        rotation i j Z * -rotation j i (bracket X Y) + 2 / 3 * ∑ k,
          (rotation i j X * (rotation j k Y * rotation k i Z - rotation j k Z * rotation k i Y) -
            rotation i j Y * (rotation j k X * rotation k i Z - rotation j k Z * rotation k i X) +
            rotation i j Z *
              (rotation j k X * rotation k i Y - rotation j k Y * rotation k i X))) =
      8 * (-det₃ X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 Z.1 Z.2.1 Z.2.2).re := by
  simp [Fin.sum_univ_three, rotation, bracket, upperEntry, lowerEntry, det₃]
  ring

end Checks.ChernSimonsMetric

end
