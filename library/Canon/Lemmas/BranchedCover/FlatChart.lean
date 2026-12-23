/-
Flat charts of a space along a subset, and their meridians.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Path

/-!
# Flat charts and meridians

A subset `B` of a space `X` is *flat* near a point when a neighbourhood of the point in `X` is a
copy of `ℂ × ℝ` in which `B` is the axis `z = 0`; a link in a 3-manifold is flat near each of
its points, and so is the preimage of the link in a double covering branched along it.  A small
circle around the axis in such a chart is a *meridian* of `B`.

## Main definitions

* `BranchedCover.FlatChart X B`: an open subset of `X` with a homeomorphism onto `ℂ × ℝ` that
  carries the points of `B` in it onto the axis.
* `BranchedCover.FlatChart.base`: the point with the coordinates `(1, 0)`, in the complement
  of `B`.
* `BranchedCover.FlatChart.meridian`: the loop `t ↦ (exp (2 π i t), 0)` of the complement of
  `B`.
-/

open Set

noncomputable section

namespace BranchedCover

/-- A flat chart of a pair `(X, B)`: an open subset of `X` with a homeomorphism onto `ℂ × ℝ`
that carries the points of `B` in it onto the axis `z = 0`. -/
structure FlatChart (X : Type*) [TopologicalSpace X] (B : Set X) where
  /-- The domain of the chart. -/
  source : Set X
  /-- The domain is open. -/
  isOpen_source : IsOpen source
  /-- The homeomorphism of the domain onto `ℂ × ℝ`. -/
  toHomeomorph : source ≃ₜ ℂ × ℝ
  /-- The points of `B` in the domain are those sent to the axis. -/
  mem_iff : ∀ x : source, (x : X) ∈ B ↔ (toHomeomorph x).1 = 0

namespace FlatChart

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-- The point of the complement of `B` with the coordinates `(exp (i θ), 0)` in a flat chart. -/
def circlePt (c : FlatChart X B) (θ : ℝ) : ↥Bᶜ :=
  ⟨c.toHomeomorph.symm (Complex.exp (θ * Complex.I), 0), fun h => by
    have h1 := (c.mem_iff _).1 h
    rw [Homeomorph.apply_symm_apply] at h1
    exact Complex.exp_ne_zero _ h1⟩

/-- The point `circlePt c θ` has the coordinates `(exp (i θ), 0)`. -/
theorem coe_circlePt (c : FlatChart X B) (θ : ℝ) :
    (c.circlePt θ : X) = c.toHomeomorph.symm (Complex.exp (θ * Complex.I), 0) :=
  rfl

/-- The points `(exp (i θ), 0)` of a flat chart depend continuously on `θ`. -/
theorem continuous_circlePt (c : FlatChart X B) : Continuous c.circlePt :=
  Continuous.subtype_mk (continuous_subtype_val.comp (c.toHomeomorph.symm.continuous.comp
    (by fun_prop))) _

/-- The base point of the meridian of a flat chart: the point with the coordinates `(1, 0)`. -/
def base (c : FlatChart X B) : ↥Bᶜ := c.circlePt 0

/-- The meridian of a flat chart: the loop `t ↦ (exp (2 π i t), 0)` around the axis, in the
complement of `B`. -/
def meridian (c : FlatChart X B) : Path c.base c.base where
  toFun t := c.circlePt (2 * Real.pi * t)
  continuous_toFun := c.continuous_circlePt.comp (by fun_prop)
  source' := by simp [base]
  target' := by
    apply Subtype.ext
    simp [base, circlePt, Complex.exp_two_pi_mul_I]

/-- The meridian of a flat chart at the time `t` is the point with the coordinates
`(exp (2 π i t), 0)`. -/
theorem meridian_apply (c : FlatChart X B) (t : unitInterval) :
    c.meridian t = c.circlePt (2 * Real.pi * t) :=
  rfl

end FlatChart

end BranchedCover
