/-
Spheres that a bounded homeomorphism carries onto the boundary of a tetrahedron.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Canon.Lemmas.Jordan.Subdivision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Standard spheres

A set is a standard sphere within `K` if a homeomorphism of space with `K` pieces, which moves only
a bounded set, carries it onto the boundary of a tetrahedron.  Space is the plane times the axis of
heights.

## Main definitions

* `LowDimensionalTopology.Tower.IsStandardSphere`.
* `LowDimensionalTopology.Tower.IsDiscWithRim`: an embedded closed disc and its rim.
* `LowDimensionalTopology.Tower.atLevel`: the plane at a height, as the complex numbers.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of space with `K` pieces, moving only a bounded set, carries the set onto the
boundary of a tetrahedron. -/
def IsStandardSphere (K : ℕ) (S : Set Space3) : Prop :=
  ∃ (h : Space3 ≃ₜ Space3) (b : AffineBasis (Fin 4) ℝ Space3), HasPieces K h ∧
    Bornology.IsBounded {x | h x ≠ x} ∧ h '' S = frontier (convexHull ℝ (range b))

/-- More pieces may be allowed. -/
theorem IsStandardSphere.mono {K L : ℕ} {S : Set Space3} (h : IsStandardSphere K S) (hKL : K ≤ L) :
    IsStandardSphere L S := by
  obtain ⟨g, b, hg, hid, hS⟩ := h
  exact ⟨g, b, hg.mono hKL, hid, hS⟩

/-- The set `X` is the image of the closed disc under an embedding that takes the circle to `Z`. -/
def IsDiscWithRim (X Z : Set Space3) : Prop :=
  ∃ j : ℂ → Space3, ContinuousOn j (Metric.closedBall 0 1) ∧ InjOn j (Metric.closedBall 0 1) ∧
    j '' Metric.closedBall 0 1 = X ∧ j '' Metric.sphere 0 1 = Z

/-- The rim lies in the disc. -/
theorem IsDiscWithRim.rim_subset {X Z : Set Space3} (h : IsDiscWithRim X Z) : Z ⊆ X := by
  obtain ⟨j, -, -, rfl, rfl⟩ := h
  exact image_mono Metric.sphere_subset_closedBall

/-- A disc is compact. -/
theorem IsDiscWithRim.isCompact {X Z : Set Space3} (h : IsDiscWithRim X Z) : IsCompact X := by
  obtain ⟨j, hj, -, rfl, -⟩ := h
  exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hj

/-- The point of space over `z` at the height `t`. -/
def atLevel (t : ℝ) (z : ℂ) : Space3 :=
  WithLp.toLp 2 ![z.re, z.im, t]

/-- The height of a point over the plane. -/
@[simp]
theorem atLevel_apply_two (t : ℝ) (z : ℂ) : atLevel t z 2 = t := by
  simp [atLevel]

/-- Points at different places or heights differ. -/
theorem atLevel_injective {s t : ℝ} {z w : ℂ} (h : atLevel s z = atLevel t w) : s = t ∧ z = w := by
  have h0 := congrArg (fun x : Space3 => x 0) h
  have h1 := congrArg (fun x : Space3 => x 1) h
  have h2 := congrArg (fun x : Space3 => x 2) h
  simp only [atLevel] at h0 h1 h2
  exact ⟨by simpa using h2, Complex.ext (by simpa using h0) (by simpa using h1)⟩

/-- The point at a level is continuous in both variables. -/
theorem continuous_atLevel : Continuous fun q : ℝ × ℂ => atLevel q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

end LowDimensionalTopology.Tower
