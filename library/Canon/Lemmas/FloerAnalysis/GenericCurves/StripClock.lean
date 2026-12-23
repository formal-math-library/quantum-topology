/-
Clocks for the discs near a given disc in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic

/-!
# Clocks along a disc

The discs near a given disc in a symmetric product of a surface can be told apart by the positions
of the points of their tuples. A clock is the mean position of one point over a small rectangle in
the strip.

## Main definition

* `FloerAnalysis.GenericCurves.IsStripClock`: what is needed for a clock.
-/

open Manifold Metric Set SymmetricProductSpace
open scoped ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The functions `α` and `β` are zero off a small rectangle in the strip. For the parameters in it
the tuple `q` has different points, which are not in the set `K`. On a much larger disc one of them,
but no other, is in the disc of radius `r` about `c`, in the coordinates `φ`, and near its
centre. -/
structure IsStripClock (q : ℂ → SymmetricProductSpace S d) (K : Set S)
    (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (α β : ℝ → ℝ) : Prop where
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  closedBall_subset : closedBall c r ⊆ φ.target
  disjoint : Disjoint (φ.symm '' closedBall c r) K
  contDiff_re : ContDiff ℝ ∞ α
  contDiff_im : ContDiff ℝ ∞ β
  tsupport_subset : tsupport α ⊆ Ioo 0 1
  hasCompactSupport : HasCompactSupport β
  exists_subset_ball : ∃ z, ∃ s > 0, tsupport α ×ℂ tsupport β ⊆ ball z s ∧
    ∀ ζ ∈ closedBall z (2 * s), ζ.re ∈ Ioo 0 1 ∧ q ζ ∈ onePoint φ c r d ∧
      ‖coordinate φ c r (q ζ)‖ < r / 8
  nodup (ζ : ℂ) (hα : ζ.re ∈ tsupport α) (hβ : ζ.im ∈ tsupport β) : (points (q ζ)).Nodup
  notMem (ζ : ℂ) (hα : ζ.re ∈ tsupport α) (hβ : ζ.im ∈ tsupport β) (s : S)
    (hs : s ∈ points (q ζ)) : s ∉ K

namespace IsStripClock

variable {q : ℂ → SymmetricProductSpace S d} {K : Set S} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ}
  {r : ℝ} {α β : ℝ → ℝ} (h : IsStripClock q K φ c r α β) (ζ : ℂ) (hα : ζ.re ∈ tsupport α)
  (hβ : ζ.im ∈ tsupport β)

include h hα hβ

/-- The clock sees one point. -/
theorem mem_onePoint : q ζ ∈ onePoint φ c r d := by
  obtain ⟨z, s, hs, h1, h2⟩ := h.exists_subset_ball
  have h3 := mem_ball.1 (h1 ⟨hα, hβ⟩)
  exact (h2 ζ (mem_closedBall.2 (by linarith))).2.1

/-- The point that the clock sees is near the centre of the disc. -/
theorem norm_coordinate_lt : ‖coordinate φ c r (q ζ)‖ < r / 8 := by
  obtain ⟨z, s, hs, h1, h2⟩ := h.exists_subset_ball
  have h3 := mem_ball.1 (h1 ⟨hα, hβ⟩)
  exact (h2 ζ (mem_closedBall.2 (by linarith))).2.2

end IsStripClock

end FloerAnalysis.GenericCurves
