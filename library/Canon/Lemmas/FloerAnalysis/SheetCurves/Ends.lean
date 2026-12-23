/-
Ends of holomorphic curves over the strip.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ENat.Basic

/-!
# Ends of curves over the strip

Let `N` be a holomorphic curve in the product of the strip `0 < re ζ < 1` with a Riemann surface,
whose edges lie on two families of circles. At the ends of the strip it can tend to a tuple of
points in which the circles meet.

## Main definition

* `FloerAnalysis.IsEndOf a b N l x`: the curve tends to the tuple `x`.
-/

open Complex Filter Set SymmetricProductSpace Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

open Classical in
/-- The imaginary parts of the parameters tend to one of the ends of the line, along the filter `l`.
Then the points of the curve `N` off the edges tend to those of the tuple `x`. Near the edge
`re ζ = 0` they lie near the circles `b i`, near the edge `re ζ = 1` near the circles `a i`. -/
structure IsEndOf (a b : Fin g → Circle → S) (N : ℂ → S → ℕ∞) (l : Filter ℝ)
    (x : SymmetricProductSpace S g) : Prop where
  eventually_mem (U : Set (SymmetricProductSpace S g)) (hU : U ∈ 𝓝 x) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in l, ∀ s ∈ Icc δ (1 - δ), ∃ w ∈ U, ∀ p, N (s + t * I) p = (points w).count p
  exists_lower (B : Set S) (hB : IsOpen B) (h : Manifold3.circleSet b ⊆ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in l, ∀ s ∈ Ioo 0 δ, ∀ p ∉ B, N (s + t * I) p = 0
  exists_upper (B : Set S) (hB : IsOpen B) (h : Manifold3.circleSet a ⊆ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in l, ∀ s ∈ Ioo (1 - δ) 1, ∀ p ∉ B, N (s + t * I) p = 0

end FloerAnalysis
