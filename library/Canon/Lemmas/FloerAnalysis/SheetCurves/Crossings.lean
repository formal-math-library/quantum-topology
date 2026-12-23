/-
Holomorphic curves over the strip that tend to crossings of two families of circles.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Analytic.Order

/-!
# Curves over the strip that tend to crossings

The edges of a holomorphic curve over the strip `0 < re ζ < 1` lie on two families of circles on a
Riemann surface. At an end of the strip the curve may tend to points in which the circles meet. The
number of its points over a given point of the surface is finite if it does not contain it at the
ends.

## Main definitions

* `FloerAnalysis.TendsToCrossings a b N l`: the curve tends to crossings.
* `FloerAnalysis.MeetsPlaneAt N q m`: the multiplicity of a point of the curve over a point of the
  surface.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The imaginary parts of the parameters tend to one of the ends of the line, along the filter `l`.
Then the curve `N` leaves each compact set over the closed strip that contains no crossings, no
points of the circles `b i` over the edge `re ζ = 0` and no points of the circles `a i` over the
edge `re ζ = 1`. -/
def TendsToCrossings (a b : Fin g → Circle → S) (N : ℂ → S → ℕ∞) (l : Filter ℝ) : Prop :=
  ∀ C : Set (ℝ × S), IsCompact C → (∀ q ∈ C, q.1 ∈ Icc 0 1 ∧ q.2 ∉ circleSet a ∩ circleSet b ∧
    (q.1 = 0 → q.2 ∉ circleSet b) ∧ (q.1 = 1 → q.2 ∉ circleSet a)) →
      ∀ᶠ t : ℝ in l, ∀ q ∈ C, N (q.1 + t * I) q.2 = 0

/-- Near the point `q` there is a holomorphic function whose orders along the surface `S` are the
numbers `N σ p`. Its order along the plane of the points `(σ, q.2)` is `m`. -/
def MeetsPlaneAt [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (N : ℂ → S → ℕ∞) (q : ℂ × S) (m : ℕ) :
    Prop :=
  ∃ κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, q.2 ∈ κ.source ∧ ∃ f : ℂ × ℂ → ℂ,
    AnalyticAt ℂ f (q.1, κ q.2) ∧ analyticOrderAt (fun σ => f (σ, κ q.2)) q.1 = m ∧
      ∀ᶠ x in 𝓝 (q.1, κ q.2), N x.1 (κ.symm x.2) = analyticOrderAt (fun w => f (x.1, w)) x.2

end FloerAnalysis
