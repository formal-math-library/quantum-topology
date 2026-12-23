/-
Sequences of maps of the strip that converge to chains.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Convergence of maps of the strip to chains

Bookkeeping for the compactness theory of holomorphic strips.  The strip `[0, 1] × ℝ` carries the
coordinates `(s, t)`.  Maps of it are read in a normed space in which the target manifold is
embedded, so that derivatives, distances and the Dirichlet integral need no chosen metric.

## Main definitions

* `FloerAnalysis.IsChainLimit f m p v c`: the maps `f n` converge to the chain of the `m` maps
  `v i` through the points `p j`, with the times `c n i`.
* `FloerAnalysis.dirichletIntegral f A`: the integral of `‖df‖²` over the part of the open strip
  with `t ∈ A`.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace FloerAnalysis

/-- The part `[0, 1] × [a, b]` of the strip. -/
def stripBox (a b : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc a b

/-- The integral of the squared operator norm of the derivative of `f` over the part of the open
strip `(0, 1) × ℝ` whose time lies in `A`.  For a map into an embedded manifold it is comparable
with the energy for any Riemannian metric on a compact part of the manifold. -/
noncomputable def dirichletIntegral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ × ℝ → W) (A : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ A, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)

/-- The maps `f n` of the strip *converge to the chain* of the maps `v 0, …, v (m - 1)` through
the points `p 0, …, p m`, with the times `c n 0 < … < c n (m - 1)`: the times drift apart; seen
from the time `c n i`, the maps converge to `v i` uniformly on bounded intervals of time; `v i`
runs from `p i` to `p (i + 1)`; and away from all the times, between two neighbouring ones or
beyond the extreme ones, the maps are uniformly near the point in between.  For `m = 0` this says
that the maps converge to the point uniformly on the whole strip. -/
structure IsChainLimit {W : Type*} [PseudoMetricSpace W] (f : ℕ → ℝ × ℝ → W) (m : ℕ)
    (p : Fin (m + 1) → W) (v : Fin m → ℝ × ℝ → W) (c : ℕ → Fin m → ℝ) : Prop where
  gap : ∀ i j : Fin m, i < j → Tendsto (fun n => c n j - c n i) atTop atTop
  tendsto : ∀ (i : Fin m) (R : ℝ), ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
    dist (f n (z.1, z.2 + c n i)) (v i z) < ε
  end_bot : ∀ i : Fin m, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
    dist (v i z) (p i.castSucc) < ε
  end_top : ∀ i : Fin m, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
    dist (v i z) (p i.succ) < ε
  neck : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ j : Fin (m + 1), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ,
    (∀ i : Fin m, i.castSucc < j → c n i + R ≤ z.2) →
    (∀ i : Fin m, j ≤ i.castSucc → z.2 ≤ c n i - R) → dist (f n z) (p j) < ε

end FloerAnalysis
