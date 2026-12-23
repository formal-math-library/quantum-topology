/-
Cut-off functions on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# Cut-off functions on a wide strip

Functions on a wide strip are cut off near finitely many points, and behind the edges of the strip
`[0, 1] × ℝ`, where each component has its own cut-off function.

## Main definitions

* `FloerAnalysis.IsEdgeCutoff`, `FloerAnalysis.IsPointCutoff`: the cut-off functions.
* `FloerAnalysis.wideGraph`: the operator on the wide strip, on smooth functions.
-/

open Set
open scoped BoundedContinuousFunction ContDiff Topology
open FurtherProofs.InstantonKnot (SquarePaths)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- Cut-off functions `η j` of the real part, one for each component of functions on a wide strip:
they are one between the numbers `p j`, and zero behind the numbers `q j`. -/
structure IsEdgeCutoff (p q : Fin d → Bool → ℝ) (η : Fin d → ℝ → ℝ) : Prop where
  contDiff (j : Fin d) : ContDiff ℝ ∞ (η j)
  mem_Icc (j : Fin d) (s : ℝ) : η j s ∈ Icc (0 : ℝ) 1
  eq_one {j : Fin d} {s : ℝ} (hs : s ∈ Icc (p j false) (p j true)) : η j s = 1
  eq_zero {j : Fin d} {s : ℝ} (hs : s ∉ Ioo (q j false) (q j true)) : η j s = 0

/-- A cut-off function that is zero near the points of `Z`, and one at the distance `r` from them. -/
structure IsPointCutoff (r : ℝ) (Z : Set ℂ) (τ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ τ
  mem_Icc (z : ℂ) : τ z ∈ Icc (0 : ℝ) 1
  eventually_eq_zero {z : ℂ} (hz : z ∈ Z) : ∀ᶠ x in 𝓝 z, τ x = 0
  eq_one {z : ℂ} (hz : z ∉ Metric.thickening r Z) : τ z = 1

/-- The values of the operator on the wide strip `[α, β] × ℝ` at smooth functions, as pairs of
paths. -/
def wideGraph (α β : ℝ) (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m c : Fin d → ℝ × ℝ →ᵇ ℝ) :
    Set (SquarePaths (IntervalFunctions d α β) × SquarePaths (IntervalFunctions d α β)) :=
  {p | ∃ a, IsStripTest α β a ∧ IsPlanePath a p.1 ∧ IsPlanePath (wideOperator S m c a) p.2}

end FloerAnalysis
