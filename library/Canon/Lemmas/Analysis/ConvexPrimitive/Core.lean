/-
The Poincaré lemma on convex sets, up to the boundary.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Segments in convex sets

* `ConvexPrimitive.segment_mem`: the point at time `t` of the segment from a point of a convex set
  to another lies in the set.
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ConvexPrimitive

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

variable {p : E} {β : E → E [⋀^Fin (k + 1)]→L[ℝ] V}

/-- The point at time `t` of the segment from a point of a convex set to another lies in the
set. -/
theorem segment_mem (hS : Convex ℝ S) (hp : p ∈ S) {x : E} (hx : x ∈ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : p + t • (x - p) ∈ S := by
  have h := hS.starConvex hp hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  convert h using 1
  module

end ConvexPrimitive
