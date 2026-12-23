/-
High walls behind the edges of a strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# High walls

The walls behind the edges of the strip `[0, 1] × ℝ` belong to a surface that is bent on a small
scale `r`. Off small sets they are at least `r⁻¹`. So functions on the wide strip are small behind
them.

## Main definition

* `FloerAnalysis.IsHighWall`
-/

open Set
open scoped BoundedContinuousFunction

noncomputable section

namespace FloerAnalysis

/-- The coefficient `m` of a wall is at least `r⁻¹` behind the edges, on both sides, with the
exception of the set `B` before the barriers. These begin at the numbers `q`, and there the wall
does not depend on the time. The integrals up to their ends `q'` are large for small `r`. -/
structure IsHighWall (r α β : ℝ) (B : Set ℝ) (m : ℝ × ℝ →ᵇ ℝ) (q q' : Bool → ℝ) : Prop where
  subset : B ⊆ Icc (q false) (q true)
  left {s : ℝ} (hs : s ∈ Ico α 0) (hB : s ∉ B) (t : ℝ) : r⁻¹ ≤ m (s, t)
  right {s : ℝ} (hs : s ∈ Ioc 1 β) (hB : s ∉ B) (t : ℝ) : r⁻¹ ≤ -m (s, t)
  static {s : ℝ} (hs : s ∈ Icc α β) (h : s ∉ Ioo (q false) (q true)) (t : ℝ) :
    m (s, t) = m (s, 0)
  log_left (t : ℝ) : Real.log r⁻¹ ≤ ∫ s in q' false..0, m (s, t)
  log_right (t : ℝ) : Real.log r⁻¹ ≤ -∫ s in 1..q' true, m (s, t)

end FloerAnalysis
