/-
Integrals of functions over the points of a disc.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.HeegaardFloer.Holomorphic.GenericPath

/-!
# Means over the points of a disc

The points of a disc in a symmetric product of a surface move when one goes along the strip. They
are determined by the integrals of functions over them.

## Main definition

* `FloerAnalysis.discMean u h t`: the integral of `h` over the points of the disc `u` at the time
  `t`.
-/

open HeegaardFloer Metric SymmetricProductSpace

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The integral over the segment at the time `t` of the strip of the sum of the values
`h (p, 2 - s)` at the points `p` of the disc `u`. -/
def discMean (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (h : S × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ((points (stripForm u (s, t))).map fun p => h (p, 2 - s)).sum

/-- The constant disc on the strip. -/
theorem stripForm_const {X : Type*} [TopologicalSpace X] (x : X) (p : ℝ × ℝ) :
    stripForm (.const _ x) p = x := by
  unfold stripForm diskExtension
  split_ifs <;> rfl

/-- The means over a constant disc. -/
theorem discMean_const (w : SymmetricProductSpace S g) (h : S × ℝ → ℝ) (t : ℝ) :
    discMean (.const _ w) h t = ∫ s in (0 : ℝ)..1, ((points w).map fun p => h (p, 2 - s)).sum := by
  simp only [discMean, stripForm_const]

end FloerAnalysis
