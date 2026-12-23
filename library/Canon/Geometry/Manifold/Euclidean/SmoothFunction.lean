import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Sets.Opens

/-!
# Smooth functions on open subsets of coordinate space

A function `f : U → ℝ^k` on an open subset `U` of `ℝ^n` is smooth, or of class `C^∞`, when its
partial derivatives of all orders exist and are continuous on `U`. Here `ℝ^n` is the space
`Fin n → ℝ` of coordinate vectors, and smoothness is expressed through Mathlib's `ContDiffOn`.

## Main definition

* `CoordinateSpace.IsSmoothFunction U f`: the function `f : U → ℝ^k` is smooth on the open
  subset `U` of `ℝ^n`.
-/

open scoped ContDiff

namespace CoordinateSpace

/-- A function `f : U → ℝ^k` on an open subset `U` of `ℝ^n` is smooth, or of class `C^∞`: it is
the restriction to `U` of some function `g : ℝ^n → ℝ^k` that is `C^∞` on `U` in the sense of
Mathlib's `ContDiffOn`, that is, whose iterated derivatives of every order exist and are
continuous on `U`. Since `U` is open and `ℝ^n` has finite dimension, this says that the partial
derivatives of `f` of every order exist at each point of `U` and are continuous on `U`. The
values of `g` outside `U` play no role: if one function restricting to `f` is `C^∞` on `U`, so is
every other.

See more: milne-intro-shimura-varieties p.5
See more: clay-harmonic-analysis-trace-formula p.279 -/
def IsSmoothFunction {n k : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) (f : U → Fin k → ℝ) :
    Prop :=
  ∃ g : (Fin n → ℝ) → Fin k → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ x : U, g x = f x

end CoordinateSpace
