import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Nat.Find

/-!
# The strata of Euclidean space with a flag

The space `ℝⁿ` is stratified by the flag of the subspaces on which the first `r` coordinates vanish,
`r ≤ k`.  The links of its strata are the unit spheres of `ℝʳ`, stratified by the flag.

## Main definitions

* `Topology.flagStrata`: the strata of Euclidean space with a flag.
* `Topology.linkStrata`: the strata of the unit sphere of `ℝᵏ`.
-/

universe u

noncomputable section

namespace Topology

/-- The number of leading coordinates, at most `k`, that vanish. -/
def flagDepth (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  Nat.findGreatest (fun r => ∀ d : Fin n, (d : ℕ) < r → x d = 0) k

/-- The strata of Euclidean space with the flag of the subspaces on which the first `r` coordinates
vanish, `r ≤ k`. -/
def flagStrata (n k : ℕ) (x : ULift.{u} (Fin n → ℝ)) : ℕ :=
  n - flagDepth k x.down

/-- The unit sphere of `ℝᵏ`. -/
abbrev FlagLink (k : ℕ) : Type u :=
  ULift.{u} (Metric.sphere (0 : Fin k → ℝ) 1)

/-- The strata of the unit sphere of `ℝᵏ`. -/
def linkStrata (k : ℕ) (y : FlagLink.{u} k) : ℕ :=
  k - 1 - flagDepth k y.down.1

end Topology
