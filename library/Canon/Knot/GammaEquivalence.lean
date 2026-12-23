/-
γ_n-equivalence of knots, after Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev knot
invariants, §12.5.
-/
import Canon.Braid.ShortCircuit

/-!
# γ_n-equivalence of knots

Every knot is the short-circuit closure of pure braids on an odd number of strands, and the
closure is defined on the union `P_∞` of the groups of these braids.  Two knots are
γ_n-equivalent when they are the closures of two elements of `P_∞` that agree modulo the `n`-th
term of the lower central series of `P_∞`.

## Main definition

* `Knot.IsGammaEquivalent n K₁ K₂`: the knots `K₁` and `K₂` are γ_n-equivalent.
-/

open scoped Manifold

namespace Knot

/-- The knots `K₁` and `K₂` are γ_n-equivalent: there are elements `x₁` and `x₂` of the group
`P_∞`, the direct limit of the pure braid groups on `1, 3, 5, …` strands along the inclusions
that add two unbraided strands on the right, such that `K₁` is the short-circuit closure `S(x₁)`,
`K₂` is the short-circuit closure `S(x₂)`, and `x₁ * x₂⁻¹` lies in the term `γ_n P_∞` of the
lower central series of `P_∞`, which starts with `γ_1 P_∞ = P_∞`.  This is the relation
`Braid.GammaEquivalent n` between `K₁` and `K₂`.

See more: cdm-vassiliev-book p.370
See more: cdm-vassiliev-book p.370
Convention: knots are closed knots of `ℝ³`, a long knot being closed up as in `Braid.IsShortCircuitClosure`; the lower central series is numbered from 1 as in the source; for `n = 0`, where the source defines nothing, the relation is the one for `n = 1`. -/
def IsGammaEquivalent (n : ℕ)
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  Braid.GammaEquivalent n K₁ K₂

end Knot
