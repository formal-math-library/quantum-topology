/-
Three-partition Hodge integrals.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.FinRange

/-!
# Three-partition Hodge integrals

Three partitions on the three axes at a fixed point of a toric threefold list the covers of the axes
that meet a contracted component there.  The vertex contribution of that component, with the factors
that each cover leaves at this end, is the three-partition Hodge integral.

## Main definitions

* `FurtherTheory.threePartitionHodgeIntegral`: the integral `G_(g,μ)(w)`.
-/

noncomputable section

open Finset

namespace FurtherTheory

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The parts of three partitions, each with its axis: those of the first partition come first. -/
def partFlags (μ : Fin 3 → YoungDiagram) : List (Fin 3 × ℕ) :=
  (List.finRange 3).flatMap fun i => (μ i).rowLens.map (Prod.mk i)

/-- The factor of a part `d` on the axis `i`: the product of the `d w_(i+1) + b w_i`, `1 ≤ b < d`,
over `(d - 1)! w_i ^ (d - 1)`. -/
def legFactor (w : Fin 3 → K) (p : Fin 3 × ℕ) : K :=
  (∏ b ∈ Icc 1 (p.2 - 1), ((p.2 : K) * w (p.1 + 1) + (b : K) * w p.1)) /
    (((p.2 - 1).factorial : K) * w p.1 ^ (p.2 - 1))

/-- The **three-partition Hodge integral** `G_(g,μ)(w)` of three partitions at weights `w`, with `I`
for the square root of `-1`: it is `(-I)^ℓ / |Aut μ|` times the factors of the legs times the
integral `∫ ∏ᵢ Λ^∨(wᵢ) wᵢ^(ℓ-1) / ∏ (wᵢ (wᵢ - d ψ))` over the parts `d` of the `i`-th partition,
which is the vertex contribution.

See more: lllz-mathematical-theory-topological p.12
See more: lllz-mathematical-theory-topological p.50
Convention: the unstable integrals in genus zero have the values that the source sets on p.49; any field containing ℚ and any weights are allowed; three empty partitions, which the source excludes, give the integral without marked points. -/
def threePartitionHodgeIntegral (I : {I : K // I ^ 2 = -1}) (g : ℕ) (w : Fin 3 → K)
    (μ : Fin 3 → YoungDiagram) : K :=
  (-I : K) ^ (partFlags μ).length /
      ((∏ p ∈ (partFlags μ).toFinset, ((partFlags μ).count p).factorial : ℕ) : K) *
    ((partFlags μ).map (legFactor w)).prod *
    GromovWitten.vertexContribution g w
      fun j : Fin (partFlags μ).length => (w (partFlags μ)[j].1, (partFlags μ)[j].2)

end FurtherTheory
