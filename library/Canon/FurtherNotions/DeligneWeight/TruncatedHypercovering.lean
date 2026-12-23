/-
The weight filtration of a truncated hypercovering.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne

/-!
# The weight filtration of a truncated hypercovering

The library finds the weight filtration of `H^i(X; ℚ)` from the hypercoverings of `X` with the levels
`0, …, i + 1` only, by singular cochains and Čech coverings.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.weightFiltration H`: the filtration of `H^i(X; ℚ)` that the
  hypercovering `H` gives.
-/

open AlgebraicTopology

namespace FurtherNotions.CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i : ℕ}

/-- The **weight filtration of a hypercovering** `H` of the complex variety `X` with the levels
`0, …, i + 1`: a filtration of `H^i(X; ℚ)`.  A class has weight at most `k` when the pull-back of a
cocycle of the class is cohomologous to a cochain with values in the canonical truncations of the
complexes `R j_p_* ℚ` to the degrees `≤ k - i + p`.  Here the cochains are, for each `p`, the Čech
cochains of the compactification `X_p` with values in the singular cochains of the level `U_p`.

See more: Deligne, Théorie de Hodge III, 8.1.12
Convention: `R j_p_* ℚ` is given by singular cochains, and the cohomology of `X_p` by Čech coverings; the levels above `i + 1` are left out. -/
noncomputable def weightFiltration (H : CompactifiedHypercovering X (i + 1)) :
    IncreasingFiltration ℚ (singularCohomologyB ℚ M ℚ i) :=
  ⟨H.weightLE, H.weightLE_mono⟩

end FurtherNotions.CompactifiedHypercovering
