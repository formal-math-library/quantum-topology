import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Finset

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι]

/-- The ordered boundary of a single simplex `s = [v₀ < ⋯ < v_k]`:
`Σ_j (-1)^j [v₀ … v̂_j … v_k]`, the `j`-th face omitting the `j`-th vertex in ascending order.
A vertex (or the empty set) has boundary `0`: the complex is not augmented.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §63.1, Definition before Lemma 63.2; Lemma
63.2; Gallier, The Classification Theorem for Compact Surfaces, arXiv:0805.0562, Definition 4.2.3.
Catalogue: qt-con-ordered-simplicial-chains-of-a-simplicial-complex. -/
noncomputable def faceBoundary (s : Finset ι) : Finset ι →₀ ℤ :=
  if 2 ≤ s.card then
    ∑ j : Fin s.card, (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (s.erase (s.orderEmbOfFin rfl j)) 1
  else 0

end AbstractSimplicialComplex
