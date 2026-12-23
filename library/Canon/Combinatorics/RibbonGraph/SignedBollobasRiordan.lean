/-
The signed Bollobás–Riordan polynomial of a ribbon graph.
-/
import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# The signed Bollobás–Riordan polynomial

## Main definitions

* `Combinatorics.RibbonGraph.signedBollobasRiordan`: the Bollobás–Riordan polynomial of a ribbon
  graph whose edges carry signs.
-/

namespace Combinatorics.RibbonGraph

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

open AddMonoidAlgebra in
/-- The signed Bollobás–Riordan polynomial of a ribbon graph in which the edges in `negative`
carry the sign `-` and the others the sign `+`: the sum over the spanning subgraphs `F` of
`x ^ (r(G) - r(F) + s(F)) * y ^ (n(F) - s(F)) * z ^ (k(F) - bc(F) + n(F))`, where
`s(F) = (e₋(F) - e₋(F̄)) / 2`, `e₋` counts negative edges and `F̄` has the other edges.  The
exponents `((i, j), l)` stand for `x ^ (i / 2) * y ^ (j / 2) * z ^ l`.

See more: standard textbooks
Convention: Chmutov–Pak's `s(F) = (e₋(F) - e₋(F̄)) / 2`, negative edges in `F` minus those outside, added to the exponent of `x`; half-integer exponents are kept doubled; `x` stands where the unsigned polynomial has `x - 1`; the exponent of `z` is twice the genus of `F`. -/
noncomputable def signedBollobasRiordan (negative : Set G.Edge) :
    AddMonoidAlgebra ℤ ((ℤ × ℤ) × ℕ) :=
  haveI := Fintype.ofFinite G.Edge
  ∑ F : Finset G.Edge,
    let s₂ : ℤ := ((↑F ∩ negative).ncard : ℤ) - ((negative \ ↑F).ncard : ℤ)
    single ((2 * ((G.underlyingGraph.rank Set.univ : ℤ) - G.underlyingGraph.rank ↑F) + s₂,
        2 * (G.underlyingGraph.nullity ↑F : ℤ) - s₂),
      G.numComponentsOn ↑F + G.underlyingGraph.nullity ↑F - G.numBoundary ↑F) 1

end Combinatorics.RibbonGraph
