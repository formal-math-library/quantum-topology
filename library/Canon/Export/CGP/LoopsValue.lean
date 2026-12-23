import Canon.CGP.RenormalizedGraph
import Canon.Export.CGP.SpaceGraph

/-!
# Values on a graph together with coloured loops

The renormalised invariant extended multilinearly to a ribbon graph in space together with a
framed link whose components are coloured by formal linear combinations of weight modules.

## Main definitions

* `Export.IsValueWithLoops`: the value of `F'` on `T ∪ L` with `L` so coloured.
-/

open QuantumGroup UnrolledSl2

noncomputable section

namespace Export

/-- The number `x` is the value of the renormalised invariant `F'` on the closed ribbon graph `T`
together with the framed link `L` whose `i`-th component is coloured by the formal linear
combination `Ω i` of weight modules: `x = ∑_V (∏ i, Ω i (V i)) F'(T ∪ L_V)`, the sum over the
families `V` in the supports, where `L_V` is `L` with the `i`-th component coloured `V i`.

See more: bcgp-non-semisimple-tqft p.8
Convention: a relation, with no value for `r < 2`, for a link that meets `T` or leaves the cube, or when a summand has none; the union is `Export.IsWithLoops` and `F'` is extended multilinearly as in `CGP.IsKirbyColouredValue`; the colours of the union before recolouring play no role. -/
def IsValueWithLoops (r : ℕ) [NeZero r] {n : ℕ}
    (T : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (Ω : Fin n → WeightModuleB r →₀ ℂ) (x : ℂ) : Prop :=
  ∃ (c : Fin n → WeightModuleB r)
    (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (κ : Fin n → Fin Λ.graph.ribbons), IsWithLoops T L c Λ κ ∧ CGP.IsColouredValue r Λ κ Ω x

end Export

end
