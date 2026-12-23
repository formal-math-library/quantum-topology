/-
The renormalised invariant of closed ribbon graphs coloured by weight modules of the unrolled
quantum group of `sl(2)`, computed at an edge with a typical colour.
-/
import Canon.CGP.ModifiedDim
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTwist
import Canon.RibbonDiagram.Renormalized

/-!
# The renormalised invariant `F'` at a typical colour

Let `r ≥ 2`, `q = e^{iπ/r}`, and let `F` be the Reshetikhin–Turaev functor of the ribbon category
of weight modules of the unrolled quantum group of `sl(2)`.  A closed coloured ribbon graph `L`
with an edge coloured by a module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, is cut at a point of this edge; the
graph `T` so obtained has one incoming and one outgoing end, both coloured `V_α`, and `F(T)` is a
scalar `⟨T⟩`, the module being simple.  The renormalised invariant is `F'(L) = d(α) ⟨T⟩`, with
the modified dimension `d(α)`.

## Main definitions

* `CGP.IsRenormalizedInvariant r L x`: the number `x` is the value `F'(L)`.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2

/-- The number `x` is the value `F'(L)` of the **renormalised invariant** of Geer,
Patureau-Mirand and Turaev on the closed ribbon graph `L` coloured by weight modules of the
unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, `r ≥ 2`: for some `α` in `(ℂ ∖ ℤ) ∪ rℤ` the
graph `L` has an edge coloured by the module `V_α`, and cutting `L` at a point of this edge
gives a graph `T` with one incoming and one outgoing end, both coloured `V_α`, whose closure is
`L` up to isotopy, such that `F(T) = ⟨T⟩ Id`, for the Reshetikhin–Turaev functor `F` and a
complex number `⟨T⟩`, and

`x = d(α) ⟨T⟩`,

where `d(α)` is the modified dimension of `V_α`.

See more: bcgp-non-semisimple-tqft p.7
See more: bcgp-non-semisimple-tqft p.7
Convention: a relation between closed diagrams and numbers, with no value for `r ≤ 1` or without an edge coloured `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`; cutting the edge: a diagram with two ends `(V_α, +)` whose closure is isotopic to the graph; the extension to projective colours is `RibbonDiagramB.IsRenormalizedValue`. -/
def IsRenormalizedInvariant (r : ℕ) [NeZero r]
    (L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ℂ) : Prop :=
  2 ≤ r ∧ ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧
    ∃ (T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
        (FreeMonoidalCategory.of (typicalModule r α, true))) (c : ℂ),
      RibbonDiagramB.IsotopicB (RibbonDiagramB.closure T) L ∧
        RibbonDiagramB.eval (WeightModuleB.twist r) T = c • 𝟙 (typicalModule r α) ∧
        x = modifiedDim r α * c

end CGP
