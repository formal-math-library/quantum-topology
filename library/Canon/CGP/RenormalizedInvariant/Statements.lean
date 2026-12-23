import Canon.CGP.ModifiedDim
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTwist
import Canon.RibbonDiagram.Renormalized

/-!
# The renormalised invariant of the unrolled quantum group of `sl(2)` is well defined

Statement of the theorem of Costantino, Geer and Patureau-Mirand: for the weight modules of the
unrolled quantum group of `sl(2)` at `q = exp (π i / r)`, the renormalised invariant
`F'(L) = d(α) ⟨T⟩` of a closed coloured ribbon graph `L`, computed from a graph `T` obtained by
cutting an edge of `L` coloured by a typical module `V_α`, exists and depends neither on the
edge, nor on the point of the cut, nor on `L` within its isotopy class.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2

/-- Let `r ≥ 2` and `q = exp (π i / r)`, let `C` be the ribbon category of the finite-dimensional
weight modules of the unrolled quantum group `U_q^H sl(2)` on which `E ^ r` and `F ^ r` vanish,
and let `F` be its Reshetikhin–Turaev functor.  For `α` in `(ℂ ∖ ℤ) ∪ r ℤ` let `V_α` be the
typical module and `d(α)` its modified dimension.

* If `T` is a `C`-coloured ribbon graph with one incoming and one outgoing end, both coloured
  `V_α` with `α` in `(ℂ ∖ ℤ) ∪ r ℤ`, then `F(T)` is a scalar `⟨T⟩`, so that the closure of `T`
  has the value `F' = d(α) ⟨T⟩`.
* If `L` and `L'` are isotopic closed `C`-coloured ribbon graphs, `x` is a value of `F'` on `L`
  computed by cutting an edge coloured `V_α` at some point, and `x'` is a value of `F'` on `L'`
  computed by cutting an edge coloured `V_α'`, with `α` and `α'` in `(ℂ ∖ ℤ) ∪ r ℤ`, then
  `x = x'`.

So `F'` is an isotopy invariant of the closed `C`-coloured ribbon graphs having an edge with a
typical colour, independent of the edge that is cut and of the point of the cut.

Convention: framed oriented coloured links are the closed diagrams without coupons; the theorem is stated for all closed diagrams modulo `RibbonDiagramB.IsotopicB`, and cutting a component coloured `V` at a point is the choice of a diagram with two ends `(V, +)` whose closure is isotopic to the link.

Catalogue: qt-thm-newst-096
First proved or stated (we believe): Akutsu, Deguchi, Ohtsuki (1992), Invariants of colored links; Geer, Patureau-Mirand, Turaev (2009), Modified quantum dimensions and re-normalized link invariants. -/
theorem renormalized_wellDefined (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    (∀ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
      ∀ T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
          (FreeMonoidalCategory.of (typicalModule r α, true)),
        ∃ x : ℂ, RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α)
          (modifiedDim r α) T.closure x) ∧
    ∀ L L' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      RibbonDiagramB.IsotopicB L L' →
      ∀ α α' : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
        ((∀ n : ℤ, α' ≠ n) ∨ ∃ n : ℤ, α' = n * r) →
        ∀ x x' : ℂ,
          RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α)
            (modifiedDim r α) L x →
          RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α')
            (modifiedDim r α') L' x' →
          x = x' := sorry

end CGP
