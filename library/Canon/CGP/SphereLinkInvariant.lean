/-
The invariant of Costantino, Geer and Patureau-Mirand of links in the 3-sphere whose components
are coloured by typical modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.CGP.TypicalInvariant
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.RibbonDiagram.LinkCode

/-!
# The invariant `N_r` of coloured links in the 3-sphere

For a compatible triple `(M, T, ω)` with a computable surgery presentation `L`, the invariant
`N_r(M, T, ω)` is the renormalised invariant of `L ∪ T`, the components of `L` with Kirby colours,
divided by `Δ₊^p Δ₋^s`.  When `M` is the 3-sphere and `T` is a link all of whose components have
typical colours, there is one class `ω` that makes the triple compatible and the empty link is
a computable presentation.  No component is recoloured and nothing is divided out, so that the
invariant is the value of `F'` on the link.

## Main definitions

* `CGP.IsSphereLinkValue r D x`: the number `x` is `N_r(S³, T, ω)` for the link `T` drawn by the
  diagram `D`.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2

/-- The number `x` is the value `N_r(S³, T, ω)` of the **invariant of Costantino, Geer and
Patureau-Mirand** on a framed oriented link `T` of the 3-sphere with coloured components, drawn
by the closed diagram `D`.  The diagram has no coupon, so that it draws a link diagram; every one
of its strands is coloured by a module `V_α` with `α` in `(ℂ ∖ ℤ) ∪ rℤ`, the set from which the
source colours every edge of a graph, so that the components may have different typical colours
and none has an integral colour prime to `r`; and `ω` is the class of the complement of the link
whose value on the meridian of each component is the degree of its colour.  The empty surgery
link is then a computable presentation of the triple, with signature `(0, 0)`, so that `x` is the
renormalised invariant `F'` of the link, computed by cutting one of its components.  A component
has one colour here; the extension of `F'` to formal linear combinations of colours, which only
the components of a surgery link use, is `CGP.IsColouredValue`.

The source defines this number for every level `r ≥ 2` as the invariant of graphs in the sphere;
it asks that `4` not divide `r` only for the surgery invariant, and with that condition a value
for a link with one colour, drawn as the closure of a diagram with two ends, is also the invariant
`CGP.IsSurgeryValue` of the compatible triples of the link in the 3-sphere.

See more: costantino-geer-patureau-surgery-non-semisimple p.11
See more: costantino-geer-patureau-surgery-non-semisimple p.16
See more: bcgp-non-semisimple-tqft p.7
Convention: N_r = F′ on links in S³, one colour in (ℂ ∖ ℤ) ∪ rℤ a component (the ADO case), r ≥ 2 as in §2.2; for r ≢ 0 mod 4 it is N_r(S³,T,ω) of §2.4 by L = ∅, so no Kirby colour; ω is fixed by the colours, so no argument; a link is a closed coupon-free diagram, plane framing; false outside this setting. -/
def IsSphereLinkValue (r : ℕ) [NeZero r]
    (D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ℂ) : Prop :=
  (RibbonDiagramB.linkCode D).isSome = true ∧
    (∀ V ∈ RibbonDiagramB.strandColours D,
      ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧ V = typicalModule r α) ∧
    IsRenormalizedInvariant r D x

end CGP
