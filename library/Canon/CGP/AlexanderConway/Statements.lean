import Canon.CGP.ModifiedDim
import Canon.Diagram.Linking
import Canon.LinkPoly.ConwayPotential
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTwist
import Canon.RibbonDiagram.LinkCode
import Canon.RibbonDiagram.Renormalized

/-!
# The renormalised invariant at `r = 2` and the Alexander–Conway function

Statement of the relation, first noticed by J. Murakami, between the renormalised invariant `F'`
of links coloured by the typical modules of the unrolled quantum group of `sl(2)` at `q = i` and
the Conway potential function (Blanchet, Costantino, Geer and Patureau-Mirand, Corollary 6.19).
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2

/-- Let `r = 2`, so that `q = i`, and let `L` be a framed oriented link in the 3-sphere with at
least one component, whose components are coloured by the modules `V_α` with `α` outside
`2ℤ + 1`.  Then the renormalised invariant of `L` is

`F'(L) = -2i ∇(L)(i^(1-α_1), …, i^(1-α_n)) i^(∑_{j,k} ((α_j α_k - 1)/2) lk_jk)`,

where `∇` is the Conway potential function, `lk` is the linking matrix of `L`, with the framings
on the diagonal, and `i^x = e^(iπx/2)`.

Here `L` is a closed diagram of a ribbon graph over the weight modules at `r = 2` that draws the
oriented link diagram `D` with the colours `c` of its components, `α` gives the colour `V_(α a)`
of every component `a` of `D`, the potential function is computed from `D`, and the framings
are those of the diagram, the self-writhes of the components.  The renormalised invariant is
computed by cutting an edge of any component `a`, coloured `V_(α a)`, with the modified
dimension `d(α a)`: the right-hand side is a value of `F'` on `L` so obtained, and the only one.
The link has at least one component, the component `a` that is cut.

Convention: a framed oriented link with coloured components is a closed diagram `L` without coupons, read as a link diagram with blackboard framing by `RibbonDiagramB.linkCode`; components are those of the diagram, not `1, …, n`; `F'(L)` is the value `RibbonDiagramB.IsRenormalizedValueAt` for any component cut.

Catalogue: qt-thm-reidemeister-torsion-and-the-multivariable-alexander-polynom
First proved or stated (we believe): Murakami (1992), The multi-variable Alexander polynomial and a one-parameter family of representations of U_q(sl(2,C)) at q^2=-1; Blanchet, Costantino, Geer, Patureau-Mirand (2016), Non-semi-simple TQFTs, Reidemeister torsion and Kashaev's invariants. -/
theorem renormalized_eq_conwayPotential
    (L : RibbonDiagramB (WeightModuleB 2) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (D : Diagram.PD) (o : D.Orientation) (c : D.Component → WeightModuleB 2)
    (hL : L.linkCode = some ⟨D, o, c⟩)
    (α : D.Component → ℂ) (hα : ∀ (a : D.Component) (n : ℤ), α a ≠ 2 * n + 1)
    (hc : ∀ a : D.Component, c a = typicalModule 2 (α a))
    (a : D.Component) (x : ℂ) :
    RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist 2) (typicalModule 2 (α a))
        (modifiedDim 2 (α a)) L x ↔
      x = -2 * Complex.I *
        LinkPoly.conwayPotential D o
          (fun a => Units.mk0 (Complex.exp (Real.pi * Complex.I * (1 - α a) / 2))
            (Complex.exp_ne_zero _)) *
        Complex.exp (Real.pi * Complex.I / 2 *
          ∑ a : D.Component, ∑ a' : D.Component,
            (α a * α a' - 1) / 2 * (D.linkingMatrix o a a' : ℂ)) := sorry

end CGP
