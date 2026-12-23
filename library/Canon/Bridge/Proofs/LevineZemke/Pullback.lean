/-
Cobordisms whose reverse pulls dots back along a graph of births and saddles.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DisorientedValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DrawnChains
import Canon.Bridge.Proofs.LevineZemke.Labelling
import Canon.Bridge.Proofs.LevineZemke.PointOperator
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift

/-!
# Cobordisms whose reverse pulls dots back along a graph

A cobordism between frames without deaths has a graph of births and saddles: its components are
those of the surface, and the map of the cobordism, followed by dots and by the map of the reversed
cobordism, is the action of the polynomial that the graph pulls back.  Both maps are those of
Clark, Morrison and Walker, with no sign left free.

## Main definitions

* `Knot.HasPullback`: the identity on homology;
* `Knot.IsPrunedBy`, `Knot.IsPruned`: both, with the Euler characteristic of the graph.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

attribute [local instance] Mat_.linear

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation}

open Canon Canon.ClarkMorrisonWalker Canon.LinkHomology
open Canon.VirtualTangleDiagram (gaussianClass)

variable
  (κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram)
  (F : Frame X) (G : Frame Y)

/-- The maps of the cobordism and of its reverse carry a polynomial at the upper frame to the
one that the graph pulls back. -/
def HasPullback (S : LinkCobordism F.link G.link) (g : SaddleGraph (Fin F.n) (Fin G.n)) : Prop :=
  ∃ (φ : Canon.LinkCobordism.drawnBracket F.drawnDiagram ⟶
        Canon.LinkCobordism.drawnBracket G.drawnDiagram)
    (φ' : Canon.LinkCobordism.drawnBracket G.drawnDiagram ⟶
        Canon.LinkCobordism.drawnBracket F.drawnDiagram) (c c' : GaussianInt),
    S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
        ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram) (c • gaussianClass φ)) ∧
      S.reverse.toSlab.IsDisorientedValue G.toDrawing F.toDrawing
        ((κ G.drawnDiagram).liftClass (κ F.drawnDiagram) (c' • gaussianClass φ')) ∧
      ∀ q, EqOnHomology GaussianInt
        ((c * c') • (formalChains GaussianInt φ' ∘ₗ componentAction GaussianInt G.drawnDiagram q ∘ₗ
          formalChains GaussianInt φ))
        (componentAction GaussianInt F.drawnDiagram (g.pullback q))

/-- The cobordism is labelled by the graph, has its Euler characteristic and pulls back along
it. -/
def IsPrunedBy (S : LinkCobordism F.link G.link) (g : SaddleGraph (Fin F.n) (Fin G.n)) : Prop :=
  S.IsLabelledBy g ∧ AlgebraicTopology.eulerCharacteristic S.surface = g.euler ∧
    HasPullback κ F G S g

/-- The cobordism is pruned by some graph. -/
def IsPruned (S : LinkCobordism F.link G.link) : Prop :=
  ∃ g, IsPrunedBy κ F G S g

end Knot

end
