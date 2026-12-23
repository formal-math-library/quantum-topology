/-
Coloured triples of the other part of the library that read triples of this one.
-/
import Canon.Bridge.Proofs.CGP.PresentationReading

/-!
# Readings of triples

A coloured triple of the other part of the library reads a ribbon graph with a class in the same manifold
when the graph of a drawing, put into normal form, is carried by the identity onto its graph and
the two classes agree on closed curves.

## Main definitions

* `CGP.IsTripleReading`: the coloured triple reads the ribbon graph with its class.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The coloured triple `Y` reads the ribbon graph `T` of its manifold with the class `w`: the
identity carries its graph to the normal form of a drawing of `T`, and on every closed curve off
the graph the two classes have one value. -/
def IsTripleReading (Y : Canon.ColouredTriple r)
    (T : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther Y.manifold.orientation))
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∃ (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther Y.manifold.orientation)) (R : P.diagram.Realisation),
    P.graph = T ∧
    Canon.EmbeddedRibbonGraph.IsCarriedBy id Y.graph
      (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1 ∧
    ∀ (γ : C(Circle, ↥Y.graph.imageᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
      (∀ z, (γ' z : Y.manifold.carrier) = γ z) →
        Y.omega (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ') w

end CGP

end
