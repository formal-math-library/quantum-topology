import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.CGP.GraphTriple
import Canon.Bridge.Proofs.CGP.PresentationCarried
import Canon.Bridge.Proofs.CGP.ReadingGraph
import Canon.Bridge.Proofs.CGP.SlicedValue

/-!
# The graph in space that reads a presentation

The rest of a presentation, coloured in the other part of the library, is a graph in space.  Followed by the
surgery map it is a drawing of the presented graph, so it is carried onto the coloured triple of
any drawing of that graph.

## Main definitions and results

* `CGP.weightLabelling`: colours and labels in the other part of the library.
* `CGP.IsSurgeryPresentation.readingGraph`: the graph in space.
* `CGP.IsSurgeryPresentation.isReadingGraph`: it reads the presentation.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2 Metric

universe u

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}

/-- The colours and labels in the other part of the library. -/
abbrev weightLabelling {Γ : RibbonGraphB} (K : Γ.Colouring (WeightModuleB r)) :
    Γ.Labelling (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) :=
  (Bridge.transfer r).labelling K

/-- The graph in space of the rest of a presentation. -/
def IsSurgeryPresentation.readingGraph (h : IsSurgeryPresentation Tb φ Λ κ T)
    (R : h.rest.Realisation) : Canon.SpaceRibbonGraph r :=
  R.embedded (weightLabelling h.rest.colouring) RibbonGraphB.isEmbeddingOn_ofCoords3
    (subset_univ _) h.rest.not_isFree_empty

/-- It covers the rest. -/
theorem IsSurgeryPresentation.image_readingGraph (h : IsSurgeryPresentation Tb φ Λ κ T)
    (R : h.rest.Realisation) :
    (h.readingGraph R).1.image = Skein.ofCoords3 '' h.rest.support :=
  R.image_embedded _ _ _ _

/-- **The rest of a presentation reads it** in the coloured triple of any drawing of the
presented graph. -/
theorem IsSurgeryPresentation.isReadingGraph [T2Space M] (h : IsSurgeryPresentation Tb φ Λ κ T)
    (R : h.rest.Realisation) (Q : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o)
    (hQ : Q.graph = T) (RQ : Q.diagram.Realisation) {Y : Canon.ColouredTriple r}
    (e : Y.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hY : Y.graph = (RQ.embedded (weightLabelling Q.diagram.colouring)
      (Q.isEmbeddingOn_comp e.symm) Q.support_subset_nhd Q.diagram.not_isFree_empty).1) :
    IsReadingGraph h e (h.readingGraph R) := by
  refine ⟨(h.image_readingGraph R).symm ▸ h.disjoint_image_rest,
    (h.image_readingGraph R).symm ▸ h.image_union_rest, ?_⟩
  rw [hY]
  exact h.isCarriedBy_embedded R Q hQ RQ e (weightLabelling h.rest.colouring)
    (weightLabelling Q.diagram.colouring) Bridge.toOtherObj (fun _ => rfl) (fun _ => rfl)
    fun c c' he ha => (Bridge.transfer r).labelling_lab_eq _ _ he ha

end CGP
