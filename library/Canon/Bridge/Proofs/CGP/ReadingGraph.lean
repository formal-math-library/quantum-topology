/-
Readings of presentations by graphs in space.
-/
import Canon.Bridge.Proofs.CGP.PresentationTriple
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# Graphs in space which read a presentation

A graph in space that covers a presentation off its link and is carried onto the graph of a
coloured triple makes the triple read by the link, with the degrees of the colouring.

## Main definitions and results

* `CGP.IsReadingGraph`: the graph in space reads the presentation.
* `CGP.IsReadingGraph.isReadBy`: then the coloured triple is read by the link of the annuli.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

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
  {Y : Canon.ColouredTriple r} {e : Y.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
  {G : Canon.SpaceRibbonGraph r}

/-- The graph `G` in space reads the presentation in the coloured triple `Y`: it avoids the link
of the annuli, covers the drawing with it and is carried onto the graph of `Y` by the surgery map,
followed into the copy of the manifold. -/
structure IsReadingGraph (h : IsSurgeryPresentation Tb φ Λ κ T)
    (e : Y.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (G : Canon.SpaceRibbonGraph r) : Prop where
  disjoint : Disjoint (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.image G.1.image
  cover : (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.image ∪ G.1.image =
    Skein.ofCoords3 '' Λ.support
  carried : Canon.EmbeddedRibbonGraph.IsCarriedBy
    ((e.symm ∘ φ) ∘ Canon.toSphereThree) G.1 Y.graph

open Canon in
/-- **The coloured triple is read by the link of the annuli**, with the degrees of the colouring
of the presentation. -/
theorem IsReadingGraph.isReadBy
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {h : IsPresentationColouring Tb φ Λ κ T w g} (hG : IsReadingGraph h.1 e G)
    (hK : e '' Y.graph.image = T.support)
    (hω : ∀ (γ : C(Circle, ↥Y.graph.imageᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
      (∀ z, (γ' z : M) = e (γ z)) → Y.omega (loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ') w) :
    Y.IsReadBy (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1) (e.symm ∘ φ) G
      fun i => g (κ i) where
  disjoint := hG.disjoint
  carried := hG.carried
  degree i γ γ' hγ hγ' := by
    have : Nonempty (UnrolledWeightModule r) := ⟨Bridge.toOtherObj (typicalModule r 0)⟩
    refine h.omega_meridian_eq G.1 G.2 hG.disjoint hG.cover ?_ hK hω i hγ hγ'
    rw [← hK, ← hG.carried.image_eq, ← image_comp]
    exact image_congr fun x _ => (e.apply_symm_apply _).symm

end CGP
