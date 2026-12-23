/-
A graph given by curves and squares whose picture is a ribbon graph reads a drawing of it.
-/
import Canon.Bridge.Proofs.CGP.Picture.LiftGraph
import Canon.Bridge.Proofs.CGP.Picture.ShownLabel
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours

/-!
# Drawings read by pictured graphs

Whenever a ribbon graph is a picture of a closed graph given by framed curves and squares, the
identity carries the latter onto the embedded form of a drawing of the former, with the colours of
the drawing.  So readings of ribbon graphs need exact graphs only up to pictures.

## Main results

* `RibbonSkein.OtherBridge.exists_drawing_isCarriedBy`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- A graph that is carried onto the identical substitution of a graph is carried onto it. -/
theorem isCarriedBy_of_substitute_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → M}
    {G T : ClosedEmbeddedRibbonGraph C (CouponColour C) I M}
    (h : EmbeddedRibbonGraph.IsCarriedBy f G.1
      (T.substitute (𝟭 C).obj (Lyubashenko.Bichrome.idTransfer C).translateCoupon).1) :
    EmbeddedRibbonGraph.IsCarriedBy f G.1 T.1 := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hρ, hl, he⟩ := h
  refine ⟨eL, eE, eC, hL, hE, fun c => ?_, hρ, hl, he⟩
  exact (Lyubashenko.Bichrome.translateCoupon_idTransfer _).symm.trans (hC c)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A pictured graph reads a drawing of its picture.** -/
theorem exists_drawing_isCarriedBy (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M)
    {T : RibbonGraphB.InManifold C o} (hP : IsPictureOf S T) :
    ∃ (Q : RibbonGraphB.InManifold.Drawing C o) (RQ : Q.diagram.Realisation), Q.graph = T ∧
      EmbeddedRibbonGraph.IsCarriedBy id S.1 (RQ.embedded Q.diagram.colourLabelling
        Q.isEmbeddingOn Q.support_subset_nhd Q.diagram.not_isFree_empty).1 := by
  obtain ⟨χ, hχ⟩ := exists_isUprightIn o S
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hχ hP
  obtain ⟨R⟩ := (L.drawing hχ).diagram.exists_realisation
  have h := L.isCarriedBy_embedded hχ R (𝟭 C).obj
    (Lyubashenko.Bichrome.idTransfer C).translateCoupon (L.diagram hχ).colourLabelling
    (fun _ => rfl) fun c => by
      rw [(L.diagram hχ).colourLabelling_eq_labelling]
      exact (Lyubashenko.Bichrome.idTransfer C).labelling_colouringOf S c
  exact ⟨L.drawing hχ, R, hL, (isCarriedBy_of_substitute_id h).symm
    (φ := Diffeomorph.refl (𝓡 3) M ∞)⟩

end RibbonSkein.OtherBridge

end
