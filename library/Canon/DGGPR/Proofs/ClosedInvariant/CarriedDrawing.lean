/-
Maps that carry the figure of a drawing onto that of another.
-/
import Canon.Lyubashenko.Proofs.Bichrome.PresentationGraph

/-!
# Maps that carry the figure of a drawing onto that of another
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function
open Canon TensorCat

noncomputable section

universe v u

namespace DGGPR.Spanning

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o : Manifold.Orientation (𝓡 3) X}
  {N : BordismB.ClosedOrientedManifold 3}

/-- A map that is an injective orientation-preserving local diffeomorphism on an open set about a
drawing and maps its figure onto that of another drawing carries the one embedded graph onto the
other. -/
theorem isCarriedBy_of_image_eq {φ : X → N.carrier} {O : Set X} (hO : IsOpen O)
    (hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : InjOn φ O)
    (hor : ∀ x ∈ O, o.PreservesAt N.orientation φ x)
    (P : InManifold.Drawing C o) (RP : P.diagram.Realisation)
    (hP : P.chart '' P.diagram.support ⊆ O)
    (Q : InManifold.Drawing C N.orientation) (RQ : Q.diagram.Realisation)
    (hfig : RibbonGraphB.Figure.image (𝓡 3) (φ ∘ P.chart) P.diagram.figure =
      RibbonGraphB.Figure.image (𝓡 3) Q.chart Q.diagram.figure) :
    Canon.EmbeddedRibbonGraph.IsCarriedBy φ
      (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1
      (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1 := by
  let U := P.nhd ∩ P.chart ⁻¹' O
  have hU : P.diagram.support ⊆ U := fun p hp =>
    ⟨P.support_subset_nhd hp, hP (mem_image_of_mem _ hp)⟩
  have hd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart p := fun p hp =>
    (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp.1)).mdifferentiableAt (by simp)
  have hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) (φ ∘ P.chart) U :=
    { isOpen := P.contMDiffOn_chart.continuousOn.isOpen_inter_preimage P.isOpen_nhd hO
      smooth := fun p hp => ((hl _ hp.2).contMDiffAt.comp p
        (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp.1))).contMDiffWithinAt
      injOn := fun p hp q hq e => P.injOn_chart hp.1 hq.1 (hinj hp.2 hq.2 e)
      immersed := fun p hp => by
        rw [mfderiv_comp p ((hl _ hp.2).mdifferentiableAt (by simp)) (hd p hp)]
        exact ((hl _ hp.2).bijective_mfderiv (by simp)).1.comp
          (P.isEmbeddingOn.immersed p hp.1) }
  have hdP : ∀ x ∈ (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
      P.diagram.not_isFree_empty).1.image, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := by
    rw [RP.image_embedded]
    rintro _ ⟨p, hp, rfl⟩
    exact (hl _ (hU hp).2).mdifferentiableAt (by simp)
  have h1 := RP.isCarriedBy_comp P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    hψ hU P.diagram.not_isFree_empty fun p hp => (hl _ (hU hp).2).mdifferentiableAt (by simp)
  have h2 := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq (D' := P.diagram)
    (D := Q.diagram) (o := N.orientation) (Λ' := P.diagram.colourLabelling)
    (Λ := Q.diagram.colourLabelling) id (fun _ => rfl) (fun _ => rfl)
    (fun c c' hl' ha => Q.diagram.colourLabelling_lab_eq P.diagram
      (fun top => hl' top) ha)
    RP RQ hψ hU P.diagram.not_isFree_empty
    (fun p hp => (hor _ hp.2).comp (P.preservesAt_chart p hp.1)
      ((hl _ hp.2).mdifferentiableAt (by simp)) (hd p hp))
    Q.isEmbeddingOn Q.support_subset_nhd Q.diagram.not_isFree_empty Q.preservesAt_chart hfig
  exact h1.trans_of_contMDiffOn (g := id) hdP isOpen_univ (subset_univ _)
    contMDiff_id.contMDiffOn (fun y _ => by
      show Injective (mfderiv (𝓡 3) (𝓡 3) id y)
      rw [mfderiv_id]
      exact fun _ _ h => h) h2

end Carried

end DGGPR.Spanning

end
