import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Piece

/-!
# Locality of values for convex pieces

Graphs that agree outside a convex piece of a smaller disc and have one value there have equal
values in the disc.

## Main results

* `BordismPresentation.StringNets.hasValue_of_agreeOutside_piece`: locality.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U₀ : Set S}
  {h g : ℂ → S}

/-- **Locality for convex pieces**: if two graphs agree outside a piece of a smaller disc and have
one value there, the values of the first in the disc are values of the second. -/
theorem hasValue_of_agreeOutside_piece (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (G' : ColouredGraph C σ U₀) (hd : IsEmbeddedDisc σ univ h) (hg : IsEmbeddedDisc σ univ g)
    (hsub : g '' unitSquare ⊆ h '' unitSquare) (hopen : g '' openUnitSquare ⊆ h '' openUnitSquare)
    {Q : Set ℂ} (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (g '' Q)) {L : List (Leg C)}
    {y : 𝟙_ C ⟶ legsObj L} (hy : HasValue G.toGraphData g Q L y)
    (hy' : HasValue G'.toGraphData g Q L y) {L₁ : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L₁}
    (hc : HasValue G.toGraphData h unitSquare L₁ c) :
    HasValue G'.toGraphData h unitSquare L₁ c := by
  obtain ⟨R, hR, hRf, h₁⟩ := hasDiscValues_of_hasValue hC G hg hy hQ hi
  obtain ⟨R', hR', hRf', h₁'⟩ := hasDiscValues_of_hasValue hC G' hg hy' hQ hi
  obtain ⟨hs, B, hB, hBF, hv⟩ := h₁ _ (union_subset hR hR') (hRf.union hRf') subset_union_left
  obtain ⟨hs', hv'⟩ := h₁' _ (union_subset hR hR') (hRf.union hRf') subset_union_right
  have hBQ := hBF.subset.trans
    (convexHull_min ((union_subset hR hR').trans hQ.frontier_subset) hQ.convex)
  have hBs := hBQ.trans hQ.subset
  have hBo : B '' openUnitSquare ⊆ openUnitSquare := by
    rw [← interior_unitSquare, B.image_interior]
    exact interior_mono hBs
  rw [← hBF, ← image_comp] at hs hs'
  refine hasValue_of_agreeOutside_disc hC G G' hd (hB.isEmbeddedDisc hg hBs)
    (by rw [image_comp]; exact (image_mono hBs).trans hsub)
    (by rw [image_comp]; exact (image_mono hBo).trans hopen)
    (AgreeOutside.of_support ha hs hs') hv
    (hv'.hasValue hC G' hg ?_ hB hBF) hc
  exact hBF ▸ hBs

end BordismPresentation.StringNets
