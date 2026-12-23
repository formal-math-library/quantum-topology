/-
Presented 4-categories of braided tensor categories are 4-categories.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.PresentationNCategory
import Canon.PrTensor.Presentation

/-!
# A presented 4-category of braided tensor categories is a 4-category

* `FurtherProofs.TVRT.isNCategory_of_brTensPresentation`: its spaces of 4-morphisms are homotopy
  discrete, since those between labels are.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor HigherFusion

universe u v

namespace FurtherProofs.TVRT

/-- A presented 4-category of braided tensor categories is a 4-category. -/
theorem isNCategory_of_brTensPresentation {k : Type u} [Field k] {S : SubBrTens k}
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S D) :
    IsNCategory (D.obj (1 : ℕ)) := by
  have h₀ := P.complete
  refine ⟨h₀, fun x y => ?_⟩
  obtain ⟨X, hX⟩ := P.obj_essSurj x
  obtain ⟨Y, hY⟩ := P.obj_essSurj y
  refine isNCategory_homSpace_of_isEquivalentObj h₀ hX hY ?_
  have h₁ := isCompleteNFoldSegal_homSpace h₀ (P.obj X) (P.obj Y)
  refine ⟨h₁, fun f g => ?_⟩
  obtain ⟨C, hC⟩ := P.one_essSurj f
  obtain ⟨C', hC'⟩ := P.one_essSurj g
  refine isNCategory_homSpace_of_isEquivalentObj h₁ hC hC' ?_
  have h₂ := isCompleteNFoldSegal_homSpace h₁ (P.one C) (P.one C')
  refine ⟨h₂, fun c d => ?_⟩
  obtain ⟨M, hM⟩ := P.two_essSurj c
  obtain ⟨N, hN⟩ := P.two_essSurj d
  refine isNCategory_homSpace_of_isEquivalentObj h₂ hM hN ?_
  have h₃ := isCompleteNFoldSegal_homSpace h₂ (P.two M) (P.two N)
  refine ⟨h₃, fun f g => ?_⟩
  obtain ⟨F, hF⟩ := P.three_essSurj f
  obtain ⟨G, hG⟩ := P.three_essSurj g
  refine isNCategory_homSpace_of_isEquivalentObj h₃ hF hG ?_
  exact ⟨isCompleteNFoldSegal_homSpace h₃ _ _,
    (isWeakEquivalence_toComponents_iff_exists _).2 (P.four_discrete F G)⟩

end FurtherProofs.TVRT
