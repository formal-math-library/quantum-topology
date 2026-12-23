import Canon.HigherFusion.Ribbon.Proofs.OrdinaryFromTurn
import Canon.HigherFusion.Ribbon.Proofs.RibbonOfSteps
import Canon.HigherFusion.Ribbon.Proofs.TwistNatural
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.TruncationRigid
import Canon.Lemmas.HigherFusion.Ribbon.TruncationExists

/-!
# The usual notion of a ribbon category is recovered

The truncation of a complete ribbon (∞,1)-category is a rigid braided category, and the twist of
its full turn is a ribbon structure on it: along steps it agrees with the twist of the ribbon
pairs of the enlargement, on which the calculus holds.

## Main results

* `HigherFusion.RotatedPictureExtension.IsFixedPoint.exists_isRibbon_truncation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- **The truncation of a complete ribbon (∞,1)-category is a ribbon category.** -/
theorem RotatedPictureExtension.IsFixedPoint.exists_isRibbon_truncation
    {D : RotatedPictureExtension} (hD : D.IsFixedPoint) :
    ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
      (_ : BraidedCategory (BraidedTruncation D.Y))
      (_ : RigidCategory (BraidedTruncation D.Y))
      (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y)),
      Nonempty (D.FullTurnTwistComparisons φ) ∧ TensorCat.IsRibbon φ := by
  obtain ⟨m, br, ⟨B⟩⟩ := exists_braidedTruncationComparisons D.isPresentation.1
    D.isPresentation.2.1
  obtain ⟨r⟩ := nonempty_rigidCategory_braidedTruncation D.isPresentation.1
    D.isPresentation.2.1 hD.hasAdjoints B
  obtain ⟨φ, hφ, hs⟩ := D.exists_twist B hD.isKMonoidal
  let E := BraidedTruncation D.Y
  let := BraidedCategory.rigidCategoryOfRightRigidCategory (C := Enlargement E)
  let := BraidedCategory.rigidCategoryOfRightRigidCategory (C := RibbonPair (Enlargement E))
  have hR : ∀ J : BoxCell, (TwistedSection.value (RibbonPair.twistAll (Enlargement E)) (J := J)
      (𝟙 (BoxCell.toPicture.obj J))).EssSurj := fun J =>
    (isEquivalence_value_of_isRibbon (E := RibbonPair (Enlargement E))
      RibbonPair.isRibbon_twistAll J).essSurj
  exact ⟨m, br, r, φ, hφ, isRibbon_of_steps φ
    (hasCalculusAt_of_isKMonoidal (isKMonoidal_gridDelooping _)
      (hasAdjoints_gridDelooping _))
    (fun J _ hl => hs J hl) hR⟩

end HigherFusion

end
