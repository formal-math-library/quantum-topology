import Canon.HigherFusion.Ribbon.Proofs.GridReadingTurn
import Canon.HigherFusion.Ribbon.Proofs.SectionAssembly

/-!
# Ordinary ribbon categories inside ribbon (∞,1)-categories

For a ribbon category `E` with twist `θ` the twisted sections are a complete ribbon
(∞,1)-category with discrete spaces of morphisms whose truncation is `E` as a ribbon category,
once a twisted section on a cell amounts to its value at the identity.

## Main results

* `HigherFusion.exists_complete_ribbonCategory_of_values`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]

/-- **An ordinary ribbon category is the truncation of a complete ribbon (∞,1)-category with
discrete spaces of morphisms**, given the values of twisted sections. -/
theorem exists_complete_ribbonCategory_of_values (θ : 𝟭 E ≅ 𝟭 E) (hθ : TensorCat.IsRibbon θ)
    (hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence) :
    ∃ (D : RotatedPictureExtension), D.IsFixedPoint ∧
      (∀ p q : NUpleSimplicialSpace.Obj ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)),
        IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
          ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)) p q).core) ∧
      ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
        (_ : BraidedCategory (BraidedTruncation D.Y))
        (_ : RigidCategory (BraidedTruncation D.Y))
        (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y))
        (F : E ⥤ BraidedTruncation D.Y) (_ : F.Braided),
        Nonempty (D.FullTurnTwistComparisons φ) ∧ F.IsEquivalence ∧
          TensorCat.IsRibbonFunctor F θ φ :=
  exists_complete_ribbonCategory_of_reading θ hθ hv (gridValue E) (gridAlong E)
    (exists_gridValue_map_endHom θ hv)

end HigherFusion

end
