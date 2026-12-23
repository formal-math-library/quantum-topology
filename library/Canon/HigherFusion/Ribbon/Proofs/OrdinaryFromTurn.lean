import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.HigherFusion.Ribbon.Proofs.ExtensionTwisted
import Canon.HigherFusion.Ribbon.Proofs.LoopLiftUnique
import Canon.HigherFusion.Ribbon.Proofs.MonochromeExists
import Canon.HigherFusion.Ribbon.Proofs.OrdinaryRibbon
import Canon.HigherFusion.Ribbon.Proofs.SectionValues
import Canon.HigherFusion.Ribbon.Proofs.TurnLift
import Canon.HigherFusion.Ribbon.Proofs.TurnSplit

/-!
# Ordinary ribbon categories among the complete ones

In a ribbon category the lifts of all loops follow from those of one turn.  They act on every
section on framed pictures, which therefore underlies a twisted section, so the category is the
truncation of a complete ribbon (∞,1)-category.

## Main results

* `HigherFusion.exists_twistedSection_of_turn`: framed sections underlie twisted sections.
* `HigherFusion.hasLoopLift_turnForward`, `HigherFusion.isEquivalence_value_of_isRibbon`
* `HigherFusion.exists_complete_ribbonCategory_of_isRibbon`
-/

open scoped Real

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
  {θ : 𝟭 E ≅ 𝟭 E}

/-- In a ribbon category a section on framed pictures on which the turn lifts underlies a twisted
section. -/
theorem exists_twistedSection_of_turn (hθ : TensorCat.IsRibbon θ) {X : FramedPictureCell}
    {σ : PseudoSection (framedSet X) (cellGroupoids E)}
    (hturn : HasLoopLift θ σ turnForward) :
    ∃ φ : TwistedSection θ (FramedPictureCell.incl.obj X),
      Nonempty ((framedShift X).obj φ.obj ≅ σ) := by
  have hc : ∀ J : BoxCell, HasCalculusAt (gridDelooping E) J :=
    hasCalculusAt_of_isKMonoidal (isKMonoidal_gridDelooping E)
      (hasAdjoints_gridDelooping E)
  have hc' : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      HasCalculusAt (gridDelooping E) J := fun J _ _ => hc J
  have hv : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] → HasTwistedValues θ J :=
    fun _ _ hJ => hasTwistedValues_of_isRibbon hθ hJ
  exact (LoopAction.ofLifts hc' hv (hasLoopLift_of_turn hturn)).exists_twistedSection
    (LoopAction.isLoopLift_ofLifts hc' hv (hasLoopLift_of_turn hturn) turnForward turnForward_rot)
    (hc _) fun z => exists_monochrome_point hθ z

/-- **In a ribbon category the turn lifts to every section on framed pictures.** -/
theorem hasLoopLift_turnForward (hθ : TensorCat.IsRibbon θ) {X : FramedPictureCell}
    (σ : PseudoSection (framedSet X) (cellGroupoids E)) : HasLoopLift θ σ turnForward :=
  hasLoopLift_of_split fun _ hd hl x => exists_isTurn hθ hd hl σ x

/-- **A twisted section of a ribbon category amounts to its value at the identity.** -/
theorem isEquivalence_value_of_isRibbon (hθ : TensorCat.IsRibbon θ) (J : BoxCell) :
    (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence :=
  isEquivalence_value (fun _ σ => hasLoopLift_of_turn (hasLoopLift_turnForward hθ σ))
    (fun _ σ => exists_twistedSection_of_turn hθ (hasLoopLift_turnForward hθ σ))
    (hasCalculusAt_of_isKMonoidal (isKMonoidal_gridDelooping E)
      (hasAdjoints_gridDelooping E) J)

/-- **An ordinary ribbon category is the truncation of a complete ribbon (∞,1)-category with
discrete spaces of morphisms.** -/
theorem exists_complete_ribbonCategory_of_isRibbon (hθ : TensorCat.IsRibbon θ) :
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
  exists_complete_ribbonCategory_of_values θ hθ (isEquivalence_value_of_isRibbon hθ)

end HigherFusion

end
