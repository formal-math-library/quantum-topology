import Canon.HigherFusion.Ribbon.Proofs.SectionFullness
import Canon.HigherFusion.Ribbon.Proofs.SectionRibbon

/-!
# The values of twisted sections on cells

When loops of frames lift and every section on framed pictures underlies a twisted section,
restriction to framed pictures is an equivalence.  So where the calculus holds a twisted section
amounts to its value at the identity picture.

## Main results

* `HigherFusion.isEquivalence_forget_framedShift`: restriction to framed pictures is an equivalence.
* `HigherFusion.isEquivalence_value`: so is the value at the identity where the calculus holds.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}

/-- Restriction of twisted sections to framed pictures is an equivalence when loops lift and every
section on framed pictures underlies a twisted one. -/
theorem isEquivalence_forget_framedShift {X : FramedPictureCell}
    (hlift : ∀ (σ : PseudoSection (framedSet X) (cellGroupoids E)) (η : FramePath 0),
      HasLoopLift θ σ η)
    (hex : ∀ σ : PseudoSection (framedSet X) (cellGroupoids E),
      ∃ φ : TwistedSection θ (FramedPictureCell.incl.obj X),
        Nonempty ((framedShift X).obj φ.obj ≅ σ)) :
    (TwistedSection.forget θ (FramedPictureCell.incl.obj X) ⋙ framedShift X).IsEquivalence where
  faithful := faithful_forget_framedShift θ X
  full := full_forget_framedShift hlift
  essSurj := ⟨fun σ => hex σ⟩

/-- **A twisted section amounts to its value at the identity** where the calculus holds. -/
theorem isEquivalence_value
    (hlift : ∀ (X : FramedPictureCell) (σ : PseudoSection (framedSet X) (cellGroupoids E))
      (η : FramePath 0), HasLoopLift θ σ η)
    (hex : ∀ (X : FramedPictureCell) (σ : PseudoSection (framedSet X) (cellGroupoids E)),
      ∃ φ : TwistedSection θ (FramedPictureCell.incl.obj X),
        Nonempty ((framedShift X).obj φ.obj ≅ σ))
    {J : BoxCell} (hc : HasCalculusAt (gridDelooping E) J) :
    (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence := by
  have := isEquivalence_forget_framedShift (hlift (BoxCell.toFramed.obj J))
    (hex (BoxCell.toFramed.obj J))
  have := isEquivalence_eval_of_hasCalculusAt hc
  change ((TwistedSection.forget θ (FramedPictureCell.incl.obj (BoxCell.toFramed.obj J)) ⋙
    framedShift (BoxCell.toFramed.obj J)) ⋙
      PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj J)) (K := cellGroupoids E)
        (d := op J) (ULift.up (𝟙 _))).IsEquivalence
  infer_instance

end HigherFusion

end
