import Canon.HigherFusion.Ribbon.Proofs.SectionTwist
import Canon.HigherFusion.Ribbon.Proofs.TurnLiftTwist

/-!
# Framed sections underlie twisted sections

An action of loops on a section on framed pictures whose morphism along the turn is a lift of it
extends to a section on all pictures that turns by the twist.

## Main results

* `HigherFusion.LoopAction.exists_twistedSection`
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)}

/-- **A framed section underlies a twisted section** when it has an action of loops that lifts the
turn, the calculus holds at the cell of one point and twisted sections show every object there. -/
theorem LoopAction.exists_twistedSection (S : LoopAction σ) {h : turnForward.rot = 1}
    (hS : IsLoopLift θ σ turnForward h (S.app turnForward h))
    (hc : HasCalculusAt (gridDelooping E) (squareBox 0))
    (hm : ∀ z : E, ∃ ψ : TwistedSection θ (PictureCell.mk (squareCell 0)),
      Nonempty ((squareValue E).obj
        ((TwistedSection.value θ (J := squareBox 0) (𝟙 _)).obj ψ) ≅ z)) :
    ∃ φ : TwistedSection θ (FramedPictureCell.incl.obj X),
      Nonempty ((framedShift X).obj φ.obj ≅ σ) :=
  ⟨⟨S.extension, S.isTwisted_extension θ h fun x => hS.map_turn_path hc hm x⟩,
    ⟨S.restrictExtensionIso⟩⟩

end HigherFusion

end
