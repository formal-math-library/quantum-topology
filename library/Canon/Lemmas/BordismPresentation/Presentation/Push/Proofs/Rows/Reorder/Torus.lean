/-
The torus put on a circle at the newest colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.LoopScan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.LiftScan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Moves

/-!
# The torus on a circle of the newest colour

The cells of the multiplication scan to identities and the loop on the second letter to a pair put
into the slots, so the torus put on a circle of the newest colour puts in a loop in front of the
pairs of that colour, without a cup in front; likewise the torus taken off.

## Main results

* `Push.conjugateCell_torusLoop`, `Push.conjugateCell_torusLoopClose`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  {q : ℕ}
  (hA : Forest.Respects (Forest.absorb D.mul D.leftUnit (q + 1) 0)
    ((Forest.cupCarries D.unit (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    (Forest.Carries.id (Forest.act D.mul (q + 1) 0)))
  (hM : Forest.Respects (Forest.merge D.mul D.assoc (q + 1) 0)
    ((Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).shift.comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    ((Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)))
include hP ht hT hA hM

/-- **The torus on a circle of the newest colour puts a loop in.** -/
theorem conjugateCell_torusLoop (ps : List (Fin (q + 1) × Fin (q + 1))) :
    conjugateCell (torusLoop.{w, v, u₁, u} D)
        (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) =
      Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q) ◁
        (((λ_ (pairsRun D ps)).inv ≫ loopCell D 0 ▷ pairsRun D ps) ▷
          Forest.dropAll D.counit (q + 1)) := by
  let s₁ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, ps⟩
  let s' : State [letter.{u}, letter] := ⟨q + 1, (0, newestLetter.{u} q), ps⟩
  have h₁ := (conjugateCell_unitBehind hP ht hT ps).1
  have h₃ := (conjugateCell_assocBehindPair ps hP ht).1
  have h₂ : conjugateCell
      (p := ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter).append
        (.cons (.of (.pants [])) (.nil [letter.{u}])))
      (q := ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift
        letter).append (.cons (.of (.pants [])) (.nil _)))
      ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter)
          (.cons (.of (.pants [])) (.nil _))).hom ≫
        liftOneCell letter (loopHead D []) ▷ _ ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift letter)
          (.cons (.of (.pants [])) (.nil _))).inv) s₁ =
      conjugateCell (liftOneCell letter (loopHead D [])) s' :=
    (conjugateCell_evalAppend _ _ s₁).trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [torusLoop, conjugateCell_comp, h₁]
  exact ((Category.id_comp _).trans (((conjugateCell_comp _ _ s₁).trans
    (congrArg₂ (· ≫ ·) h₂ h₃)).trans (Category.comp_id _))).trans
      (conjugateCell_liftLoopHead (L := ([] : List PUnit.{u + 1})) PUnit.unit ps hA hM)

/-- **The torus off a circle of the newest colour takes a loop out.** -/
theorem conjugateCell_torusLoopClose (ps : List (Fin (q + 1) × Fin (q + 1))) :
    conjugateCell (torusLoopClose.{w, v, u₁, u} D)
        (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) =
      Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q) ◁
        ((unloopCell D 0 ▷ pairsRun D ps ≫ (λ_ (pairsRun D ps)).hom) ▷
          Forest.dropAll D.counit (q + 1)) := by
  let s₁ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, ps⟩
  let s' : State [letter.{u}, letter] := ⟨q + 1, (0, newestLetter.{u} q), ps⟩
  have h₁ := (conjugateCell_unitBehind hP ht hT ps).2
  have h₃ := (conjugateCell_assocBehindPair ps hP ht).2
  have h₂ : conjugateCell
      (p := ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift
        letter).append (.cons (.of (.pants [])) (.nil _)))
      (q := ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter).append
        (.cons (.of (.pants [])) (.nil [letter.{u}])))
      ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.pair [])) (.cons (.of (.pants [])) (.nil [letter]))).lift letter)
          (.cons (.of (.pants [])) (.nil _))).hom ≫
        liftOneCell letter (loopCloseHead D []) ▷ _ ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((Layers.cons (.of (.cup [])) (.nil [letter])).lift letter)
          (.cons (.of (.pants [])) (.nil _))).inv) s₁ =
      conjugateCell (liftOneCell letter (loopCloseHead D [])) s' :=
    (conjugateCell_evalAppend _ _ s₁).trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [torusLoopClose]
  exact (((conjugateCell_comp _ _ s₁).trans
    (congrArg₂ (· ≫ ·) h₃ ((conjugateCell_comp _ _ s₁).trans (congrArg₂ (· ≫ ·) h₂ h₁)))).trans
      ((Category.id_comp _).trans (Category.comp_id _))).trans
      (conjugateCell_liftLoopCloseHead (L := ([] : List PUnit.{u + 1})) PUnit.unit ps hA hM)

end BordismPresentation.Push
