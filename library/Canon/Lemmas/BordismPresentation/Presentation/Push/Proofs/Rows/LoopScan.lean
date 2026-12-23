/-
The scan of the cell which puts a torus on a circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CellSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopConj
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.CupBehind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.LoopPath
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares

/-!
# The scan of the torus on a circle

Behind a cup the cell which puts a torus on a circle scans to the loop move of the newest colour:
the cells of the multiplication scan to identities and the loop at the cup to the move.  The
torus taken off a circle scans to the move backwards.

## Main results

* `Push.conjugateCell_evalAppend`: the conjugate of a cell in front of a path.
* `Push.conjugateCell_cupTorusLoop`, `Push.conjugateCell_cupTorusLoopClose`: the conjugates of
  the torus put on a circle and taken off it, behind a cup.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A cell in front of a path is conjugated at the state to which the path scans. -/
theorem conjugateCell_evalAppend {L L' L'' : List PUnit.{u + 1}}
    {p p' : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D p')
    (r : Layers RibbonLayer L' L'') (t : State L'') :
    conjugateCell (p := p.append r) (q := p'.append r)
        ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (p'.evalAppend _ _ r).inv) t =
      eqToHom (congrArg (fun s => State.value D s) (scanPath_append p r t)) ≫
        conjugateCell m (scanPath r t) ≫
        eqToHom (congrArg (fun s => State.value D s) (scanPath_append p' r t).symm) := by
  rw [← cancel_mono (eqToHom (congrArg (fun s => State.value D s) (scanPath_append p' r t))),
    ← cancel_epi (pathCell D (p.append r) t).hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% (pathCell_append p r t)]
  simp only [conjugateCell, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [pathCell_append p' r t]
  simp only [inv_hom_whiskerRight_assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc]

/-- The inverse of a cell with a trivial conjugate has a trivial conjugate. -/
theorem conjugateCell_inv_of_eqToHom {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D p') {t : State L'} (e : scanPath p t = scanPath p' t)
    (h : conjugateCell m.hom t = eqToHom (congrArg (fun s => State.value D s) e)) :
    conjugateCell m.inv t = eqToHom (congrArg (fun s => State.value D s) e.symm) := by
  rw [← cancel_epi (eqToHom (congrArg (fun s => State.value D s) e)), eqToHom_trans, eqToHom_refl,
    ← h, ← conjugateCell_comp, Iso.hom_inv_id, conjugateCell_id]

/-- The associator behind the pair scans to identities at the newest colour. -/
theorem conjugateCell_assocBehindPair {q : ℕ} (ps : List (Fin (q + 1) × Fin (q + 1)))
    (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
    (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit) :
    conjugateCell
      (p := .cons (.cons letter (.of (.pair [])))
        (.cons (.cons letter (.of (.pants []))) (.cons (.of (.pants [])) (.nil [letter]))))
      (q := pairPantsPath.{u})
      ((Layer.cons letter (.of (RibbonLayer.pair ([] : List PUnit.{u + 1})))).eval (letterValue D)
        (fun g => layerValue D g) ◁ (assocHead D []).inv)
      (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) = 𝟙 _ ∧
    conjugateCell (p := pairPantsPath.{u})
      (q := .cons (.cons letter (.of (.pair [])))
        (.cons (.cons letter (.of (.pants []))) (.cons (.of (.pants [])) (.nil [letter]))))
      ((Layer.cons letter (.of (RibbonLayer.pair ([] : List PUnit.{u + 1})))).eval (letterValue D)
        (fun g => layerValue D g) ◁ (assocHead D []).hom)
      (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) = 𝟙 _ := by
  have ha := conjugateCell_assocHead (L := ([] : List PUnit.{u + 1})) (0 : Fin (q + 1))
    (PUnit.unit : NestColouring (q + 1) []) ps (Forest.isCompatible_merge_act hP ht _ 0)
  have ha' := conjugateCell_inv_of_eqToHom (assocHead D []) rfl ha
  constructor
  · refine (conjugateCell_cons _ _ _).trans ?_
    refine ((congrArg (fun z => _ ≫ _ ◁ z ≫ _) ha').trans
      ((congrArg (fun z => _ ≫ z ≫ _) (Bicategory.whiskerLeft_id _ _)).trans
        (congrArg (fun z => _ ≫ z) (Category.id_comp _)))).trans ?_
    exact Iso.inv_hom_id _
  · refine (conjugateCell_cons _ _ _).trans ?_
    refine ((congrArg (fun z => _ ≫ _ ◁ z ≫ _) ha).trans
      ((congrArg (fun z => _ ≫ z ≫ _) (Bicategory.whiskerLeft_id _ _)).trans
        (congrArg (fun z => _ ≫ z) (Category.id_comp _)))).trans ?_
    exact Iso.inv_hom_id _

variable (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hP ht hT

/-- The unit on the second input scans to identities at the newest colour. -/
theorem conjugateCell_unitBehind {q : ℕ} (ps : List (Fin (q + 1) × Fin (q + 1))) :
    conjugateCell (rightUnitHead D ([] : List PUnit.{u + 1})).inv
        (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) = 𝟙 _ ∧
      conjugateCell (rightUnitHead D ([] : List PUnit.{u + 1})).hom
        (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) = 𝟙 _ := by
  have hR := Forest.rightTriangle_act D.assoc D.leftUnit (c := (0 : Fin (q + 1))) D.rightUnit
    (hT _) (Forest.isCompatible_merge_act hP ht _ 0) (Forest.isCompatible_absorb_act hP hT ht _ 0)
  have hr := conjugateCell_rightUnitHead (L := ([] : List PUnit.{u + 1})) (0 : Fin (q + 1))
    (PUnit.unit : NestColouring (q + 1) []) ps hR
  exact ⟨conjugateCell_inv_of_eqToHom (rightUnitHead D []) rfl hr, hr⟩

variable (hN : IsHeadNatural D)
include hN

/-- **The torus on a circle behind a cup scans to the loop move.** -/
theorem conjugateCell_cupTorusLoop {q : ℕ} (ps : List (Fin (q + 1) × Fin (q + 1))) :
    conjugateCell (p := .cons (.of (.cup [])) (.nil [letter.{u}]))
        (q := .cons (.of (.cup [])) pairPantsPath)
        ((Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
          (fun g => layerValue D g) ◁ torusLoop.{w, v, u₁, u} D)
        (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) =
      (TailMove.loop D (0 : Fin (q + 1)) ps).pushAt.{w, v, u₁, u} rfl rfl := by
  let s₁ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, ps⟩
  let c := newestLetter.{u} q
  let s' : State [letter.{u}, letter] := ⟨q + 1, (0, c), ps⟩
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
  have hb := eq_of_heq (conjugateCell_cupBehind hN (loopHead D ([] : List PUnit.{u + 1}))
    (0 : Fin (q + 1)) c ps)
  rw [conjugateCell_cons]
  rw [torusLoop, conjugateCell_comp, h₁]
  refine ((congrArg (fun z => _ ≫ _ ◁ z ≫ _) ((Category.id_comp _).trans
    (((conjugateCell_comp _ _ s₁).trans (congrArg₂ (· ≫ ·) h₂ h₃)).trans
      (Category.comp_id _)))).trans
      ((conjugateCell_cons _ _ s').symm.trans hb)).trans ?_
  rw [conjugateCell_loopHead, TailMove.pushAt, TailMove.homAt_rfl]
  exact (Bicategory.whiskerLeft_comp _ _ _).trans
    (congrArg (fun z => _ ≫ z) (triangle_assoc_comp_right _ _).symm)

/-- **The torus off a circle behind a cup scans to the loop move backwards.** -/
theorem conjugateCell_cupTorusLoopClose {q : ℕ} (ps : List (Fin (q + 1) × Fin (q + 1))) :
    conjugateCell (p := .cons (.of (.cup [])) pairPantsPath)
        (q := .cons (.of (.cup [])) (.nil [letter.{u}]))
        ((Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
          (fun g => layerValue D g) ◁ torusLoopClose.{w, v, u₁, u} D)
        (⟨q + 1, newestLetter.{u} q, ps⟩ : State [letter.{u}]) =
      (TailMove.loop D (0 : Fin (q + 1)) ps).pullAt.{w, v, u₁, u} rfl rfl := by
  let s₁ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, ps⟩
  let c := newestLetter.{u} q
  let s' : State [letter.{u}, letter] := ⟨q + 1, (0, c), ps⟩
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
  have hb := eq_of_heq (conjugateCell_cupBehind hN (loopCloseHead D ([] : List PUnit.{u + 1}))
    (0 : Fin (q + 1)) c ps)
  rw [conjugateCell_cons]
  rw [torusLoopClose]
  refine ((congrArg (fun z => _ ≫ _ ◁ z ≫ _) (((conjugateCell_comp _ _ s₁).trans
    (congrArg₂ (· ≫ ·) h₃ ((conjugateCell_comp _ _ s₁).trans (congrArg₂ (· ≫ ·) h₂ h₁)))).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).trans
      ((conjugateCell_cons _ _ s').symm.trans hb)).trans ?_
  rw [conjugateCell_loopCloseHead, TailMove.pullAt, TailMove.invAt_rfl]
  refine (Bicategory.whiskerLeft_comp _ _ _).trans ?_
  have key : ∀ {a b c : N.carrier} (f : a ⟶ b) {g g' : b ⟶ c} (z : 𝟙 b ≫ g ⟶ g'),
      f ◁ (λ_ g).inv ≫ f ◁ z = (ρ_ f).inv ▷ g ≫ (α_ f (𝟙 b) g).hom ≫ f ◁ z := by
    intros
    simp
  exact key _ _

end BordismPresentation.Push
