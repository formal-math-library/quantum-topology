/-
Time reversal of the values of paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Generation.ParagraphValues
import Canon.Lemmas.BordismPresentation.Model.Reduce
import Canon.Lemmas.BordismPresentation.Model.TimeReverseCells

/-!
# Reversal of the values of paragraphs

A reversal of the 2-cells of a symmetric monoidal bicategory which inverts the values of the
structure symbols sends values of paragraphs to values of paragraphs, as soon as it does so for
the values of the generating 2-morphisms.  In the bordism bicategory the time reversal of
bordisms between bordisms is such a reversal: every structure cell is made of mapping cylinders.

## Main results

* `BordismPresentation.Generation.IsParagraphValue.rev`: closure of the values of paragraphs
  under a reversal.
* `BordismPresentation.Generation.cellReverse_evalSymbol₂`: time reversal inverts the value of
  every structure symbol in the bordism bicategory.
* `BordismPresentation.Generation.IsParagraphValue.cellReverse`: closure of the values of
  paragraphs in the bordism bicategory under time reversal.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Generation

open Model

section Reversal

variable {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}
  (R : CellReversal N)

/-- The values of paragraphs are closed under a reversal of 2-cells which inverts the values of
the structure symbols and sends the values of the generating 2-morphisms to values of
paragraphs. -/
theorem IsParagraphValue.rev
    (hsym : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
      (x : BinaryWord₂.Symbol G₁ f g),
      R.rev (N.evalSymbol₂ o m x).hom = (N.evalSymbol₂ o m x).inv)
    (hgen : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
      IsParagraphValue N o m t g f (R.rev (t e)))
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {η : N.evalSentence o m f ⟶ N.evalSentence o m g} (hη : IsParagraphValue N o m t f g η) :
    IsParagraphValue N o m t g f (R.rev η) := by
  obtain ⟨p, rfl⟩ := hη
  refine Paragraph.rec
    (motive_1 := fun {a b} f g x => IsParagraphValue N o m t g f
      (R.rev (N.evalAtomOf o (fun _ => 𝟙 _) m (fun y => N.evalSymbol₂ o m y) t x)))
    (motive_2 := fun {a b} f g p => IsParagraphValue N o m t g f
      (R.rev (N.evalParagraph o m t p)))
    ?word ?hcomp ?tensor ?single ?cons p
  case word =>
    intro _ _ _ _ e
    cases e with
    | gen e => exact hgen e
    | sym x =>
      exact (congrArg (IsParagraphValue N o m t _ _) (hsym x)).mpr (IsParagraphValue.symInv x)
    | symInv x =>
      exact (congrArg (IsParagraphValue N o m t _ _) (R.rev_inv (hsym x))).mpr
        (IsParagraphValue.sym x)
  case hcomp =>
    intro _ _ _ f g f' g' p p' hp hp'
    refine (congrArg (IsParagraphValue N o m t _ _)
      ((R.rev_comp _ _).trans
        (congrArg₂ (fun y z => y ≫ z) (R.rev_whiskerLeft _ _) (R.rev_whiskerRight _ _)))).mpr ?_
    exact IsParagraphValue.comp (g := f.comp g') (hp.whiskerLeft g') (hp'.whiskerRight f)
  case tensor =>
    intro _ _ _ _ _ _ _ _ p p' hp hp'
    exact (congrArg (IsParagraphValue N o m t _ _) (R.rev_tensorMap₂ _ _)).mpr (hp.tensor hp')
  case single => exact fun _ hx => hx
  case cons =>
    intro _ _ _ _ _ x p hx hp
    exact (congrArg (IsParagraphValue N o m t _ _) (R.rev_comp _ _)).mpr (hx.comp hp)

end Reversal

/-! ### The bordism bicategory -/

noncomputable section

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

variable {k : ℕ} {X Y Z X' Y' : CobBicat k}

section Inverted

/-- Time reversal inverts an identity isomorphism. -/
theorem cellReverse_refl (f : X ⟶ Y) : cellReverse (Iso.refl f).hom = (Iso.refl f).inv :=
  cellReverse_id f

/-- If time reversal inverts an isomorphism, it inverts its inverse. -/
theorem cellReverse_symm {f g : X ⟶ Y} {e : f ≅ g} (h : cellReverse e.hom = e.inv) :
    cellReverse e.symm.hom = e.symm.inv :=
  cellReverse_inv h

/-- If time reversal inverts an isomorphism, it inverts its whiskering on the left. -/
theorem cellReverse_whiskerLeftIso (f : X ⟶ Y) {g h : Y ⟶ Z} {e : g ≅ h}
    (he : cellReverse e.hom = e.inv) :
    cellReverse (whiskerLeftIso f e).hom = (whiskerLeftIso f e).inv :=
  (cellReverse_whiskerLeft f e.hom).trans (congrArg (fun t => f ◁ t) he)

/-- If time reversal inverts an isomorphism, it inverts its whiskering on the right. -/
theorem cellReverse_whiskerRightIso {f g : X ⟶ Y} {e : f ≅ g}
    (he : cellReverse e.hom = e.inv) (h : Y ⟶ Z) :
    cellReverse (whiskerRightIso e h).hom = (whiskerRightIso e h).inv :=
  (cellReverse_whiskerRight e.hom h).trans (congrArg (fun t => t ▷ h) he)

/-- If time reversal inverts two isomorphisms, it inverts their disjoint union. -/
theorem cellReverse_tensorHomIso {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {e : f ≅ g} {e' : f' ≅ g'}
    (he : cellReverse e.hom = e.inv) (he' : cellReverse e'.hom = e'.inv) :
    cellReverse ((CobBicat.tensor k).map₂Iso
        (Iso.prod e e' : (f ×ₘ f' : (X, X') ⟶ (Y, Y')) ≅ (g ×ₘ g'))).hom =
      ((CobBicat.tensor k).map₂Iso
        (Iso.prod e e' : (f ×ₘ f' : (X, X') ⟶ (Y, Y')) ≅ (g ×ₘ g'))).inv :=
  ((cellReversal k).rev_tensorMap₂ e.hom e'.hom).trans
    (congrArg₂ (fun s t => Class.sum s t) he he')

/-- Time reversal inverts the 2-morphism of a square. -/
theorem cellReverse_squareCell {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e) :
    cellReverse (squareCell e h).hom = (squareCell e h).inv :=
  cellReverse_trans (cellReverse_mapCyl _) (cellReverse_trans (cellReverse_mapCyl _)
    (cellReverse_symm (cellReverse_trans (cellReverse_whiskerRightIso (cellReverse_mapCyl _) g)
      (cellReverse_mapCyl _))))

/-- Time reversal inverts the comparison of a composite of cylinders with a cylinder. -/
theorem cellReverse_markComp {f : X ⟶ Y} {g : Y ⟶ Z} {φ : Tight X Y} {ψ : Tight Y Z}
    {i : f ≅ companion φ} {j : g ≅ companion ψ} (hi : cellReverse i.hom = i.inv)
    (hj : cellReverse j.hom = j.inv) :
    cellReverse (markComp i j).hom = (markComp i j).inv :=
  cellReverse_trans (cellReverse_whiskerRightIso hi g)
    (cellReverse_trans (cellReverse_whiskerLeftIso _ hj) (cellReverse_mapCyl _))

/-- Time reversal inverts the comparison of a disjoint union of cylinders with a cylinder. -/
theorem cellReverse_markSum {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X Y} {ψ : Tight X' Y'}
    {i : f ≅ companion φ} {j : g ≅ companion ψ} (hi : cellReverse i.hom = i.inv)
    (hj : cellReverse j.hom = j.inv) :
    cellReverse (markSum i j).hom = (markSum i j).inv :=
  cellReverse_trans (cellReverse_tensorHomIso hi hj) (cellReverse_mapCyl _)

/-- Time reversal inverts the comparison of two marked bordisms. -/
theorem cellReverse_compareMarks {f g : X ⟶ Y} {φ ψ : Tight X Y} {i : f ≅ companion φ}
    {j : g ≅ companion ψ} (h : φ = ψ) (hi : cellReverse i.hom = i.inv)
    (hj : cellReverse j.hom = j.inv) :
    cellReverse (compareMarks i j h).hom = (compareMarks i j h).inv :=
  cellReverse_trans hi (cellReverse_trans (cellReverse_eqToIso _) (cellReverse_symm hj))

/-- Time reversal inverts the cancellation of two inverse cylinders. -/
theorem cellReverse_cancelMarks {φ : Tight X Y} {ψ : Tight Y X}
    (h : φ.trans ψ = Tight.refl X) :
    cellReverse (cancelMarks h).hom = (cancelMarks h).inv :=
  cellReverse_trans (cellReverse_mapCyl _)
    (cellReverse_trans (cellReverse_eqToIso _) (cellReverse_symm (cellReverse_refl _)))

/-- Time reversal inverts the tensorator. -/
theorem cellReverse_tensorator {Y'' : CobBicat k} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y')
    (g' : Y' ⟶ Y'') :
    cellReverse (tensorator (CobBicat.tensor k) f g f' g').hom =
      (tensorator (CobBicat.tensor k) f g f' g').inv :=
  (cellReversal k).rev_tensorComp f g f' g'

end Inverted

variable {G₀ : Type} {o : G₀ → (BordismBicat k).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type}
  {φ₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat k).evalWord o a ⟶ (BordismBicat k).evalWord o b)}

/-- **Time reversal inverts the value of every structure symbol.** -/
theorem cellReverse_evalSymbol₂ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    cellReverse ((BordismBicat k).evalSymbol₂ o φ₁ x).hom =
      ((BordismBicat k).evalSymbol₂ o φ₁ x).inv := by
  cases x
  case id => exact cellReverse_refl _
  case assocComp => exact cellReverse_symm (cellReverse_mapCyl _)
  case rightUnitComp => exact cellReverse_mapCyl _
  case leftUnitComp => exact cellReverse_mapCyl _
  case unit y =>
    cases y
    · exact cellReverse_trans (cellReverse_refl _) (cellReverse_symm (cellReverse_mapCyl _))
    · exact cellReverse_symm (cellReverse_cancelMarks _)
    · exact cellReverse_symm (cellReverse_cancelMarks _)
    · exact cellReverse_symm (cellReverse_cancelMarks (Tight.symm_trans _))
    · exact cellReverse_symm (cellReverse_cancelMarks _)
  case counit y =>
    cases y
    · exact cellReverse_trans (cellReverse_mapCyl _) (cellReverse_symm (cellReverse_refl _))
    · exact cellReverse_cancelMarks (Tight.symm_trans _)
    · exact cellReverse_cancelMarks (Tight.symm_trans _)
    · exact cellReverse_symm (cellReverse_symm (cellReverse_cancelMarks (Tight.trans_symm _)))
    · exact cellReverse_cancelMarks (Tight.symm_trans _)
  case tensorator => exact cellReverse_tensorator _ _ _ _
  case tensorUnit => exact cellReverse_symm ((cellReversal k).rev_tensorIdIso _ _)
  case assocNat =>
    refine cellReverse_symm (cellReverse_squareCell _ ?_)
    exact isOver_sumAssocBordism _ _ _
  case leftUnitNat =>
    refine cellReverse_symm (cellReverse_squareCell _ ?_)
    exact isOver_emptyHomSum _
  case rightUnitNat =>
    refine cellReverse_symm (cellReverse_squareCell _ ?_)
    exact isCellMap_symm (isOver_homSumEmpty _)
  case braidNat =>
    refine cellReverse_symm (cellReverse_squareCell _ ?_)
    exact isOver_sumCommBordism _ _
  case pentagonator =>
    refine cellReverse_compareMarks ?_
      (cellReverse_markComp (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))
        (cellReverse_markComp (cellReverse_refl _)
          (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))))
      (cellReverse_markComp (cellReverse_refl _) (cellReverse_refl _))
    exact (monoidalCompanions k).pentagon_app _ _ _ _
  case middleUnitor =>
    refine cellReverse_trans
      (cellReverse_whiskerLeftIso _ (cellReverse_symm (cellReverse_symm
        (cellReverse_compareMarks ?_
          (cellReverse_markComp (cellReverse_refl _)
            (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _)))
          (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))))))
      (cellReverse_trans (cellReverse_tensorator _ _ _ _)
        (cellReverse_trans
          (cellReverse_tensorHomIso (cellReverse_cancelMarks (Tight.symm_trans _))
            (cellReverse_mapCyl _))
          ((cellReversal k).rev_tensorIdIso _ _)))
    exact (monoidalCompanions k).middle_triangle_app _ _
  case leftUnitor₂ =>
    refine cellReverse_symm (cellReverse_symm (cellReverse_symm
      (cellReverse_compareMarks ?_ (cellReverse_markComp (cellReverse_refl _) (cellReverse_refl _))
        (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _)))))
    exact (monoidalCompanions k).left_triangle_app _ _
  case rightUnitor₂ =>
    refine cellReverse_trans (cellReverse_symm (cellReverse_mapCyl _))
      (cellReverse_trans
        (cellReverse_whiskerRightIso
          (cellReverse_symm (cellReverse_cancelMarks (Tight.symm_trans _))) _)
      (cellReverse_trans
        (cellReverse_whiskerRightIso (cellReverse_whiskerLeftIso _
          (cellReverse_symm (cellReverse_symm (cellReverse_symm
            (cellReverse_compareMarks ?_
              (cellReverse_markComp (cellReverse_refl _)
                (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _)))
              (cellReverse_refl _)))))) _)
      (cellReverse_trans (cellReverse_mapCyl _)
      (cellReverse_whiskerLeftIso _ (cellReverse_trans (cellReverse_mapCyl _)
        (cellReverse_trans
          (cellReverse_whiskerLeftIso _ (cellReverse_trans (cellReverse_tensorator _ _ _ _)
            (cellReverse_trans
              (cellReverse_tensorHomIso (cellReverse_mapCyl _)
                (cellReverse_symm
                  (cellReverse_symm (cellReverse_cancelMarks (Tight.trans_symm _)))))
              ((cellReversal k).rev_tensorIdIso _ _))))
          (cellReverse_mapCyl _)))))))
    exact (monoidalCompanions k).right_triangle_app _ _
  case hexR =>
    refine cellReverse_compareMarks ?_
      (cellReverse_markComp (cellReverse_refl _)
        (cellReverse_markComp (cellReverse_refl _) (cellReverse_refl _)))
      (cellReverse_markComp (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))
        (cellReverse_markComp (cellReverse_refl _)
          (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))))
    exact (symMonCompanions k).hexR_app _ _ _
  case hexS =>
    refine cellReverse_compareMarks ?_
      (cellReverse_markComp (cellReverse_refl _)
        (cellReverse_markComp (cellReverse_refl _) (cellReverse_refl _)))
      (cellReverse_markComp (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))
        (cellReverse_markComp (cellReverse_refl _)
          (cellReverse_markSum (cellReverse_refl _) (cellReverse_refl _))))
    exact (symMonCompanions k).hexS_app _ _ _
  case syllepsis =>
    refine cellReverse_symm (cellReverse_trans
      (cellReverse_whiskerRightIso
        (cellReverse_compareMarks ?_ (cellReverse_refl _) (cellReverse_refl _)) _)
      (cellReverse_cancelMarks (Tight.symm_trans _)))
    exact (symMonCompanions k).symm_app _ _

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  {φ₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat k).evalSentence o φ₁ f ⟶ (BordismBicat k).evalSentence o φ₁ g)}

/-- **The values of paragraphs in the bordism bicategory are closed under time reversal**, if the
reversed values of the generating 2-morphisms are values of paragraphs. -/
theorem IsParagraphValue.cellReverse
    (hgen : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
      IsParagraphValue (BordismBicat k) o φ₁ φ₂ g f (Model.cellReverse (φ₂ e)))
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {η : (BordismBicat k).evalSentence o φ₁ f ⟶ (BordismBicat k).evalSentence o φ₁ g}
    (hη : IsParagraphValue (BordismBicat k) o φ₁ φ₂ f g η) :
    IsParagraphValue (BordismBicat k) o φ₁ φ₂ g f (Model.cellReverse η) :=
  hη.rev (cellReversal k) (fun x => cellReverse_evalSymbol₂ x) hgen

end

end BordismPresentation.Generation
