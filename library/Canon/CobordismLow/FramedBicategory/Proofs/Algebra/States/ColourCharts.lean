import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ColourSentences

/-!
# Classes of coloured chains

With cusps inverse to each other, the elbows satisfy the zigzag equations among the classes of
coloured sentences and every colour is the coevaluation turned by a twist. So the class of a chain
is the loop of a word of twists.

## Main definitions

* `CobordismLow.FreeFramed.colouredPresentation`: the cusps, each inverse to its partner.
* `CobordismLow.FreeFramed.twistClass`, `CobordismLow.FreeFramed.wordClass`.

## Main results

* `CobordismLow.FreeFramed.cls_chain`: the class of a chain.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)

/-- A cusp and its partner in both orders are identities. -/
inductive ColouredRelation (ι : Type) : ∀ {a b : Word Point}
    {f g : Sentence (ColouredElbow ι) a b},
    (colouredCusps ι).Paragraph f g → (colouredCusps ι).Paragraph f g → Prop
  /-- The zigzag of the positive point is not changed by a death and a birth. -/
  | plus : ColouredRelation ι (.comp (.of .plusDeath) (.of .plusBirth)) (.id _)
  /-- The positive point is not changed by a birth and a death. -/
  | plus' : ColouredRelation ι (.comp (.of .plusBirth) (.of .plusDeath)) (.id _)
  /-- The zigzag of the negative point is not changed by a death and a birth. -/
  | minus : ColouredRelation ι (.comp (.of .minusDeath) (.of .minusBirth)) (.id _)
  /-- The negative point is not changed by a birth and a death. -/
  | minus' : ColouredRelation ι (.comp (.of .minusBirth) (.of .minusDeath)) (.id _)

/-- The coloured elbows with invertible cusps. -/
@[reducible]
def colouredPresentation (ι : Type) : SymmetricMonoidalPresentation.{0} where
  toSymmetricMonoidalComputad := colouredCusps ι
  Rel := ColouredRelation ι

/-- Coloured sentences up to cusps. -/
abbrev ColouredFree (ι : Type) : Type := (colouredPresentation ι).Free

variable {ι : Type}

/-- The universal model of the coloured elbows. -/
abbrev colouredClassModel : (colouredCusps ι).Interpretation (ColouredFree ι) :=
  (Free.universalModel (P := colouredPresentation ι)).toInterpretation

/-- The letters among the classes of coloured sentences. -/
abbrev colouredLetter (ι : Type) : Point → ClassCategory (ColouredFree ι) :=
  letterClass (colouredClassModel (ι := ι)).obj

/-- The cusp of the positive point, among coloured sentences. -/
def colouredCuspPlus : (Sentence.eval (fun x => Free.mk (P := colouredPresentation ι) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) colouredZigzagPlus) ≅
      𝟙 (Free.mk (P := colouredPresentation ι) plusWord) where
  hom := Free.ofHom₂ (P := colouredPresentation ι) ColouredCusp.plusDeath
  inv := Free.ofHom₂ (P := colouredPresentation ι) ColouredCusp.plusBirth
  hom_inv_id := Free.cellMk_eq_of_rel (P := colouredPresentation ι) ColouredRelation.plus
  inv_hom_id := Free.cellMk_eq_of_rel (P := colouredPresentation ι) ColouredRelation.plus'

/-- The cusp of the negative point, among coloured sentences. -/
def colouredCuspMinus : (Sentence.eval (fun x => Free.mk (P := colouredPresentation ι) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) colouredZigzagMinus) ≅
      𝟙 (Free.mk (P := colouredPresentation ι) minusWord) where
  hom := Free.ofHom₂ (P := colouredPresentation ι) ColouredCusp.minusDeath
  inv := Free.ofHom₂ (P := colouredPresentation ι) ColouredCusp.minusBirth
  hom_inv_id := Free.cellMk_eq_of_rel (P := colouredPresentation ι) ColouredRelation.minus
  inv_hom_id := Free.cellMk_eq_of_rel (P := colouredPresentation ι) ColouredRelation.minus'

open MonoidalCategory

/-- The class of the evaluation. -/
abbrev colouredEvClass (ι : Type) : colouredLetter ι .plus ⊗ colouredLetter ι .minus ⟶
    𝟙_ (ClassCategory (ColouredFree ι)) :=
  cls ((colouredClassModel (ι := ι)).hom (ColouredElbow.ev (ι := ι)))

/-- The class of the coevaluation. -/
abbrev colouredCoevClass (ι : Type) : 𝟙_ (ClassCategory (ColouredFree ι)) ⟶
    colouredLetter ι .plus ⊗ colouredLetter ι .minus :=
  cls ((colouredClassModel (ι := ι)).hom (ColouredElbow.coev (ι := ι)))

/-- The elbows satisfy the zigzag equations up to cusps. -/
theorem isZigzag_coloured :
    MonoidalElbows.IsZigzag (colouredEvClass ι) (colouredCoevClass ι) := by
  refine isZigzag_cls (B := ColouredFree ι) ⟨?_⟩ ⟨?_⟩
  · have h := colouredCuspPlus (ι := ι)
    simp only [zigzagFst, Sentence.eval] at h ⊢
    exact h
  · have h := colouredCuspMinus (ι := ι)
    simp only [zigzagSnd, Sentence.eval] at h ⊢
    exact h

/-- The class of an inserted colour. -/
abbrev colourClass (i : ι) : 𝟙_ (ClassCategory (ColouredFree ι)) ⟶
    colouredLetter ι .plus ⊗ colouredLetter ι .minus :=
  cls ((colouredClassModel (ι := ι)).hom (ColouredElbow.ins i))

/-- The twist of a colour: the coevaluation turned by it is the colour. -/
def twistClass (i : ι) : colouredLetter ι .plus ⟶ colouredLetter ι .plus :=
  (TwistedComposites.exists_eq_coev_first isZigzag_coloured (colourClass i)).choose

/-- The defining property of the twist of a colour. -/
theorem colourClass_eq (i : ι) :
    colourClass i = colouredCoevClass ι ≫ twistClass i ▷ colouredLetter ι .minus :=
  (TwistedComposites.exists_eq_coev_first isZigzag_coloured (colourClass i)).choose_spec

/-- The twist of a word of colours. -/
def wordClass (w : List ι) : colouredLetter ι .plus ⟶ colouredLetter ι .plus :=
  w.foldr (fun i f ↦ twistClass i ≫ f) (𝟙 _)

/-- The class of a chain is the coevaluation turned by its word. -/
theorem cls_chain : ∀ l : List ι,
    (cls (colouredClassModel.evalHom (chain l)) : 𝟙_ (ClassCategory (ColouredFree ι)) ⟶
      colouredLetter ι .plus ⊗ colouredLetter ι .minus) =
      colouredCoevClass ι ≫ wordClass l ▷ colouredLetter ι .minus
  | [] => by
    change colouredCoevClass ι = _
    simp [wordClass]
  | [i] => by
    change colourClass i = _
    rw [colourClass_eq]
    simp [wordClass]
  | i :: j :: l => by
    let A := colouredLetter ι .plus
    let B := colouredLetter ι .minus
    change colourClass i ≫ (((ρ_ A).inv ≫ (𝟙 A ⊗ₘ
      ((cls (colouredClassModel.evalHom (chain (j :: l))) :
        𝟙_ (ClassCategory (ColouredFree ι)) ⟶ A ⊗ B) ≫ (β_ A B).hom)) ≫ (α_ A B A).inv ≫
        (colouredEvClass ι ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ⊗ₘ 𝟙 B) = _
    rw [cls_chain (j :: l), colourClass_eq]
    exact join_twist isZigzag_coloured (twistClass i) (wordClass (j :: l))

/-- The class of the circle of a chain is the loop of its word. -/
theorem cls_circle (l : List ι) :
    (cls (colouredClassModel.evalHom (.comp (chain l) (.of .ev))) :
      𝟙_ (ClassCategory (ColouredFree ι)) ⟶ 𝟙_ (ClassCategory (ColouredFree ι))) =
      TwistedComposites.loop (colouredLetter ι) (colouredEvClass ι) (colouredCoevClass ι)
        (wordClass l) :=
  (congrArg (· ≫ colouredEvClass ι) (cls_chain l)).trans (Category.assoc _ _ _)

end CobordismLow.FreeFramed
