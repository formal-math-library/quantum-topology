/-
The relations of the unoriented bordism presentation in the presentation of elbows and twists.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Dictionary
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Unfolds
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PresentationReduction

/-!
# The relations of the unoriented presentation hold in the presentation with twists

The inversions, swallowtails and squares compare pastings of cusps and twists into 1-morphisms
without loops, and each cusp flip compares conjugates of the two pieces of a flip between folds or
unfolds without loops, whatever coherence paragraphs join the cusps. So, translated, all relations
of `FurtherNotions.UnorientedBordism.presentation` hold in `Canon.Bord2.Unoriented.presentation`.

## Main definitions

* `Canon.Bridge.UnorientedDictionary.paragraph`: a paragraph read on elbows, cusps and twists.
* `Canon.Bridge.UnorientedDictionary.RelationsHold`: the translated relations hold for an
  interpretation.

## Main results

* `Canon.Bord2.Unoriented.isReduced_ofModel`.
* `Canon.Bridge.UnorientedDictionary.relationsHold_of_model`.
-/

noncomputable section

open CategoryTheory Bicategory

universe w v t

namespace Canon.Bord2.Unoriented

open SymmetricMonoidalBicategoryData SymmetricMonoidalComputad SymmetricMonoidalPresentation
  SymmetricMonoidalPresentation.Free

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Two parallel pastings into a 1-morphism without loops are equal. -/
theorem eq_of_isPastingOf {x y : presentation.Free} {k l : x ⟶ y} {η θ : k ⟶ l}
    (hl : HasNoLoops twists l) (hη : IsPastingOf twists η) (hθ : IsPastingOf twists θ) :
    η = θ := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  exact ((Iso.hom_inv_id_assoc i η).symm.trans
    ((congrArg (i.hom ≫ ·) (hl _ (hi.inv.comp hη))).trans (Category.comp_id _)))

/-- Twists of both elbows of a second zigzag, between a creation and a cancellation, cancel if
they are inverse. -/
theorem twisted_zigzag_inv_hom {x : M} {e e' : tensorObj x x ⟶ unit} {c c' : unit ⟶ tensorObj x x}
    {k : x ⟶ x} (F : zigzagSnd e' c' ≅ k) {q : k ⟶ 𝟙 x} {q' : 𝟙 x ⟶ k} {A : e ⟶ e'} {A' : e' ⟶ e}
    {C : c ⟶ c'} {C' : c' ⟶ c} (hA : A' ≫ A = 𝟙 _) (hC : C' ≫ C = 𝟙 _) (hq : q' ≫ q = 𝟙 _) :
    (q' ≫ F.inv ≫ (leftUnitor x).inv ◁ tensorHom c' (𝟙 x) ◁ (associator x x x).hom ◁
          tensorHom₂ (𝟙 (𝟙 x)) A' ▷ (rightUnitor x).inv ≫
        (leftUnitor x).inv ◁ tensorHom₂ C' (𝟙 (𝟙 x)) ▷
          ((associator x x x).hom ≫ tensorHom (𝟙 x) e ≫ (rightUnitor x).inv)) ≫
      ((leftUnitor x).inv ◁ tensorHom₂ C (𝟙 (𝟙 x)) ▷
          ((associator x x x).hom ≫ tensorHom (𝟙 x) e ≫ (rightUnitor x).inv) ≫
        (leftUnitor x).inv ◁ tensorHom c' (𝟙 x) ◁ (associator x x x).hom ◁
            tensorHom₂ (𝟙 (𝟙 x)) A ▷ (rightUnitor x).inv ≫ F.hom ≫ q) = 𝟙 (𝟙 x) := by
  have h₁ : tensorHom₂ C' (𝟙 (𝟙 x)) ≫ tensorHom₂ C (𝟙 (𝟙 x)) = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp, hC, Category.comp_id, HomFunctor.tensorHom₂_id]
  have h₂ : tensorHom₂ (𝟙 (𝟙 x)) A' ≫ tensorHom₂ (𝟙 (𝟙 x)) A = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp, hA, Category.comp_id, HomFunctor.tensorHom₂_id]
  simp only [Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc ((leftUnitor x).inv) (tensorHom₂ C' (𝟙 (𝟙 x)) ▷ _),
    ← comp_whiskerRight, h₁, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp,
    ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, h₂, id_whiskerRight]
  simp only [Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  exact hq

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- The values of the generators in a model are reduced. -/
theorem isReduced_ofModel (I : presentation.Model M) : IsReduced I.toInterpretation where
  cupSaddle := by apply eval_relation I (.morse .cupSaddle)
  cupSaddleEv := by apply eval_relation I (.morse .cupSaddleEv)
  saddleCap := by apply eval_relation I (.morse .saddleCap)
  saddleCapEv := by apply eval_relation I (.morse .saddleCapEv)
  cusp_hom_inv := by apply eval_relation I .cuspInversion
  cusp_inv_hom := by apply eval_relation I .cuspInversion'
  evTwist_untwist := by apply eval_relation I .evTwistUntwist
  evUntwist_twist := by apply eval_relation I .evUntwistTwist
  coevTwist_untwist := by apply eval_relation I .coevTwistUntwist
  coevUntwist_twist := by apply eval_relation I .coevUntwistTwist
  evTwistTwice := by apply eval_relation I .evTwistTwice
  coevTwistTwice := by apply eval_relation I .coevTwistTwice
  symmetryCap := by apply eval_relation I .symmetryCap
  swallowtailRev :=
    ((Category.comp_id _).symm.trans (congrArg ((cellsOf I.toInterpretation).swallowtailRev ≫ ·)
      ((eval_swallowtail _).symm.trans (eval_relation I .swallowtail)).symm)).trans
        ((cellsOf I.toInterpretation).swallowtailRev_comp_swallowtail
          (eval_relation I .cuspInversion) (twisted_zigzag_inv_hom (zigzagFlip _ _)
            (eval_relation I .evUntwistTwist)
            (eval_relation I .coevUntwistTwist) (eval_relation I .cuspInversion')))
  swallowtailEvRev :=
    ((Category.comp_id _).symm.trans (congrArg ((cellsOf I.toInterpretation).swallowtailEvRev ≫ ·)
      ((eval_swallowtailEv _).symm.trans (eval_relation I .swallowtailEv)).symm)).trans
        ((cellsOf I.toInterpretation).swallowtailEvRev_comp_swallowtailEv
          (eval_relation I .cuspInversion) (twisted_zigzag_inv_hom (zigzagFlip _ _)
            (eval_relation I .evUntwistTwist)
            (eval_relation I .coevUntwistTwist) (eval_relation I .cuspInversion')))
  flipRev := (eval_flipCuspSaddleRev _).symm.trans
    ((eval_relation I (.cuspFlip .flipRev)).trans (eval_flipSaddleCuspRev _))

end Canon.Bord2.Unoriented

namespace Canon.Bridge.UnorientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Unoriented
open Bordism (BordTwoGen₁)
open Bordism.BordTwo (zigzagOne)
open FurtherNotions.UnorientedBordism (Generator MorseCuspRelation SymmetryRelation gen turnedCusp
  turnedCuspInv)

/-- A paragraph read on the generators of elbows, cusps and twists. -/
abbrev paragraph {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (p : Paragraph @Generator f g) :
    computad.Paragraph (toSentence point elbow f) (toSentence point elbow g) :=
  toParagraph (G' := computad) point elbow cell p

/-- The translated relations hold for an interpretation. -/
def RelationsHold {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
    (J : computad.Interpretation M) : Prop :=
  ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (r s : Paragraph @Generator f g), FurtherNotions.UnorientedBordism.presentation.rel r s →
      J.eval₂ (paragraph r) = J.eval₂ (paragraph s)

/-- A binary word as an object of the presentation. -/
abbrev obj (a : FreeMonoidalCategory PUnit.{2}) : presentation.Free :=
  ⟨toWord Canon.Bridge.UnorientedDictionary.point a⟩

/-- A binary sentence as a 1-morphism of the presentation. -/
abbrev hom {a b : FreeMonoidalCategory PUnit.{2}} (f : BinarySentence BordTwoGen₁ a b) :
    obj a ⟶ obj b :=
  toSentence Canon.Bridge.UnorientedDictionary.point elbow f

/-- The class of a paragraph in the presentation. -/
abbrev class₂ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (p : Paragraph @Generator f g) : hom f ⟶ hom g :=
  cellMk (P := presentation) (paragraph p)

section Classes

variable {a b c : FreeMonoidalCategory PUnit.{2}} {f g h : BinarySentence BordTwoGen₁ a b}

/-- The class of a concatenation is the composite of the classes. -/
theorem class₂_append (q : Paragraph @Generator g h)
    (p : Paragraph @Generator f g) :
    class₂ (q.append p) = class₂ p ≫ class₂ q :=
  Free.cell_eq fun _ _ _ I =>
    toParagraph_append (P' := presentation) Canon.Bridge.UnorientedDictionary.point elbow cell
      I.toInterpretation q p

/-- A coherence paragraph is a pasting. -/
theorem isPastingOf_coherence {p : Paragraph @Generator f g} (hp : p.IsCoherence) :
    IsPastingOf twists (class₂ p) :=
  isPastingOf_toParagraph (P' := presentation) Canon.Bridge.UnorientedDictionary.point elbow cell
    twists p hp

/-- An identity paragraph is the identity. -/
theorem class₂_idCell : class₂ (.idCell f : Paragraph @Generator f f) = 𝟙 (hom f) :=
  Free.cell_eq fun _ _ _ _ => rfl

/-- An identity paragraph is a pasting. -/
theorem isPastingOf_idCell : IsPastingOf twists
    (class₂ (.idCell f : Paragraph @Generator f f)) :=
  isPastingOf_coherence (by exact trivial)

/-- An identity paragraph is conjugate to the identity. -/
theorem isConjugate_idCell : IsConjugate twists
    (class₂ (.idCell f : Paragraph @Generator f f)) (𝟙 (hom f)) :=
  .of_eq class₂_idCell

/-- A whiskering of a pasting by a sentence applied after it is a pasting. -/
theorem isPastingOf_whiskerLeft {f : BinarySentence BordTwoGen₁ b c}
    {g g' : BinarySentence BordTwoGen₁ a b} {p : Paragraph @Generator g g'}
    (hp : IsPastingOf twists (class₂ p)) : IsPastingOf twists (class₂ (.whiskerLeft f p)) :=
  (hp.whiskerRight (hom f)).comp (isPastingOf_idCell.whiskerLeft (hom g'))

/-- A whiskering of a pasting by a sentence applied before it is a pasting. -/
theorem isPastingOf_whiskerRight {g g' : BinarySentence BordTwoGen₁ b c}
    {f : BinarySentence BordTwoGen₁ a b} {p : Paragraph @Generator g g'}
    (hp : IsPastingOf twists (class₂ p)) : IsPastingOf twists (class₂ (.whiskerRight p f)) :=
  (isPastingOf_idCell.whiskerRight (hom g)).comp (hp.whiskerLeft (hom f))

/-- A tensor product of pastings is a pasting. -/
theorem isPastingOf_tensor {a' b' : FreeMonoidalCategory PUnit.{2}}
    {f' g' : BinarySentence BordTwoGen₁ a' b'} {p : Paragraph @Generator f g}
    {q : Paragraph @Generator f' g'} (hp : IsPastingOf twists (class₂ p))
    (hq : IsPastingOf twists (class₂ q)) :
    IsPastingOf twists (class₂ (Paragraph.tensor p q)) :=
  hp.tensor hq

/-- A horizontal composite of pastings is a pasting. -/
theorem isPastingOf_hcomp {f f' : BinarySentence BordTwoGen₁ b c}
    {g g' : BinarySentence BordTwoGen₁ a b} {p : Paragraph @Generator f f'}
    {q : Paragraph @Generator g g'} (hp : IsPastingOf twists (class₂ p))
    (hq : IsPastingOf twists (class₂ q)) : IsPastingOf twists (class₂ (p.hcomp q)) :=
  (hq.whiskerRight (hom f)).comp (hp.whiskerLeft (hom g'))

/-- A concatenation of pastings is a pasting. -/
theorem isPastingOf_append {q : Paragraph @Generator g h}
    {p : Paragraph @Generator f g} (hq : IsPastingOf twists (class₂ q))
    (hp : IsPastingOf twists (class₂ p)) : IsPastingOf twists (class₂ (q.append p)) :=
  (class₂_append q p).symm ▸ hp.comp hq

/-- A whiskering by a sentence applied after is conjugate to the whiskering of the class. -/
theorem isConjugate_whiskerLeft {f : BinarySentence BordTwoGen₁ b c}
    {g g' : BinarySentence BordTwoGen₁ a b} (p : Paragraph @Generator g g') :
    IsConjugate twists (class₂ (.whiskerLeft f p)) (class₂ p ▷ hom f) :=
  isConjugate_comp_pasting ((isPastingOf_idCell (f := f)).whiskerLeft (hom g'))
    (class₂ p ▷ hom f)

/-- A whiskering by a sentence applied before is conjugate to the whiskering of the class. -/
theorem isConjugate_whiskerRight {g g' : BinarySentence BordTwoGen₁ b c}
    {f : BinarySentence BordTwoGen₁ a b} (p : Paragraph @Generator g g') :
    IsConjugate twists (class₂ (.whiskerRight p f)) (hom f ◁ class₂ p) :=
  isConjugate_pasting_comp ((isPastingOf_idCell (f := f)).whiskerRight (hom g))
    (hom f ◁ class₂ p)

/-- A tensor product with an identity paragraph is conjugate to the one with the identity. -/
theorem isConjugate_tensor_idCell {a' b' : FreeMonoidalCategory PUnit.{2}}
    {k : BinarySentence BordTwoGen₁ a' b'} (p : Paragraph @Generator f g) :
    IsConjugate twists (class₂ (Paragraph.tensor p (.idCell k)))
        (tensorHom₂ (class₂ p) (𝟙 (hom k))) ∧
      IsConjugate twists (class₂ (Paragraph.tensor (.idCell k) p))
        (tensorHom₂ (𝟙 (hom k)) (class₂ p)) :=
  ⟨(IsConjugate.refl (class₂ p)).tensor (isConjugate_idCell (f := k)),
    (isConjugate_idCell (f := k)).tensor (IsConjugate.refl (class₂ p))⟩

/-- A pasting after may be removed up to conjugacy. -/
theorem isConjugate_append_of_left {q : Paragraph @Generator g h}
    (hq : IsPastingOf twists (class₂ q)) (p : Paragraph @Generator f g) :
    IsConjugate twists (class₂ (q.append p)) (class₂ p) :=
  (IsConjugate.of_eq (class₂_append q p)).trans (isConjugate_comp_pasting hq _)

/-- A pasting before may be removed up to conjugacy. -/
theorem isConjugate_append_of_right (q : Paragraph @Generator g h)
    {p : Paragraph @Generator f g} (hp : IsPastingOf twists (class₂ p)) :
    IsConjugate twists (class₂ (q.append p)) (class₂ q) :=
  (IsConjugate.of_eq (class₂_append q p)).trans (isConjugate_pasting_comp hp _)

/-- The class of the paragraph of a 2-morphism of the generators is its class. -/
theorem cellMk_out {x y : Gen} {u u' : x ⟶ y} (η : u ⟶ u') :
    cellMk (P := presentation) (a := ⟨x.word⟩) (b := ⟨y.word⟩) (Quotient.out η) =
      toPresented (R := fun η θ => Relation η θ) η :=
  congrArg (toPresented (R := fun η θ => Relation η θ)) (Quotient.out_eq η)

/-- A composite of 2-morphisms of the generators has the composite of their classes. -/
theorem toPresented_comp {x y : Gen} {u u' u'' : x ⟶ y} (η : u ⟶ u') (θ : u' ⟶ u'') :
    toPresented (R := fun η θ => Relation η θ) (η ≫ θ) =
      toPresented (R := fun η θ => Relation η θ) η ≫ toPresented θ :=
  Quotient.inductionOn₂ η θ fun _ _ => rfl

/-- A composite of pastings of the generators is a pasting. -/
theorem isPastingOf_toPresented_comp {x y : Gen} {u u' u'' : x ⟶ y} {η : u ⟶ u'} {θ : u' ⟶ u''}
    (hη : IsPastingOf twists (toPresented (R := fun η θ => Relation η θ) η))
    (hθ : IsPastingOf twists (toPresented (R := fun η θ => Relation η θ) θ)) :
    IsPastingOf twists (toPresented (R := fun η θ => Relation η θ) (η ≫ θ)) :=
  (congrArg (IsPastingOf twists) (toPresented_comp η θ)).mpr (hη.comp hθ)

/-- The class of a rebracketing is a pasting. -/
theorem isPastingOf_rebracket {u v w x y z : Gen} (f : u ⟶ v) (g : v ⟶ w) (h : w ⟶ x)
    (k : x ⟶ y) (l : y ⟶ z) :
    IsPastingOf twists (toPresented (R := fun η θ => Relation η θ) (rebracket f g h k l).hom) ∧
      IsPastingOf twists (toPresented (R := fun η θ => Relation η θ) (rebracket f g h k l).inv) :=
  ⟨isPastingOf_toPresented_comp (.cohInv (Coherence.compAssoc _ _ _))
      (isPastingOf_toPresented_comp (.cohInv (Coherence.compAssoc _ _ _))
        (.cohInv (Coherence.compAssoc _ _ _))),
    isPastingOf_toPresented_comp
      (isPastingOf_toPresented_comp (.coh (Coherence.compAssoc _ _ _))
        (.coh (Coherence.compAssoc _ _ _))) (.coh (Coherence.compAssoc _ _ _))⟩

/-- The cusps are pastings. -/
theorem isPastingOf_cusp :
    IsPastingOf twists (class₂ (gen .cusp)) ∧ IsPastingOf twists (class₂ (gen .cuspInv)) := by
  refine ⟨?_, ?_⟩
  all_goals refine (congrArg (IsPastingOf twists) (cellMk_out _)).mpr ?_
  · exact isPastingOf_toPresented_comp (isPastingOf_rebracket _ _ _ _ _).1
      (isPastingOf_toPresented_comp isPastingOf_cusps.1.1 (.id _))
  · exact isPastingOf_toPresented_comp (.id _)
      (isPastingOf_toPresented_comp isPastingOf_cusps.1.2 (isPastingOf_rebracket _ _ _ _ _).2)

/-- The symmetry generators of the right elbow are pastings. -/
theorem isPastingOf_symmetryR :
    IsPastingOf twists (class₂ (gen .symmetryR)) ∧
      IsPastingOf twists (class₂ (gen .symmetryRInv)) :=
  ⟨.of .coevUntwist, .of .coevTwist⟩

/-- The symmetry generators of the left elbow are pastings. -/
theorem isPastingOf_symmetryL :
    IsPastingOf twists (class₂ (gen .symmetryL)) ∧
      IsPastingOf twists (class₂ (gen .symmetryLInv)) :=
  ⟨.of .evUntwist, .of .evTwist⟩

/-- The turned cusps are pastings. -/
theorem isPastingOf_turnedCusp :
    IsPastingOf twists (class₂ turnedCusp) ∧ IsPastingOf twists (class₂ turnedCuspInv) :=
  ⟨isPastingOf_append isPastingOf_cusp.1 (isPastingOf_whiskerLeft (isPastingOf_hcomp
      (isPastingOf_tensor isPastingOf_symmetryL.1 isPastingOf_idCell)
      (isPastingOf_whiskerLeft (isPastingOf_whiskerRight
        (isPastingOf_tensor isPastingOf_idCell isPastingOf_symmetryR.1))))),
    isPastingOf_append (isPastingOf_whiskerLeft (isPastingOf_hcomp
      (isPastingOf_tensor isPastingOf_symmetryL.2 isPastingOf_idCell)
      (isPastingOf_whiskerLeft (isPastingOf_whiskerRight
        (isPastingOf_tensor isPastingOf_idCell isPastingOf_symmetryR.2))))) isPastingOf_cusp.2⟩

end Classes

section Loops

/-- The evaluation has no loops. -/
theorem hasNoLoops_ev : HasNoLoops twists evHom := fun _ hθ => eq_id_of_isPastingOf_ev hθ

/-- The zigzag has no loops. -/
theorem hasNoLoops_zigzagOne : HasNoLoops twists (hom zigzagOne) := by
  obtain ⟨i, -, hi⟩ := exists_isPastingIso_eq isPastingOf_cusp.1
  exact hasNoLoops_point.of_iso hi

variable {A B C x y z : presentation.Free}

/-- Identities before and after keep the lack of loops. -/
theorem hasNoLoops_id_comp_id {q : tensorObj A B ⟶ x} {k : x ⟶ y} {r : y ⟶ z}
    (h : HasNoLoops twists (q ≫ k ≫ r)) :
    HasNoLoops twists ((tensorHom (𝟙 A) (𝟙 B) ≫ ((q ≫ k) ≫ r)) ≫ 𝟙 z) :=
  h.of_iso (i := ρ_ _ ≪≫ whiskerRightIso (tensorId A B) _ ≪≫ λ_ _ ≪≫ α_ q k r)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- Identities after and before keep the lack of loops. -/
theorem hasNoLoops_comp_id_id {q : z ⟶ y} {k : y ⟶ x} {r : x ⟶ tensorObj A B}
    (h : HasNoLoops twists (q ≫ k ≫ r)) :
    HasNoLoops twists (𝟙 z ≫ (((q ≫ k) ≫ r) ≫ tensorHom (𝟙 A) (𝟙 B))) :=
  h.of_iso (i := λ_ _ ≪≫ whiskerLeftIso _ (tensorId A B) ≪≫ ρ_ _ ≪≫ α_ q k r)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- A cancelling rebracketing before keeps the lack of loops. -/
theorem hasNoLoops_assoc_comp {g : tensorObj (tensorObj A B) C ⟶ z}
    (h : HasNoLoops twists g) :
    HasNoLoops twists ((((SymmetricMonoidalBicategoryData.associator A B C).hom ≫
      (tensorHom (𝟙 A) (𝟙 (tensorObj B C)) ≫
        (SymmetricMonoidalBicategoryData.associator A B C).inv)) ≫ g) ≫ 𝟙 z) :=
  h.of_iso (i := ρ_ _ ≪≫ whiskerRightIso (whiskerLeftIso _
      (whiskerRightIso (tensorId A (tensorObj B C)) _ ≪≫ λ_ _) ≪≫
        (SymmetricMonoidalBicategoryData.associator A B C).unit.symm) g ≪≫ λ_ g)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- A cancelling rebracketing after keeps the lack of loops. -/
theorem hasNoLoops_comp_assoc {g : z ⟶ tensorObj (tensorObj A B) C}
    (h : HasNoLoops twists g) :
    HasNoLoops twists (𝟙 z ≫ ((g ≫ (SymmetricMonoidalBicategoryData.associator A B C).hom) ≫
      (tensorHom (𝟙 A) (𝟙 (tensorObj B C)) ≫
        (SymmetricMonoidalBicategoryData.associator A B C).inv))) :=
  h.of_iso (i := λ_ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (tensorId A (tensorObj B C)) _ ≪≫ λ_ _) ≪≫
      α_ g _ _ ≪≫ whiskerLeftIso g (SymmetricMonoidalBicategoryData.associator A B C).unit.symm ≪≫
        ρ_ g)
    ⟨by repeat' constructor, by repeat' constructor⟩

end Loops

variable {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
  {r r' : Paragraph @Generator f g}

set_option maxHeartbeats 1000000 in
-- The values of the paragraphs have to be unfolded.
/-- A relation of the Morse generators and the cusps holds in the presentation. -/
theorem class₂_morseCusp (h : MorseCuspRelation r r') : class₂ r = class₂ r' := by
  cases h with
  | birthSaddle =>
    refine Free.cell_eq fun M _ _ I => ?_
    let c := I.hom Elbow.coev
    let e := I.hom Elbow.ev
    change ((((λ_ c).inv ≫ (I.hom₂ Cell.cup ▷ c ≫ (c ≫ e) ◁ 𝟙 c)) ≫ (α_ c e c).hom) ≫
      (𝟙 c ▷ (e ≫ c) ≫ c ◁ I.hom₂ Cell.saddle)) ≫ (ρ_ c).hom = 𝟙 c
    simpa [ElbowCells.cupSaddle, bicategoricalComp, c, e] using (isReduced_ofModel I).cupSaddle
  | saddleBirth =>
    refine Free.cell_eq fun M _ _ I => ?_
    let c := I.hom Elbow.coev
    let e := I.hom Elbow.ev
    change ((((ρ_ e).inv ≫ (𝟙 e ▷ 𝟙 _ ≫ e ◁ I.hom₂ Cell.cup)) ≫ (α_ e c e).inv) ≫
      (I.hom₂ Cell.saddle ▷ e ≫ 𝟙 _ ◁ 𝟙 e)) ≫ (λ_ e).hom = 𝟙 e
    simpa [ElbowCells.cupSaddleEv, bicategoricalComp, c, e] using (isReduced_ofModel I).cupSaddleEv
  | cosaddleDeath =>
    refine Free.cell_eq fun M _ _ I => ?_
    let c := I.hom Elbow.coev
    let e := I.hom Elbow.ev
    change ((((λ_ e).inv ≫ (I.hom₂ Cell.saddle' ▷ e ≫ (e ≫ c) ◁ 𝟙 e)) ≫ (α_ e c e).hom) ≫
      (𝟙 e ▷ (c ≫ e) ≫ e ◁ I.hom₂ Cell.cap)) ≫ (ρ_ e).hom = 𝟙 e
    simpa [ElbowCells.saddleCapEv, bicategoricalComp, c, e] using (isReduced_ofModel I).saddleCapEv
  | deathCosaddle =>
    refine Free.cell_eq fun M _ _ I => ?_
    let c := I.hom Elbow.coev
    let e := I.hom Elbow.ev
    change ((((ρ_ c).inv ≫ (𝟙 c ▷ 𝟙 _ ≫ c ◁ I.hom₂ Cell.saddle')) ≫ (α_ c e c).inv) ≫
      (I.hom₂ Cell.cap ▷ c ≫ 𝟙 _ ◁ 𝟙 c)) ≫ (λ_ c).hom = 𝟙 c
    simpa [ElbowCells.saddleCap, bicategoricalComp, c, e] using (isReduced_ofModel I).saddleCap
  | cuspCuspInv =>
    exact eq_of_isPastingOf hasNoLoops_point
      (isPastingOf_append isPastingOf_cusp.1 isPastingOf_cusp.2) isPastingOf_idCell
  | cuspInvCusp =>
    exact eq_of_isPastingOf hasNoLoops_zigzagOne
      (isPastingOf_append isPastingOf_cusp.2 isPastingOf_cusp.1) isPastingOf_idCell
  | swallowtailL φ hφ =>
    refine eq_of_isPastingOf ?_ (isPastingOf_append
      (isPastingOf_whiskerLeft (isPastingOf_tensor isPastingOf_cusp.1 isPastingOf_idCell))
      (isPastingOf_append (isPastingOf_coherence hφ)
        (isPastingOf_whiskerLeft
          (isPastingOf_tensor isPastingOf_idCell isPastingOf_turnedCusp.2)))) isPastingOf_idCell
    exact hasNoLoops_ev.of_iso (((isPastingIso_cohIso (P := presentation)
      (Coherence.tensorId ptWord ptWord)).symm.whiskerRight _).trans
        (isPastingIso_cohIso (.idComp _)))
  | swallowtailR φ hφ =>
    refine eq_of_isPastingOf ?_ (isPastingOf_append
      (isPastingOf_whiskerRight (isPastingOf_tensor isPastingOf_idCell isPastingOf_cusp.1))
      (isPastingOf_append (isPastingOf_coherence hφ)
        (isPastingOf_whiskerRight
          (isPastingOf_tensor isPastingOf_turnedCusp.2 isPastingOf_idCell)))) isPastingOf_idCell
    exact hasNoLoops_coev.of_iso (((isPastingIso_cohIso (P := presentation)
      (Coherence.tensorId ptWord ptWord)).symm.whiskerLeft _).trans
        (isPastingIso_cohIso (.compId _)))
  | cuspFlipCup φ ψ hφ hψ =>
    refine HasNoLoops.eq_of_isConjugate (p := twists) ?_ ?_ ?_
    · exact hasNoLoops_comp_id_id hasNoLoops_unfolds.2
    · exact hasNoLoops_comp_assoc hasNoLoops_unfolds.1
    refine (isConjugate_append_of_left (isPastingOf_whiskerLeft isPastingOf_cusp.1) _).trans
      ((isConjugate_append_of_left (isPastingOf_coherence hφ) _).trans ?_)
    refine (isConjugate_whiskerRight _).trans ((IsConjugate.id_whiskerLeft _).trans ?_)
    refine (isConjugate_whiskerRight _).trans ?_
    refine (((isConjugate_tensor_idCell _).1).whiskerLeft _).trans ?_
    refine (IsConjugate.congr_whiskerLeft
      (isPastingIso_cohIso (.compAssoc _ _ _)).symm _).trans ?_
    refine IsConjugate.symm ?_
    refine (isConjugate_append_of_right _ (isPastingOf_append (isPastingOf_coherence hψ)
      (isPastingOf_whiskerLeft isPastingOf_turnedCusp.2))).trans ?_
    refine (isConjugate_whiskerRight _).trans ((IsConjugate.id_whiskerLeft _).trans ?_)
    refine (isConjugate_whiskerRight _).trans ?_
    refine ((isConjugate_whiskerLeft _).whiskerLeft _).trans ?_
    refine ((((isConjugate_tensor_idCell _).2).whiskerRight _).whiskerLeft _).trans ?_
    exact isConjugate_flipCoevRev.symm
  | cuspFlipCap φ ψ hφ hψ =>
    refine HasNoLoops.eq_of_isConjugate (p := twists) ?_ ?_ ?_
    · exact hasNoLoops_id_comp_id hasNoLoops_fold
    · exact hasNoLoops_assoc_comp hasNoLoops_foldLeft
    refine (isConjugate_append_of_left (isPastingOf_whiskerRight isPastingOf_turnedCusp.1) _).trans
      ((isConjugate_append_of_left (isPastingOf_coherence hφ) _).trans ?_)
    refine (isConjugate_whiskerLeft _).trans ((IsConjugate.whiskerRight_id _).trans ?_)
    refine (isConjugate_whiskerLeft _).trans ?_
    refine (((isConjugate_tensor_idCell _).1).whiskerRight _).trans ?_
    refine (IsConjugate.congr_whiskerRight _
      (isPastingIso_cohIso (.compAssoc _ _ _)).symm).trans ?_
    refine IsConjugate.symm ?_
    refine (isConjugate_append_of_right _ (isPastingOf_append (isPastingOf_coherence hψ)
      (isPastingOf_whiskerRight isPastingOf_cusp.2))).trans ?_
    refine (isConjugate_whiskerLeft _).trans ((IsConjugate.whiskerRight_id _).trans ?_)
    refine (isConjugate_whiskerLeft _).trans ?_
    refine ((isConjugate_whiskerRight _).whiskerRight _).trans ?_
    refine (((isConjugate_whiskerLeft _).whiskerLeft _).whiskerRight _).trans ?_
    refine (((((isConjugate_tensor_idCell _).2).whiskerRight _).whiskerLeft
      _).whiskerRight _).trans ?_
    refine (IsConjugate.whisker_assoc _ _ _).trans ?_
    refine ((IsConjugate.whiskerRight_comp _ _ _).whiskerLeft _).trans ?_
    exact isConjugate_flipRev

set_option maxHeartbeats 1000000 in
-- The values of the paragraphs have to be unfolded.
/-- A relation of the symmetry generators holds in the presentation. -/
theorem class₂_symmetry (h : SymmetryRelation r r') : class₂ r = class₂ r' := by
  cases h with
  | symmetryRSymmetryRInv =>
    exact eq_of_isPastingOf hasNoLoops_coev
      (isPastingOf_append isPastingOf_symmetryR.1 isPastingOf_symmetryR.2) isPastingOf_idCell
  | symmetryRInvSymmetryR =>
    refine eq_of_isPastingOf ?_
      (isPastingOf_append isPastingOf_symmetryR.2 isPastingOf_symmetryR.1) isPastingOf_idCell
    obtain ⟨i, -, hi⟩ := exists_isPastingIso_eq isPastingOf_symmetryR.1
    exact hasNoLoops_coev.of_iso hi
  | symmetryLSymmetryLInv =>
    exact eq_of_isPastingOf hasNoLoops_ev
      (isPastingOf_append isPastingOf_symmetryL.1 isPastingOf_symmetryL.2) isPastingOf_idCell
  | symmetryLInvSymmetryL =>
    refine eq_of_isPastingOf ?_
      (isPastingOf_append isPastingOf_symmetryL.2 isPastingOf_symmetryL.1) isPastingOf_idCell
    obtain ⟨i, -, hi⟩ := exists_isPastingIso_eq isPastingOf_symmetryL.1
    exact hasNoLoops_ev.of_iso hi
  | squareR =>
    exact eq_of_isPastingOf hasNoLoops_coev
      (isPastingOf_append isPastingOf_symmetryR.1 (isPastingOf_whiskerLeft isPastingOf_symmetryR.1))
      (isPastingOf_append (isPastingOf_coherence (by exact trivial))
        (isPastingOf_append (isPastingOf_whiskerRight (isPastingOf_coherence (by exact trivial)))
          (isPastingOf_coherence (by exact trivial))))
  | squareL =>
    exact eq_of_isPastingOf hasNoLoops_ev
      (isPastingOf_append isPastingOf_symmetryL.1
        (isPastingOf_whiskerRight isPastingOf_symmetryL.1))
      (isPastingOf_append (isPastingOf_coherence (by exact trivial))
        (isPastingOf_append (isPastingOf_whiskerLeft (isPastingOf_coherence (by exact trivial)))
          (isPastingOf_coherence (by exact trivial))))
  | deathSymmetry =>
    refine Free.cell_eq fun M _ _ I => ?_
    let c := I.hom Elbow.coev
    let e := I.hom Elbow.ev
    let β := braiding (I.obj ()) (I.obj ())
    change (𝟙 c ▷ (β ≫ e) ≫ c ◁ I.hom₂ Cell.evUntwist) ≫ I.hom₂ Cell.cap =
      ((α_ c β e).inv ≫ (I.hom₂ Cell.coevUntwist ▷ e ≫ c ◁ 𝟙 e)) ≫ I.hom₂ Cell.cap
    simpa [c, e, β] using (isReduced_ofModel I).symmetryCap

/-- All translated relations hold in the presentation. -/
theorem class₂_rel (h : FurtherNotions.UnorientedBordism.presentation.rel r r') :
    class₂ r = class₂ r' :=
  h.elim class₂_morseCusp class₂_symmetry

/-- The translated relations hold in every model of the presentation with twists. -/
theorem relationsHold_of_model {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    (I : presentation.Model M) : RelationsHold I.toInterpretation :=
  fun _ _ h => congrArg (Free.evalCell I) (class₂_rel h)

end Canon.Bridge.UnorientedDictionary
