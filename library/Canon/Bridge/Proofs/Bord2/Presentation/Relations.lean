/-
The relations of the oriented bordism computad in reduced cell data.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Dictionary
import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.CoevFlips
import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Unfolds

/-!
# The relations of the oriented computad hold in coherent cell data

The swallowtails of `Bordism.bordTwoOrientedComputad` compare loops of cusps at elbows, and each
of its cusp flips compares conjugates of the two pieces of a flip between folds or unfolds without
loops, whatever coherence paragraphs join the cusps. So, translated, all its relations hold in the
reduced presentation and in all reduced cell data.

## Main definitions

* `Canon.Bridge.OrientedDictionary.paragraph`: a paragraph read on elbows and cusps.
* `Canon.Bridge.OrientedDictionary.RelationsHold`: the translated relations hold in cell data.

## Main results

* `Canon.Bridge.OrientedDictionary.relationsHold_of_isReduced`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Oriented
open Bordism (BordTwoOrientedGen₁ BordTwoOrientedGen₂ BordTwoOrientedRel)
open Bordism.BordTwoOriented (pt dual cap cup zigzag gen lowerCup upperCup lowerCap upperCap
  lastSlot onLast loop loopRev cosaddleAt saddleRevAt)

/-- A paragraph read on the generators of elbows and cusps. -/
abbrev paragraph {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} (p : Paragraph @BordTwoOrientedGen₂ f g) :
    computad.Paragraph (toSentence point elbow f) (toSentence point elbow g) :=
  toParagraph (G' := computad) point elbow cell p

universe w v u

/-- The translated relations hold in cell data. -/
def RelationsHold {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
    (D : CellData M) : Prop :=
  ∀ {a b : FreeMonoidalCategory (ULift.{1} Bool)} {f g : BinarySentence BordTwoOrientedGen₁ a b}
    (r s : Paragraph @BordTwoOrientedGen₂ f g), BordTwoOrientedRel r s →
      D.interpretation.eval₂ (paragraph r) = D.interpretation.eval₂ (paragraph s)

/-- A binary word as an object of the reduced presentation. -/
abbrev obj (a : FreeMonoidalCategory (ULift.{1} Bool)) : reducedPresentation.Free :=
  ⟨toWord point a⟩

/-- A binary sentence as a 1-morphism of the reduced presentation. -/
abbrev hom {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    (f : BinarySentence BordTwoOrientedGen₁ a b) : obj a ⟶ obj b :=
  toSentence point elbow f

/-- The class of a paragraph in the reduced presentation. -/
abbrev class₂ {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} (p : Paragraph @BordTwoOrientedGen₂ f g) :
    hom f ⟶ hom g :=
  cellMk (P := reducedPresentation) (paragraph p)

section Classes

variable {a b c : FreeMonoidalCategory (ULift.{1} Bool)}
  {f g h : BinarySentence BordTwoOrientedGen₁ a b}

/-- The class of a concatenation is the composite of the classes. -/
theorem class₂_append (q : Paragraph @BordTwoOrientedGen₂ g h)
    (p : Paragraph @BordTwoOrientedGen₂ f g) :
    class₂ (q.append p) = class₂ p ≫ class₂ q :=
  Free.cell_eq fun _ _ _ I =>
    toParagraph_append (P' := reducedPresentation) point elbow cell I.toInterpretation q p

/-- A coherence paragraph is a pasting. -/
theorem isPastingOf_coherence {p : Paragraph @BordTwoOrientedGen₂ f g} (hp : p.IsCoherence) :
    IsPastingOf Reduced.cusps (class₂ p) :=
  isPastingOf_toParagraph (P' := reducedPresentation) point elbow cell Reduced.cusps p hp

/-- An identity paragraph is a pasting. -/
theorem isPastingOf_idCell : IsPastingOf Reduced.cusps
    (class₂ (.idCell f : Paragraph @BordTwoOrientedGen₂ f f)) :=
  isPastingOf_coherence (by exact trivial)

/-- A whiskering of a pasting by a sentence applied after it is a pasting. -/
theorem isPastingOf_whiskerLeft {f : BinarySentence BordTwoOrientedGen₁ b c}
    {g g' : BinarySentence BordTwoOrientedGen₁ a b} {p : Paragraph @BordTwoOrientedGen₂ g g'}
    (hp : IsPastingOf Reduced.cusps (class₂ p)) :
    IsPastingOf Reduced.cusps (class₂ (.whiskerLeft f p)) :=
  (hp.whiskerRight (hom f)).comp (isPastingOf_idCell.whiskerLeft (hom g'))

/-- A whiskering of a pasting by a sentence applied before it is a pasting. -/
theorem isPastingOf_whiskerRight {g g' : BinarySentence BordTwoOrientedGen₁ b c}
    {f : BinarySentence BordTwoOrientedGen₁ a b} {p : Paragraph @BordTwoOrientedGen₂ g g'}
    (hp : IsPastingOf Reduced.cusps (class₂ p)) :
    IsPastingOf Reduced.cusps (class₂ (.whiskerRight p f)) :=
  (isPastingOf_idCell.whiskerRight (hom g)).comp (hp.whiskerLeft (hom f))

/-- A tensor product of pastings is a pasting. -/
theorem isPastingOf_tensor {a' b' : FreeMonoidalCategory (ULift.{1} Bool)}
    {f' g' : BinarySentence BordTwoOrientedGen₁ a' b'} {p : Paragraph @BordTwoOrientedGen₂ f g}
    {q : Paragraph @BordTwoOrientedGen₂ f' g'} (hp : IsPastingOf Reduced.cusps (class₂ p))
    (hq : IsPastingOf Reduced.cusps (class₂ q)) :
    IsPastingOf Reduced.cusps (class₂ (Paragraph.tensor p q)) :=
  hp.tensor hq

/-- A concatenation of pastings is a pasting. -/
theorem isPastingOf_append {q : Paragraph @BordTwoOrientedGen₂ g h}
    {p : Paragraph @BordTwoOrientedGen₂ f g} (hq : IsPastingOf Reduced.cusps (class₂ q))
    (hp : IsPastingOf Reduced.cusps (class₂ p)) : IsPastingOf Reduced.cusps (class₂ (q.append p)) :=
  (class₂_append q p).symm ▸ hp.comp hq

/-- A whiskering by a sentence applied after is conjugate to the whiskering of the class. -/
theorem isConjugate_whiskerLeft {f : BinarySentence BordTwoOrientedGen₁ b c}
    {g g' : BinarySentence BordTwoOrientedGen₁ a b} (p : Paragraph @BordTwoOrientedGen₂ g g') :
    IsConjugate Reduced.cusps (class₂ (.whiskerLeft f p)) (class₂ p ▷ hom f) :=
  Reduced.isConjugate_comp_pasting ((isPastingOf_idCell (f := f)).whiskerLeft (hom g'))
    (class₂ p ▷ hom f)

/-- A whiskering by a sentence applied before is conjugate to the whiskering of the class. -/
theorem isConjugate_whiskerRight {g g' : BinarySentence BordTwoOrientedGen₁ b c}
    {f : BinarySentence BordTwoOrientedGen₁ a b} (p : Paragraph @BordTwoOrientedGen₂ g g') :
    IsConjugate Reduced.cusps (class₂ (.whiskerRight p f)) (hom f ◁ class₂ p) :=
  Reduced.isConjugate_pasting_comp ((isPastingOf_idCell (f := f)).whiskerRight (hom g))
    (hom f ◁ class₂ p)

/-- An identity paragraph is the identity. -/
theorem class₂_idCell : class₂ (.idCell f : Paragraph @BordTwoOrientedGen₂ f f) = 𝟙 (hom f) :=
  Free.cell_eq fun _ _ _ _ => rfl

/-- An identity paragraph is conjugate to the identity. -/
theorem isConjugate_idCell : IsConjugate Reduced.cusps
    (class₂ (.idCell f : Paragraph @BordTwoOrientedGen₂ f f)) (𝟙 (hom f)) :=
  .of_eq class₂_idCell

/-- A tensor product with an identity paragraph is conjugate to the one with the identity. -/
theorem isConjugate_tensor_idCell {a' b' : FreeMonoidalCategory (ULift.{1} Bool)}
    {k : BinarySentence BordTwoOrientedGen₁ a' b'} (p : Paragraph @BordTwoOrientedGen₂ f g) :
    IsConjugate Reduced.cusps (class₂ (Paragraph.tensor p (.idCell k)))
        (tensorHom₂ (class₂ p) (𝟙 (hom k))) ∧
      IsConjugate Reduced.cusps (class₂ (Paragraph.tensor (.idCell k) p))
        (tensorHom₂ (𝟙 (hom k)) (class₂ p)) :=
  ⟨(IsConjugate.refl (class₂ p)).tensor (isConjugate_idCell (f := k)),
    (isConjugate_idCell (f := k)).tensor (IsConjugate.refl (class₂ p))⟩

/-- A pasting after may be removed up to conjugacy. -/
theorem isConjugate_append_of_left {q : Paragraph @BordTwoOrientedGen₂ g h}
    (hq : IsPastingOf Reduced.cusps (class₂ q)) (p : Paragraph @BordTwoOrientedGen₂ f g) :
    IsConjugate Reduced.cusps (class₂ (q.append p)) (class₂ p) :=
  (IsConjugate.of_eq (class₂_append q p)).trans (Reduced.isConjugate_comp_pasting hq _)

/-- A pasting before may be removed up to conjugacy. -/
theorem isConjugate_append_of_right (q : Paragraph @BordTwoOrientedGen₂ g h)
    {p : Paragraph @BordTwoOrientedGen₂ f g} (hp : IsPastingOf Reduced.cusps (class₂ p)) :
    IsConjugate Reduced.cusps (class₂ (q.append p)) (class₂ q) :=
  (IsConjugate.of_eq (class₂_append q p)).trans (Reduced.isConjugate_pasting_comp hp _)

/-- The class of the paragraph of a 2-morphism of the generators is its class. -/
theorem cellMk_out {x y : Gen} {u u' : x ⟶ y} (η : u ⟶ u') :
    cellMk (P := reducedPresentation) (a := ⟨x.word⟩) (b := ⟨y.word⟩) (Quotient.out η) =
      toPresented (R := fun η θ => ReducedRelation η θ) η :=
  congrArg (toPresented (R := fun η θ => ReducedRelation η θ)) (Quotient.out_eq η)

/-- The classes of the cusps. -/
theorem class₂_cusp (s : Bool) :
    class₂ (gen (.cusp s)) = toPresented (R := fun η θ => ReducedRelation η θ) (cusp s).hom ∧
      class₂ (gen (.cuspInv s)) = toPresented (R := fun η θ => ReducedRelation η θ) (cusp s).inv :=
  ⟨cellMk_out _, cellMk_out _⟩

/-- A composite of 2-morphisms of the generators has the composite of their classes. -/
theorem toPresented_comp {x y : Gen} {u u' u'' : x ⟶ y} (η : u ⟶ u') (θ : u' ⟶ u'') :
    toPresented (R := fun η θ => ReducedRelation η θ) (η ≫ θ) =
      toPresented (R := fun η θ => ReducedRelation η θ) η ≫ toPresented θ :=
  Quotient.inductionOn₂ η θ fun _ _ => rfl

/-- The class of a rebracketing is a pasting. -/
theorem isPastingIso_rebracket {u v w x y z : Gen} (f : u ⟶ v) (g : v ⟶ w) (h : w ⟶ x)
    (k : x ⟶ y) (l : y ⟶ z) :
    IsPastingOf Reduced.cusps
        (toPresented (R := fun η θ => ReducedRelation η θ) (rebracket f g h k l).hom) ∧
      IsPastingOf Reduced.cusps
        (toPresented (R := fun η θ => ReducedRelation η θ) (rebracket f g h k l).inv) := by
  constructor <;>
    simp only [rebracket, Iso.trans_hom, Iso.trans_inv, Category.assoc, toPresented_comp]
  · exact (IsPastingOf.cohInv (Coherence.compAssoc _ _ _)).comp
      ((IsPastingOf.cohInv (Coherence.compAssoc _ _ _)).comp (.cohInv (Coherence.compAssoc _ _ _)))
  · exact (IsPastingOf.coh (Coherence.compAssoc _ _ _)).comp
      ((IsPastingOf.coh (Coherence.compAssoc _ _ _)).comp (.coh (Coherence.compAssoc _ _ _)))

/-- The cusps are pastings. -/
theorem isPastingOf_cusp (s : Bool) :
    IsPastingOf Reduced.cusps (class₂ (gen (.cusp s))) ∧
      IsPastingOf Reduced.cusps (class₂ (gen (.cuspInv s))) := by
  rw [(class₂_cusp s).1, (class₂_cusp s).2]
  cases s
  · constructor <;> simp only [cusp, CellPair.congr, CellPair.hom, CellPair.inv]
    · exact (isPastingIso_rebracket _ _ _ _ _).1.comp
        (Reduced.isPastingOf_allCusps.2.2.1.comp (.id _))
    · exact (IsPastingOf.id _).comp
        (Reduced.isPastingOf_allCusps.2.2.2.comp (isPastingIso_rebracket _ _ _ _ _).2)
  · constructor <;> simp only [cusp, CellPair.congr, CellPair.hom, CellPair.inv]
    · exact (isPastingIso_rebracket _ _ _ _ _).1.comp
        (Reduced.isPastingOf_allCusps.1.1.1.comp (.id _))
    · exact (IsPastingOf.id _).comp
        (Reduced.isPastingOf_allCusps.1.1.2.comp (isPastingIso_rebracket _ _ _ _ _).2)

end Classes

section Swallowtails

/-- The two identities beside each other are the identity, by coherence. -/
theorem isPastingIso_idTensor (s : Bool) :
    IsPastingIso Reduced.cusps
      (cohIso (P := reducedPresentation)
        (Coherence.tensorId (toWord point (pt s)) (toWord point (dual s)))).symm :=
  (isPastingIso_cohIso _).symm

/-- A swallowtail holds in the reduced presentation. -/
theorem class₂_swallowtail {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} {r r' : Paragraph @BordTwoOrientedGen₂ f g}
    (h : Bordism.IsOrientedSwallowtailRelation r r') : class₂ r = class₂ r' := by
  cases h with
  | cap s φ hφ =>
    have hl : HasNoLoops Reduced.cusps (hom
        ((cap s).comp ((BinarySentence.id (pt s)).tensor (.id (dual s))))) := by
      have hc : HasNoLoops Reduced.cusps (hom (cap s)) := by
        cases s
        · exact Reduced.hasNoLoops_elbows.2.1
        · exact Reduced.hasNoLoops_elbows.1.1
      exact hc.of_iso (((isPastingIso_idTensor s).whiskerRight _).trans
        (isPastingIso_cohIso (.idComp _)))
    exact (hl _ (isPastingOf_append
      (isPastingOf_whiskerLeft (isPastingOf_tensor (isPastingOf_cusp _).1 isPastingOf_idCell))
      (isPastingOf_append (isPastingOf_coherence hφ)
        (isPastingOf_whiskerLeft
          (isPastingOf_tensor isPastingOf_idCell (isPastingOf_cusp _).2))))).trans
      (hl _ isPastingOf_idCell).symm
  | cup s φ hφ =>
    have hl : HasNoLoops Reduced.cusps (hom
        (((BinarySentence.id (dual s)).tensor (.id (pt s))).comp (cup s))) := by
      have hc : HasNoLoops Reduced.cusps (hom (cup s)) := by
        cases s
        · exact Reduced.hasNoLoops_elbows.1.2
        · exact Reduced.hasNoLoops_elbows.2.2
      exact hc.of_iso (((isPastingIso_cohIso (P := reducedPresentation)
        (Coherence.tensorId (toWord point (dual s)) (toWord point (pt s)))).symm.whiskerLeft
          _).trans (isPastingIso_cohIso (.compId _)))
    exact (hl _ (isPastingOf_append
      (isPastingOf_whiskerRight (isPastingOf_tensor isPastingOf_idCell (isPastingOf_cusp _).1))
      (isPastingOf_append (isPastingOf_coherence hφ)
        (isPastingOf_whiskerRight
          (isPastingOf_tensor (isPastingOf_cusp _).2 isPastingOf_idCell))))).trans
      (hl _ isPastingOf_idCell).symm

end Swallowtails

section Saddles

/-- The saddles at either order of a pair are those of the elbow cells. -/
theorem isConjugate_cosaddleAt :
    IsConjugate Reduced.cusps (class₂ (cosaddleAt false)) Reduced.presentedCells.saddle'.inv ∧
      IsConjugate Reduced.cusps (class₂ (saddleRevAt true))
        Reduced.presentedCells.saddle'.hom := by
  constructor
  · refine IsConjugate.trans ?_ Reduced.isConjugate_saddleTurn.2.symm
    refine (IsConjugate.of_eq (class₂_append _ _)).trans ?_
    refine (IsConjugate.of_eq (congrArg (· ≫ _) (class₂_append _ _))).trans ?_
    refine (IsConjugate.of_eq (Category.assoc _ _ _)).trans ?_
    refine (Reduced.isConjugate_pasting_comp (isPastingOf_coherence (by exact trivial)) _).trans ?_
    refine (Reduced.isConjugate_pasting_comp
      (isPastingOf_whiskerLeft (isPastingOf_coherence (by exact trivial))) _).trans ?_
    refine (isConjugate_whiskerLeft _).trans ?_
    exact ((isConjugate_whiskerRight _).whiskerRight _).trans (IsConjugate.whisker_assoc _ _ _)
  · refine IsConjugate.trans ?_ Reduced.isConjugate_saddleTurn.1.symm
    refine (IsConjugate.of_eq (class₂_append _ _)).trans ?_
    refine (Reduced.isConjugate_comp_pasting (isPastingOf_coherence (by exact trivial)) _).trans ?_
    refine (IsConjugate.of_eq (class₂_append _ _)).trans ?_
    refine (Reduced.isConjugate_comp_pasting
      (isPastingOf_whiskerLeft (isPastingOf_coherence (by exact trivial))) _).trans ?_
    refine (isConjugate_whiskerLeft _).trans ?_
    exact ((isConjugate_whiskerRight _).whiskerRight _).trans (IsConjugate.whisker_assoc _ _ _)

end Saddles

section Flips

variable {A B C x y z : reducedPresentation.Free}

/-- Identities before and after keep the lack of loops. -/
theorem hasNoLoops_id_comp_id {q : tensorObj A B ⟶ x} {k : x ⟶ y} {r : y ⟶ z}
    (h : HasNoLoops Reduced.cusps (q ≫ k ≫ r)) :
    HasNoLoops Reduced.cusps ((tensorHom (𝟙 A) (𝟙 B) ≫ ((q ≫ k) ≫ r)) ≫ 𝟙 z) :=
  h.of_iso (i := ρ_ _ ≪≫ whiskerRightIso (tensorId A B) _ ≪≫ λ_ _ ≪≫ α_ q k r)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- Identities after and before keep the lack of loops. -/
theorem hasNoLoops_comp_id_id {q : z ⟶ y} {k : y ⟶ x} {r : x ⟶ tensorObj A B}
    (h : HasNoLoops Reduced.cusps (q ≫ k ≫ r)) :
    HasNoLoops Reduced.cusps (𝟙 z ≫ (((q ≫ k) ≫ r) ≫ tensorHom (𝟙 A) (𝟙 B))) :=
  h.of_iso (i := λ_ _ ≪≫ whiskerLeftIso _ (tensorId A B) ≪≫ ρ_ _ ≪≫ α_ q k r)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- A cancelling rebracketing before keeps the lack of loops. -/
theorem hasNoLoops_assoc_comp {g : tensorObj (tensorObj A B) C ⟶ z}
    (h : HasNoLoops Reduced.cusps g) :
    HasNoLoops Reduced.cusps ((((SymmetricMonoidalBicategoryData.associator A B C).hom ≫
      (tensorHom (𝟙 A) (𝟙 (tensorObj B C)) ≫
        (SymmetricMonoidalBicategoryData.associator A B C).inv)) ≫ g) ≫ 𝟙 z) :=
  h.of_iso (i := ρ_ _ ≪≫ whiskerRightIso (whiskerLeftIso _
      (whiskerRightIso (tensorId A (tensorObj B C)) _ ≪≫ λ_ _) ≪≫
        (SymmetricMonoidalBicategoryData.associator A B C).unit.symm) g ≪≫ λ_ g)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- A cancelling rebracketing after keeps the lack of loops. -/
theorem hasNoLoops_comp_assoc {g : z ⟶ tensorObj (tensorObj A B) C}
    (h : HasNoLoops Reduced.cusps g) :
    HasNoLoops Reduced.cusps (𝟙 z ≫ ((g ≫ (SymmetricMonoidalBicategoryData.associator A B C).hom) ≫
      (tensorHom (𝟙 A) (𝟙 (tensorObj B C)) ≫
        (SymmetricMonoidalBicategoryData.associator A B C).inv))) :=
  h.of_iso (i := λ_ _ ≪≫ whiskerLeftIso _ (whiskerRightIso (tensorId A (tensorObj B C)) _ ≪≫ λ_ _) ≪≫
      α_ g _ _ ≪≫ whiskerLeftIso g (SymmetricMonoidalBicategoryData.associator A B C).unit.symm ≪≫
        ρ_ g)
    ⟨by repeat' constructor, by repeat' constructor⟩

/-- A cusp flip holds in the reduced presentation. -/
theorem class₂_cuspFlip {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} {r r' : Paragraph @BordTwoOrientedGen₂ f g}
    (h : Bordism.IsOrientedCuspFlipRelation r r') : class₂ r = class₂ r' := by
  cases h with
  | cap s φ ψ hφ hψ =>
    refine HasNoLoops.eq_of_isConjugate (p := Reduced.cusps) ?_ ?_ ?_
    · cases s
      · exact hasNoLoops_id_comp_id Reduced.hasNoLoops_folds.2.2
      · exact hasNoLoops_id_comp_id Reduced.hasNoLoops_folds.1.2
    · cases s
      · exact hasNoLoops_assoc_comp Reduced.hasNoLoops_folds.2.1
      · exact hasNoLoops_assoc_comp Reduced.hasNoLoops_folds.1.1
    refine (isConjugate_append_of_left (isPastingOf_whiskerRight (isPastingOf_cusp s).1) _).trans
      ((isConjugate_append_of_left (isPastingOf_coherence hφ) _).trans ?_)
    refine (isConjugate_whiskerLeft _).trans ((IsConjugate.whiskerRight_id _).trans ?_)
    refine (isConjugate_whiskerLeft _).trans ?_
    refine (((isConjugate_tensor_idCell _).1).whiskerRight _).trans ?_
    refine (IsConjugate.congr_whiskerRight _
      (isPastingIso_cohIso (.compAssoc _ _ _)).symm).trans ?_
    refine IsConjugate.symm ?_
    refine (isConjugate_append_of_right _ (isPastingOf_append (isPastingOf_coherence hψ)
      (isPastingOf_whiskerRight (isPastingOf_cusp s).2))).trans ?_
    refine (isConjugate_whiskerLeft _).trans ((IsConjugate.whiskerRight_id _).trans ?_)
    refine (isConjugate_whiskerLeft _).trans ?_
    refine ((isConjugate_whiskerRight _).whiskerRight _).trans ?_
    refine (((isConjugate_whiskerLeft _).whiskerLeft _).whiskerRight _).trans ?_
    refine (((((isConjugate_tensor_idCell _).2).whiskerRight _).whiskerLeft
      _).whiskerRight _).trans ?_
    refine (IsConjugate.whisker_assoc _ _ _).trans ?_
    refine ((IsConjugate.whiskerRight_comp _ _ _).whiskerLeft _).trans ?_
    cases s
    · refine Reduced.isConjugate_flipRev_neg.trans ?_
      exact ((isConjugate_cosaddleAt.1).symm.tensor (IsConjugate.refl _)).whiskerRight _
    · exact ((((IsConjugate.refl _).tensor isConjugate_cosaddleAt.2).whiskerRight _).whiskerLeft
        _).trans Reduced.isConjugate_flipRev_pos
  | cup s φ ψ hφ hψ =>
    refine HasNoLoops.eq_of_isConjugate (p := Reduced.cusps) ?_ ?_ ?_
    · cases s
      · exact hasNoLoops_comp_id_id Reduced.hasNoLoops_unfolds.2.2
      · exact hasNoLoops_comp_id_id Reduced.hasNoLoops_unfolds.1.2
    · cases s
      · exact hasNoLoops_comp_assoc Reduced.hasNoLoops_unfolds.2.1
      · exact hasNoLoops_comp_assoc Reduced.hasNoLoops_unfolds.1.1
    refine (isConjugate_append_of_left (isPastingOf_whiskerLeft (isPastingOf_cusp s).1) _).trans
      ((isConjugate_append_of_left (isPastingOf_coherence hφ) _).trans ?_)
    refine (isConjugate_whiskerRight _).trans ((IsConjugate.id_whiskerLeft _).trans ?_)
    refine (isConjugate_whiskerRight _).trans ?_
    refine (((isConjugate_tensor_idCell _).1).whiskerLeft _).trans ?_
    refine (IsConjugate.congr_whiskerLeft
      (isPastingIso_cohIso (.compAssoc _ _ _)).symm _).trans ?_
    refine IsConjugate.symm ?_
    refine (isConjugate_append_of_right _ (isPastingOf_append (isPastingOf_coherence hψ)
      (isPastingOf_whiskerLeft (isPastingOf_cusp s).2))).trans ?_
    refine (isConjugate_whiskerRight _).trans ((IsConjugate.id_whiskerLeft _).trans ?_)
    refine (isConjugate_whiskerRight _).trans ?_
    refine ((isConjugate_whiskerLeft _).whiskerLeft _).trans ?_
    refine ((((isConjugate_tensor_idCell _).2).whiskerRight _).whiskerLeft
      _).trans ?_
    cases s
    · refine Reduced.isConjugate_flipCoevRev_neg.symm.trans ?_
      exact ((isConjugate_cosaddleAt.1).symm.tensor (IsConjugate.refl _)).whiskerLeft _
    · exact ((((IsConjugate.refl _).tensor isConjugate_cosaddleAt.2).whiskerRight _).whiskerLeft
        _).trans Reduced.isConjugate_flipCoevRev_pos.symm

end Flips

section Inversions

/-- Two 2-morphisms of the generators inverse in the reduced presentation. -/
def AreInverse {x y : Gen} {u u' : x ⟶ y} (p : CellPair u u') : Prop :=
  toPresented (R := fun η θ => ReducedRelation η θ) p.hom ≫ toPresented p.inv = 𝟙 _ ∧
    toPresented (R := fun η θ => ReducedRelation η θ) p.inv ≫ toPresented p.hom = 𝟙 _

/-- Moving the boundary along isomorphisms keeps a pair inverse. -/
theorem AreInverse.congr {x y : Gen} {u u' v : x ⟶ y} {p : CellPair u u'} (h : AreInverse p)
    (i : v ≅ u) : AreInverse (p.congr i (Iso.refl u')) := by
  simp only [AreInverse, CellPair.hom, CellPair.inv, Iso.refl_hom, Iso.refl_inv,
    Category.comp_id, Category.id_comp, toPresented_comp] at h ⊢
  have hi : ∀ {w w' : x ⟶ y} (j : w ≅ w'),
      toPresented (R := fun η θ => ReducedRelation η θ) j.hom ≫ toPresented j.inv = 𝟙 _ :=
    fun j => (toPresented_comp _ _).symm.trans ((congrArg toPresented j.hom_inv_id).trans rfl)
  refine ⟨?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (toPresented i.hom ≫ ·) ?_).trans (hi i))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.1).trans (Category.id_comp _))
  · refine (Category.assoc _ _ _).trans ((congrArg (toPresented p.2 ≫ ·) ?_).trans h.2)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hi i.symm)).trans (Category.id_comp _))

/-- The cusps at either point are inverse. -/
theorem areInverse_cusp : ∀ s : Bool, AreInverse (cusp s)
  | true => AreInverse.congr ⟨(toPresented_comp _ _).symm.trans (reduced_eq .cuspInversionPlus),
      (toPresented_comp _ _).symm.trans (reduced_eq .cuspInversionPlus')⟩ _
  | false => AreInverse.congr (AreInverse.congr
      ⟨(toPresented_comp _ _).symm.trans (reduced_eq .cuspInversionMinus),
      (toPresented_comp _ _).symm.trans (reduced_eq .cuspInversionMinus')⟩ _) _

/-- A cusp inversion holds in the reduced presentation. -/
theorem class₂_inversion {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} {r r' : Paragraph @BordTwoOrientedGen₂ f g}
    (h : Bordism.IsOrientedCuspInversionRelation r r') : class₂ r = class₂ r' := by
  cases h with
  | cuspInv s =>
    refine (class₂_append _ _).trans ?_
    rw [(class₂_cusp s).1, (class₂_cusp s).2]
    exact (areInverse_cusp s).2.trans class₂_idCell.symm
  | invCusp s =>
    refine (class₂_append _ _).trans ?_
    rw [(class₂_cusp s).1, (class₂_cusp s).2]
    exact (areInverse_cusp s).1.trans class₂_idCell.symm

end Inversions

section Morse

/-- A Morse relation holds in the reduced presentation. -/
theorem class₂_morse {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} {r r' : Paragraph @BordTwoOrientedGen₂ f g}
    (h : Bordism.IsOrientedMorseRelation r r') : class₂ r = class₂ r' := by
  refine Free.cell_eq fun M _ _ I => ?_
  have hD := CellData.isReduced_ofModel I
  let c := I.hom Elbow.coev
  let e := I.hom Elbow.ev
  cases h with
  | birthSaddle =>
    change ((((λ_ c).inv ≫ (I.hom₂ Cell.circleBirth ▷ c ≫ (c ≫ e) ◁ 𝟙 c)) ≫ (α_ c e c).hom) ≫
      (𝟙 c ▷ (e ≫ c) ≫ c ◁ I.hom₂ Cell.saddle)) ≫ (ρ_ c).hom = 𝟙 c
    simpa [ElbowCells.cupSaddle, bicategoricalComp, c, e] using hD.cupSaddle
  | saddleBirth =>
    change ((((ρ_ e).inv ≫ (𝟙 e ▷ 𝟙 _ ≫ e ◁ I.hom₂ Cell.circleBirth)) ≫ (α_ e c e).inv) ≫
      (I.hom₂ Cell.saddle ▷ e ≫ 𝟙 _ ◁ 𝟙 e)) ≫ (λ_ e).hom = 𝟙 e
    simpa [ElbowCells.cupSaddleEv, bicategoricalComp, c, e] using hD.cupSaddleEv
  | cosaddleDeath =>
    change ((((λ_ e).inv ≫ (I.hom₂ Cell.saddle' ▷ e ≫ (e ≫ c) ◁ 𝟙 e)) ≫ (α_ e c e).hom) ≫
      (𝟙 e ▷ (c ≫ e) ≫ e ◁ I.hom₂ Cell.circleDeath)) ≫ (ρ_ e).hom = 𝟙 e
    simpa [ElbowCells.saddleCapEv, bicategoricalComp, c, e] using hD.saddleCapEv
  | deathCosaddle =>
    change ((((ρ_ c).inv ≫ (𝟙 c ▷ 𝟙 _ ≫ c ◁ I.hom₂ Cell.saddle')) ≫ (α_ c e c).inv) ≫
      (I.hom₂ Cell.circleDeath ▷ c ≫ 𝟙 _ ◁ 𝟙 c)) ≫ (λ_ c).hom = 𝟙 c
    simpa [ElbowCells.saddleCap, bicategoricalComp, c, e] using hD.saddleCap

end Morse

/-- All the translated relations hold in the reduced presentation. -/
theorem class₂_rel {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} {r r' : Paragraph @BordTwoOrientedGen₂ f g}
    (h : BordTwoOrientedRel r r') : class₂ r = class₂ r' := by
  rcases h with h | h | h | h
  exacts [class₂_morse h, class₂_swallowtail h, class₂_cuspFlip h, class₂_inversion h]

/-- The translated relations hold in reduced cell data. -/
theorem relationsHold_of_isReduced {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    {D : CellData M} (hD : D.IsReduced) : RelationsHold D := fun r s h =>
  hD.evalCell_eq (x := ⟨_⟩) (y := ⟨_⟩) (η := Quotient.mk _ (paragraph r))
    (θ := Quotient.mk _ (paragraph s)) (class₂_rel h)

end Canon.Bridge.OrientedDictionary
