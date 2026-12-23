import Canon.Bridge.Proofs.Bord2.Presentation.Reduced
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Coherence

/-!
# Cusps in the reduced oriented presentation

Pastings of coherence cells and cusps in the bicategory of the reduced oriented presentation are
invertible by such pastings, give the zigzag equations on classes of 1-morphisms, and between
powers of the circle they are shuffles: this uses only the cusp inversions and the swallowtail.

## Main definitions

* `Canon.Bord2.Oriented.Reduced.cusps`: the cusps as a class of generators.

## Main results

* `Canon.Bord2.Oriented.Reduced.exists_isPastingIso_eq`: pastings of cusps are invertible.
* `Canon.Bord2.Oriented.Reduced.isZigzag_classes`.
* `Canon.Bord2.Oriented.Reduced.exists_isShuffle_of_isPastingOf`.
-/

namespace Canon.Bord2.Oriented.Reduced

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

/-- The cusps as a class of generators of the reduced presentation. -/
abbrev cusps : GeneratorClass reducedPresentation := IsCusp

/-- The presentation on the coherence cells and cusps alone. -/
abbrev cuspPresentation : SymmetricMonoidalPresentation.{0} := restrict cusps

/-- The bicategory of sentences and pastings of coherence cells and cusps. -/
abbrev CuspFree : Type := cuspPresentation.Free

/-- The positive point of the reduced presentation. -/
abbrev posPt : reducedPresentation.Free := ⟨plusWord⟩

/-- The negative point of the reduced presentation. -/
abbrev negPt : reducedPresentation.Free := ⟨minusWord⟩

/-- The pair of points of the reduced presentation. -/
abbrev pair : reducedPresentation.Free := ⟨.tensor plusWord minusWord⟩

/-- The evaluation of the reduced presentation. -/
abbrev evHom : pair ⟶ unit := Free.ofHom (P := reducedPresentation) Elbow.ev

/-- The coevaluation of the reduced presentation. -/
abbrev coevHom : (unit : reducedPresentation.Free) ⟶ pair :=
  Free.ofHom (P := reducedPresentation) Elbow.coev

/-- A generator as a 2-morphism of the reduced presentation. -/
abbrev genCell {x y : reducedPresentation.Free} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  Free.ofHom₂ (P := reducedPresentation) η

/-- The circle of the reduced presentation. -/
abbrev circle : (unit : reducedPresentation.Free) ⟶ unit := coevHom ≫ evHom

/-- A cusp has an inverse cusp. -/
theorem exists_isPastingIso_cusp {v w : Word Point} {f g : Sentence Elbow v w} {η : Cell f g}
    (h : IsCusp η) : ∃ i : Iso (C := Free.mk (P := reducedPresentation) v ⟶ Free.mk w) f g,
      i.hom = genCell η ∧ IsPastingIso cusps i := by
  cases h with
  | plusDeath =>
    exact ⟨⟨_, genCell .cuspPlusBirth, reduced_eq .cuspInversionPlus,
      reduced_eq .cuspInversionPlus'⟩, rfl, .of .plusDeath, .of .plusBirth⟩
  | plusBirth =>
    exact ⟨⟨_, genCell .cuspPlusDeath, reduced_eq .cuspInversionPlus',
      reduced_eq .cuspInversionPlus⟩, rfl, .of .plusBirth, .of .plusDeath⟩
  | minusDeath =>
    exact ⟨⟨_, genCell .cuspMinusBirth, reduced_eq .cuspInversionMinus,
      reduced_eq .cuspInversionMinus'⟩, rfl, .of .minusDeath, .of .minusBirth⟩
  | minusBirth =>
    exact ⟨⟨_, genCell .cuspMinusDeath, reduced_eq .cuspInversionMinus',
      reduced_eq .cuspInversionMinus⟩, rfl, .of .minusBirth, .of .minusDeath⟩

/-- Pastings of coherence cells and cusps are invertible by such pastings. -/
theorem exists_isPastingIso_eq {a b : reducedPresentation.Free} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsPastingOf cusps η) : ∃ i : f ≅ g, i.hom = η ∧ IsPastingIso cusps i := by
  induction h with
  | of h => exact exists_isPastingIso_cusp h
  | coh c => exact ⟨cohIso c, rfl, isPastingIso_cohIso c⟩
  | cohInv c => exact ⟨(cohIso c).symm, rfl, (isPastingIso_cohIso c).symm⟩
  | id f => exact ⟨Iso.refl f, rfl, .refl f⟩
  | comp _ _ ihη ihθ =>
    obtain ⟨i, rfl, hi⟩ := ihη
    obtain ⟨j, rfl, hj⟩ := ihθ
    exact ⟨i ≪≫ j, rfl, hi.trans hj⟩
  | whiskerLeft k _ ih =>
    obtain ⟨i, rfl, hi⟩ := ih
    exact ⟨whiskerLeftIso k i, rfl, hi.whiskerLeft k⟩
  | whiskerRight _ k ih =>
    obtain ⟨i, rfl, hi⟩ := ih
    exact ⟨whiskerRightIso i k, rfl, hi.whiskerRight k⟩
  | tensor _ _ ihη ihθ =>
    obtain ⟨i, rfl, hi⟩ := ihη
    obtain ⟨j, rfl, hj⟩ := ihθ
    exact ⟨tensorIso i j, rfl, hi.tensor hj⟩

/-- A pasting before a 2-morphism may be removed up to conjugacy. -/
theorem isConjugate_pasting_comp {a b : reducedPresentation.Free} {f g h : a ⟶ b} {θ : f ⟶ g}
    (hθ : IsPastingOf cusps θ) (η : g ⟶ h) : IsConjugate cusps (θ ≫ η) η := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  exact ⟨i, Iso.refl h, hi, .refl h, by simp⟩

/-- A pasting after a 2-morphism may be removed up to conjugacy. -/
theorem isConjugate_comp_pasting {a b : reducedPresentation.Free} {f g h : a ⟶ b} {θ : g ⟶ h}
    (hθ : IsPastingOf cusps θ) (η : f ⟶ g) : IsConjugate cusps (η ≫ θ) η := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  exact ⟨Iso.refl f, i.symm, .refl f, hi.symm, by simp⟩

section Classes

/-- The zigzag of the positive point, invertible by cusps. -/
def cuspPlusIso : (Sentence.eval (fun x => Free.mk (P := cuspPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagPlus) ≅
      𝟙 (Free.mk (P := cuspPresentation) plusWord) where
  hom := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspPlusDeath, .plusDeath⟩
  inv := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspPlusBirth, .plusBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := reducedPresentation) ReducedRelation.cuspInversionPlus)
  inv_hom_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := reducedPresentation) ReducedRelation.cuspInversionPlus')

/-- The zigzag of the negative point, invertible by cusps. -/
def cuspMinusIso : (Sentence.eval (fun x => Free.mk (P := cuspPresentation) (.of x))
    (fun g => ClassWords.homCast (Sentence.of g)) zigzagMinus) ≅
      𝟙 (Free.mk (P := cuspPresentation) minusWord) where
  hom := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspMinusDeath, .minusDeath⟩
  inv := Free.ofHom₂ (P := cuspPresentation) ⟨Cell.cuspMinusBirth, .minusBirth⟩
  hom_inv_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := reducedPresentation) ReducedRelation.cuspInversionMinus)
  inv_hom_id := Free.cellMk_eq_of_rel (P := cuspPresentation)
    (Free.cellMk_eq_of_rel (P := reducedPresentation) ReducedRelation.cuspInversionMinus')

/-- The letters in the category of classes of the cusp bicategory. -/
abbrev letters : Point → ClassCategory CuspFree :=
  letterClass (Free.universalModel (P := cuspPresentation)).obj

/-- The class of the evaluation. -/
abbrev evClass : MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus) ⟶
    MonoidalCategoryStruct.tensorUnit (ClassCategory CuspFree) :=
  classOf cusps evHom

/-- The class of the coevaluation. -/
abbrev coevClass : MonoidalCategoryStruct.tensorUnit (ClassCategory CuspFree) ⟶
    MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus) :=
  classOf cusps coevHom

/-- The elbows satisfy the zigzag equations on classes. -/
theorem isZigzag_classes : MonoidalElbows.IsZigzag evClass coevClass :=
  isZigzag_cls (B := CuspFree) ⟨cuspPlusIso⟩ ⟨cuspMinusIso⟩

end Classes

section Shuffles

/-- The cusps of the reduced presentation, as an interpretation. -/
abbrev presentedCusps : (restrictComputad cusps).Interpretation reducedPresentation.Free :=
  Free.restrictInterpretation (Free.universalModel (P := reducedPresentation))

/-- The cusp of the positive point in the reduced presentation. -/
def presentedPlusCusp : zigzagFst (evValue presentedCusps)
    (coevValue presentedCusps ≫ braiding (presentedCusps.obj Point.plus)
      (presentedCusps.obj Point.minus)) ≅ 𝟙 (presentedCusps.obj Point.plus) where
  hom := presentedCusps.hom₂ ⟨Cell.cuspPlusDeath, .plusDeath⟩
  inv := presentedCusps.hom₂ ⟨Cell.cuspPlusBirth, .plusBirth⟩
  hom_inv_id := (CellData.isReduced_ofModel (Free.universalModel (P := reducedPresentation))).cuspPlus_hom_inv
  inv_hom_id := (CellData.isReduced_ofModel (Free.universalModel (P := reducedPresentation))).cuspPlus_inv_hom

/-- The cusp of the negative point in the reduced presentation. -/
def presentedMinusCusp : zigzagSnd (evValue presentedCusps)
    (coevValue presentedCusps ≫ braiding (presentedCusps.obj Point.plus)
      (presentedCusps.obj Point.minus)) ≅ 𝟙 (presentedCusps.obj Point.minus) where
  hom := presentedCusps.hom₂ ⟨Cell.cuspMinusDeath, .minusDeath⟩
  inv := presentedCusps.hom₂ ⟨Cell.cuspMinusBirth, .minusBirth⟩
  hom_inv_id := (CellData.isReduced_ofModel (Free.universalModel (P := reducedPresentation))).cuspMinus_hom_inv
  inv_hom_id := (CellData.isReduced_ofModel (Free.universalModel (P := reducedPresentation))).cuspMinus_inv_hom

/-- The presented cusps satisfy the swallowtail. -/
theorem presented_swallowtail :
    (zigzagCoevIso (evValue presentedCusps) (coevValue presentedCusps ≫
          braiding (presentedCusps.obj Point.plus) (presentedCusps.obj Point.minus))).hom ≫
        (coevValue presentedCusps ≫
          braiding (presentedCusps.obj Point.plus) (presentedCusps.obj Point.minus)) ◁
          tensorHom₂ presentedMinusCusp.hom (𝟙 (𝟙 (presentedCusps.obj Point.plus))) =
      (coevValue presentedCusps ≫
          braiding (presentedCusps.obj Point.plus) (presentedCusps.obj Point.minus)) ◁
        tensorHom₂ (𝟙 (𝟙 (presentedCusps.obj Point.minus))) presentedPlusCusp.hom := by
  exact zigzagCoevIso_hom_of_swallowtail _ _
    (CellData.isReduced_ofModel (Free.universalModel (P := reducedPresentation))).swallowtail

/-- Pastings of cusps between powers of the circle are shuffles. -/
theorem exists_isShuffle_of_isPastingOf
    {a b : ℕ} (θ : endoPow circle a ⟶ endoPow circle b) (h : Free.IsPastingOf cusps θ) :
    ∃ (e : a = b) (σ : endoPow circle a ≅ endoPow circle a),
      IsShuffle circle σ ∧ θ = σ.hom ≫ eqToHom (congrArg (endoPow circle) e) := by
  obtain ⟨π, rfl⟩ := h.exists_paragraph
  have hpow : ∀ m : ℕ, endoPow circle m = powSentence (.comp coevSentence evSentence) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  have hnf : ∀ m : ℕ, normalise (P := reducedPresentation) (endoPow circle m) =
      endoPow circle m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  have cast_paragraph : ∀ {f f' g g' : Sentence Elbow .unit .unit} (_ : f = f') (_ : g = g')
      (Q : (restrictComputad cusps).Paragraph f g), ∃ Q' : (restrictComputad cusps).Paragraph f' g',
        HEq (presentedCusps.eval₂ Q') (presentedCusps.eval₂ Q) := by
    intro f f' g g' e e' Q
    subst e e'
    exact ⟨Q, .rfl⟩
  obtain ⟨π', hπ⟩ := cast_paragraph (hpow a) (hpow b) π
  obtain ⟨rfl, σ, hσ, hσπ⟩ := exists_isShuffle_eval₂ (J := presentedCusps)
    (φ' := presentedPlusCusp) (φ := presentedMinusCusp) presented_swallowtail rfl rfl rfl rfl π'
  refine ⟨rfl, σ, hσ, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact eq_of_heq (((Free.eval₂_universalModel_heq (v := .unit) (w := .unit) (includeParagraph π)
    (hnf a) (hnf a)).symm.trans (heq_of_eq (Free.eval₂_includeParagraph
      (Free.universalModel (P := reducedPresentation)) π))).trans (hπ.symm.trans hσπ))

end Shuffles

end Canon.Bord2.Oriented.Reduced
