import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Loops
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# All cusp flips from one at each point

Exchanging the outer two of three alternating strands turns the piece of a saddle on one pair into
the piece of the turned saddle on the other pair. So the reversed cusp flip at a point gives the
cusp flip up to conjugation by cusps and coherence cells, and, the two folds having no loops, the
equation itself. Hence reduced cell data are coherent.

## Main results

* `Canon.Bord2.Oriented.CellData.IsReduced.isCoherent`.
-/

noncomputable section

namespace Canon.Bord2.Oriented.Reduced

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

section Exchanges

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] (A B : C)

/-- The exchange of the outer two of three alternating factors. -/
abbrev alternateExchange : (A ⊗ B) ⊗ A ⟶ (A ⊗ B) ⊗ A :=
  ((α_ A B A).hom ≫ (β_ A (B ⊗ A)).hom) ≫ (β_ B A).hom ▷ A

/-- The exchange of the outer factors as a rotation after an exchange. -/
theorem alternateExchange_eq : alternateExchange A B =
    (β_ A B).hom ▷ A ≫ (β_ (B ⊗ A) A).hom ≫ (α_ A B A).inv := by
  rw [alternateExchange, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  simp

/-- Exchanging the outer factors twice is the identity. -/
theorem alternateExchange_twice :
    alternateExchange A B ≫ alternateExchange A B = 𝟙 ((A ⊗ B) ⊗ A) := by
  nth_rewrite 2 [alternateExchange_eq]
  simp only [alternateExchange, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight,
    Category.id_comp, SymmetricCategory.symmetry_assoc, Iso.hom_inv_id]

variable {A B}

/-- The pairing of the first two factors behind a rotation is the turned pairing of the last two
behind an exchange. -/
theorem rotated_fold {e : A ⊗ B ⟶ 𝟙_ C} {e' : B ⊗ A ⟶ 𝟙_ C} (h : (β_ B A).hom ≫ e = e') :
    (β_ (B ⊗ A) A).hom ≫ (α_ A B A).inv ≫ e ▷ A ≫ (λ_ A).hom =
      (β_ B A).hom ▷ A ≫ (α_ A B A).hom ≫ A ◁ e' ≫ (ρ_ A).hom := by
  subst h
  have h' : e ▷ A ≫ (λ_ A).hom = (β_ (A ⊗ B) A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc]
    simp [braiding_tensorUnit_left]
  have hex : (β_ (B ⊗ A) A).hom ≫ (α_ A B A).inv ≫ (β_ (A ⊗ B) A).hom =
      (β_ B A).hom ▷ A ≫ (α_ A B A).hom ≫ A ◁ (β_ B A).hom := by
    have h₁ : (α_ A B A).inv ≫ (β_ (A ⊗ B) A).hom =
        A ◁ (β_ B A).hom ≫ (α_ A A B).inv ≫ (β_ A A).hom ▷ B ≫ (α_ A A B).hom := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp
    rw [h₁, ← BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_tensor_left_hom]
    simp [← MonoidalCategory.comp_whiskerRight_assoc, SymmetricCategory.symmetry]
  rw [h', reassoc_of% hex, MonoidalCategory.whiskerLeft_comp_assoc]

/-- The exchanged pairing of the first two factors is the turned pairing of the last two. -/
theorem exchanged_fold {e : A ⊗ B ⟶ 𝟙_ C} {e' : B ⊗ A ⟶ 𝟙_ C} (h : (β_ B A).hom ≫ e = e') :
    alternateExchange A B ≫ e ▷ A ≫ (λ_ A).hom =
      (α_ A B A).hom ≫ A ◁ e' ≫ (ρ_ A).hom := by
  rw [alternateExchange_eq, Category.assoc, Category.assoc, rotated_fold h,
    ← MonoidalCategory.comp_whiskerRight_assoc, SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

end Exchanges

section Pieces

variable {a b : reducedPresentation.Free}

/-- A 2-morphism into a pair beside a point, folded on the right. -/
abbrev rightPiece {x : reducedPresentation.Free} (e' : tensorObj b a ⟶ unit)
    {u v : x ⟶ tensorObj a b} (η : u ⟶ v) :
    tensorHom u (𝟙 a) ≫ ElbowCells.foldRight e' ⟶ tensorHom v (𝟙 a) ≫ ElbowCells.foldRight e' :=
  tensorHom₂ η (𝟙 (𝟙 a)) ▷ ElbowCells.foldRight e'

/-- A 2-morphism of a pair behind a point, folded on the left. -/
abbrev leftPiece (e : tensorObj a b ⟶ unit) {u v : tensorObj b a ⟶ tensorObj b a} (η : u ⟶ v) :=
  (SymmetricMonoidalBicategoryData.associator a b a).hom ◁
    (tensorHom₂ (𝟙 (𝟙 a)) η ▷
      ((SymmetricMonoidalBicategoryData.associator a b a).inv ≫ ElbowCells.foldLeft e))

/-- A 2-morphism of a pair turned on both sides. -/
abbrev turned {u v : tensorObj b a ⟶ tensorObj b a} (η : u ⟶ v) :=
  braiding a b ◁ (η ▷ braiding b a)

/-- The outer two of three alternating points are exchanged. -/
abbrev outerExchange (a b : reducedPresentation.Free) :
    tensorObj (tensorObj a b) a ⟶ tensorObj (tensorObj a b) a :=
  ((SymmetricMonoidalBicategoryData.associator a b a).hom ≫ braiding a (tensorObj b a)) ≫
    tensorHom (braiding b a) (𝟙 a)

/-- A 2-morphism is conjugate to itself turned twice on the left. -/
theorem isConjugate_turn_left {x : reducedPresentation.Free} {u v : tensorObj b a ⟶ x}
    (η : u ⟶ v) : IsConjugate cusps η (braiding b a ◁ (braiding a b ◁ η)) :=
  (IsConjugate.id_whiskerLeft η).symm.trans
    ((IsConjugate.congr_whiskerLeft (isPastingIso_cohIso (.syllepsis b.word a.word)) η).trans
      (IsConjugate.comp_whiskerLeft _ _ _))

/-- Turning twice gives a conjugate. -/
theorem isConjugate_turned_turned {u v : tensorObj b a ⟶ tensorObj b a} (η : u ⟶ v) :
    IsConjugate cusps (turned (turned η)) η :=
  (((IsConjugate.whisker_assoc _ _ _).trans
      (((IsConjugate.whiskerRight_comp η _ _).trans
        ((IsConjugate.congr_whiskerRight η
          (isPastingIso_cohIso (.syllepsis b.word a.word)).symm).trans
            (IsConjugate.whiskerRight_id η))).whiskerLeft _)).whiskerLeft _).trans
    (isConjugate_turn_left η).symm

/-- Exchanging the outer points turns a left piece into a right piece of the turned 2-morphism. -/
theorem isConjugate_leftPiece {e : tensorObj a b ⟶ unit} {e' : tensorObj b a ⟶ unit}
    (he : classOf cusps (braiding b a ≫ e) = classOf cusps e')
    {u v : tensorObj b a ⟶ tensorObj b a} (η : u ⟶ v) :
    IsConjugate cusps (leftPiece e η) (outerExchange a b ◁ rightPiece e' (turned η)) := by
  let α := SymmetricMonoidalBicategoryData.associator a b a
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls
    (f := braiding (tensorObj b a) a ≫ α.inv ≫ ElbowCells.foldLeft e)
    (g := tensorHom (braiding b a) (𝟙 a) ≫ ElbowCells.foldRight e')
    (rotated_fold (C := ClassCategory CuspFree) (A := ⟨Free.mk a.word⟩) (B := ⟨Free.mk b.word⟩)
      (e := classOf cusps e) he)
  have h₁ : IsConjugate cusps (leftPiece e η)
      ((α.hom ≫ braiding a (tensorObj b a)) ◁ rightPiece e' (η ▷ braiding b a)) :=
    ((((IsConjugate.id_tensor (𝟙 a) η).whiskerRight _).trans
      ((IsConjugate.whiskerRight_comp _ _ _).trans
        ((IsConjugate.whisker_assoc _ _ _).trans
          (((IsConjugate.congr_whiskerRight _ hi).trans
            ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
              ((IsConjugate.tensor_whiskerRight η _ a).symm.whiskerRight _))).whiskerLeft
            _)))).whiskerLeft _).trans (IsConjugate.comp_whiskerLeft _ _ _).symm
  have h₂ : ∀ {x y : tensorObj a b ⟶ tensorObj a b} (θ : x ⟶ y),
      IsConjugate cusps (rightPiece e' (braiding b a ◁ θ))
        (tensorHom (braiding b a) (𝟙 a) ◁ rightPiece e' θ) :=
    fun θ => ((IsConjugate.tensor_whiskerLeft _ θ a).whiskerRight _).trans
      (IsConjugate.whisker_assoc _ _ _)
  exact h₁.trans ((((((isConjugate_turn_left (η ▷ braiding b a)).tensor
    (IsConjugate.refl _)).whiskerRight _).trans (h₂ _)).whiskerLeft _).trans
      (IsConjugate.comp_whiskerLeft _ _ _).symm)

/-- The flip from the reversed flip, up to conjugation. -/
theorem isConjugate_flip {e : tensorObj a b ⟶ unit} {e' : tensorObj b a ⟶ unit}
    (he : classOf cusps (braiding b a ≫ e) = classOf cusps e')
    {u v : tensorObj a b ⟶ tensorObj a b} {u' v' : tensorObj b a ⟶ tensorObj b a}
    {s : u ⟶ v} {si : v ⟶ u} {t : u' ⟶ v'} {ti : v' ⟶ u'}
    (hs : IsConjugate cusps (turned t) s) (hsi : IsConjugate cusps (turned ti) si)
    (h : IsConjugate cusps (leftPiece e t) (rightPiece e' si)) :
    IsConjugate cusps (rightPiece e' s) (leftPiece e ti) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := outerExchange a b ≫ outerExchange a b) (g := 𝟙 _)
    (alternateExchange_twice (C := ClassCategory CuspFree) ⟨Free.mk a.word⟩ ⟨Free.mk b.word⟩)
  have piece : ∀ {x y x' y' : tensorObj a b ⟶ tensorObj a b} {η : x ⟶ y} {η' : x' ⟶ y'},
      IsConjugate cusps η η' → IsConjugate cusps (rightPiece e' η) (rightPiece e' η') :=
    fun hη => (hη.tensor (IsConjugate.refl _)).whiskerRight _
  have a₁ : IsConjugate cusps (outerExchange a b ◁ rightPiece e' s) (rightPiece e' si) :=
    (((piece hs).symm.whiskerLeft _).trans (isConjugate_leftPiece he t).symm).trans h
  exact ((IsConjugate.id_whiskerLeft _).symm.trans
    ((IsConjugate.congr_whiskerLeft hi.symm _).trans (IsConjugate.comp_whiskerLeft _ _ _))).trans
    ((a₁.whiskerLeft _).trans
      (((piece hsi).symm.whiskerLeft _).trans (isConjugate_leftPiece he ti).symm))

end Pieces

section Saddles

/-- The saddles of the negative order are those of the positive one, turned. -/
theorem isConjugate_saddleTurn :
    IsConjugate cusps presentedCells.saddle'.hom (turned (b := posPt) (a := negPt)
        presentedCells.saddle.hom) ∧
      IsConjugate cusps presentedCells.saddle'.inv (turned (b := posPt) (a := negPt)
        presentedCells.saddle.inv) := by
  simp only [CellPair.hom, CellPair.inv, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.comp_id,
    Category.id_comp]
  constructor
  · refine (isConjugate_pasting_comp (by repeat' constructor) _).trans ?_
    exact isConjugate_comp_pasting (by repeat' constructor) _
  · iterate 2 refine (isConjugate_pasting_comp (by repeat' constructor) _).trans ?_
    exact isConjugate_comp_pasting (by repeat' constructor) _

/-- The saddles turned are those of the other order. -/
theorem isConjugate_turned_saddle' :
    IsConjugate cusps (turned (b := negPt) (a := posPt) presentedCells.saddle'.hom)
        presentedCells.saddle.hom ∧
      IsConjugate cusps (turned (b := negPt) (a := posPt) presentedCells.saddle'.inv)
        presentedCells.saddle.inv :=
  ⟨((isConjugate_saddleTurn.1.whiskerRight _).whiskerLeft _).trans (isConjugate_turned_turned _),
    ((isConjugate_saddleTurn.2.whiskerRight _).whiskerLeft _).trans (isConjugate_turned_turned _)⟩

end Saddles

section FlipRev

/-- By the reversed flip at the positive point the left piece of the separating turned saddle is
the right piece of the joining saddle. -/
theorem isConjugate_flipRev_pos :
    IsConjugate cusps (leftPiece (a := posPt) (b := negPt) evHom presentedCells.saddle'.hom)
      (rightPiece (a := posPt) (b := negPt) (braiding negPt posPt ≫ evHom)
        presentedCells.saddle.inv) := by
  have h : IsConjugate cusps presentedCells.flipCuspSaddleRev presentedCells.flipSaddleCuspRev :=
    .of_eq (reduced_eq .flipRev)
  simp only [ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 14 replace h := (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.1.1.2
      | constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by repeat' constructor) _).symm.trans h
  iterate 2 replace h := h.trans (isConjugate_pasting_comp (by repeat' constructor) _)
  exact h.trans (isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.1.2.1
      | constructor) _)

/-- By the reversed flip at the negative point the left piece of the separating saddle is the
right piece of the joining turned saddle. -/
theorem isConjugate_flipRev_neg :
    IsConjugate cusps (leftPiece (a := negPt) (b := posPt) (braiding negPt posPt ≫ evHom)
        presentedCells.saddle.hom)
      (rightPiece (a := negPt) (b := posPt) evHom presentedCells.saddle'.inv) := by
  have h : IsConjugate cusps presentedCells.turn.flipCuspSaddleRev
      presentedCells.turn.flipSaddleCuspRev :=
    .of_eq (reduced_eq .flipTurnedRev)
  simp only [ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom,
    tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 14 replace h := (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.2.2.2
      | constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by repeat' constructor) _).symm.trans h
  iterate 2 replace h := h.trans (isConjugate_pasting_comp (by repeat' constructor) _)
  exact h.trans (isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.2.1.1
      | constructor) _)

end FlipRev

section Flips

/-- The turned evaluation of the positive order is the evaluation. -/
theorem classOf_braiding_ev :
    classOf cusps (braiding posPt negPt ≫ braiding negPt posPt ≫ evHom) = classOf cusps evHom := by
  change (BraidedCategory.braiding (letters .plus) (letters .minus)).hom ≫
    (BraidedCategory.braiding (letters .minus) (letters .plus)).hom ≫ evClass = evClass
  rw [SymmetricCategory.symmetry_assoc]

/-- The folds at either point have no loops. -/
theorem hasNoLoops_folds :
    (HasNoLoops cusps (ElbowCells.foldLeft (a := posPt) (b := negPt) evHom) ∧
      HasNoLoops cusps
        (ElbowCells.foldRight (a := posPt) (b := negPt) (braiding negPt posPt ≫ evHom))) ∧
    HasNoLoops cusps
        (ElbowCells.foldLeft (a := negPt) (b := posPt) (braiding negPt posPt ≫ evHom)) ∧
      HasNoLoops cusps (ElbowCells.foldRight (a := negPt) (b := posPt) evHom) := by
  refine ⟨⟨hasNoLoops_foldLeft_pos, ?_⟩, ?_, hasNoLoops_foldRight_neg⟩
  · obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := cusps)
      (f := outerExchange posPt negPt ≫ outerExchange posPt negPt) (g := 𝟙 _)
      (alternateExchange_twice (C := ClassCategory CuspFree) (letters .plus) (letters .minus))
    exact HasNoLoops.of_cls (hasNoLoops_foldLeft_pos.comp_left j hj)
      (exchanged_fold (C := ClassCategory CuspFree) (A := letters .plus) (B := letters .minus)
        (e := evClass) rfl).symm
  · obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := cusps)
      (f := outerExchange negPt posPt ≫ outerExchange negPt posPt) (g := 𝟙 _)
      (alternateExchange_twice (C := ClassCategory CuspFree) (letters .minus) (letters .plus))
    refine HasNoLoops.of_cls (hasNoLoops_foldRight_neg.comp_left j hj) ?_
    have h := congrArg (alternateExchange (letters .minus) (letters .plus) ≫ ·)
      (exchanged_fold (C := ClassCategory CuspFree) (A := letters .minus) (B := letters .plus)
        (e := classOf cusps (braiding negPt posPt ≫ evHom)) classOf_braiding_ev)
    rw [← Category.assoc, alternateExchange_twice, Category.id_comp] at h
    exact h

/-- The cusp flip at the positive point holds in the reduced presentation. -/
theorem presentedCells_flip : presentedCells.flipCuspSaddle = presentedCells.flipSaddleCusp := by
  refine HasNoLoops.eq_of_isConjugate hasNoLoops_folds.1.1 hasNoLoops_folds.1.2 ?_
  have h := isConjugate_flip (a := posPt) (b := negPt) (e := evHom)
    (e' := braiding negPt posPt ≫ evHom) rfl isConjugate_turned_saddle'.1
    isConjugate_turned_saddle'.2 isConjugate_flipRev_pos
  simp only [ElbowCells.flipCuspSaddle, ElbowCells.flipSaddleCusp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  iterate 11 refine (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.1.2.2
      | constructor) _).trans ?_
  refine (isConjugate_comp_pasting (by repeat' constructor) _).trans (h.trans ?_)
  refine IsConjugate.symm ?_
  iterate 6 refine (isConjugate_pasting_comp (by repeat' constructor) _).trans ?_
  exact isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.1.1.1
      | constructor) _

/-- The cusp flip at the negative point holds in the reduced presentation. -/
theorem presentedCells_flipTurned :
    presentedCells.turn.flipCuspSaddle = presentedCells.turn.flipSaddleCusp := by
  refine HasNoLoops.eq_of_isConjugate hasNoLoops_folds.2.1 hasNoLoops_folds.2.2 ?_
  have h := isConjugate_flip (a := negPt) (b := posPt) (e := braiding negPt posPt ≫ evHom)
    (e' := evHom) classOf_braiding_ev isConjugate_saddleTurn.1.symm
    isConjugate_saddleTurn.2.symm isConjugate_flipRev_neg
  simp only [ElbowCells.flipCuspSaddle, ElbowCells.flipSaddleCusp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  iterate 11 refine (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.2.1.2
      | constructor) _).trans ?_
  refine (isConjugate_comp_pasting (by repeat' constructor) _).trans (h.trans ?_)
  refine IsConjugate.symm ?_
  iterate 6 refine (isConjugate_pasting_comp (by repeat' constructor) _).trans ?_
  exact isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.2.2.1
      | constructor) _

end Flips

end Canon.Bord2.Oriented.Reduced

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An equation in the reduced presentation holds of the values in reduced cell data. -/
theorem CellData.IsReduced.evalCell_eq {D : CellData M} (hD : D.IsReduced) {x y : Gen}
    {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : toPresented (R := fun η θ => ReducedRelation η θ) η = toPresented θ) :
    evalCell (freeModel D.interpretation) η = evalCell (freeModel D.interpretation) θ :=
  eq_of_heq ((CellData.evalCell_toPresented hD η).symm.trans
    ((heq_of_eq (congrArg (evalCell (D.toReducedModel hD)) h)).trans
      (CellData.evalCell_toPresented hD θ)))

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The cusp flip at the positive point holds in reduced cell data. -/
theorem CellData.IsReduced.cuspFlipPlus {D : CellData M} (hD : D.IsReduced) :
    D.elbowCells.flipCuspSaddle = D.elbowCells.flipSaddleCusp := by
  apply hD.evalCell_eq (η := cells.flipCuspSaddle) (θ := cells.flipSaddleCusp)
    Reduced.presentedCells_flip

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The cusp flip at the negative point holds in reduced cell data. -/
theorem CellData.IsReduced.cuspFlipMinus {D : CellData M} (hD : D.IsReduced) :
    D.turnedCells.flipCuspSaddle = D.turnedCells.flipSaddleCusp := by
  apply hD.evalCell_eq (η := cells.turn.flipCuspSaddle) (θ := cells.turn.flipSaddleCusp)
    Reduced.presentedCells_flipTurned

/-- Reduced cell data are coherent. -/
theorem CellData.IsReduced.isCoherent {D : CellData M} (hD : D.IsReduced) : D.IsCoherent where
  cupSaddle := hD.cupSaddle
  cupSaddleEv := hD.cupSaddleEv
  saddleCap := hD.saddleCap
  saddleCapEv := hD.saddleCapEv
  swallowtail := hD.swallowtail
  swallowtailRev := hD.swallowtailRev
  swallowtailEv := hD.swallowtailEv
  swallowtailEvRev := hD.swallowtailEvRev
  cuspFlipPlus := hD.cuspFlipPlus
  cuspFlipPlusRev := hD.cuspFlipPlusRev
  cuspFlipMinus := hD.cuspFlipMinus
  cuspFlipMinusRev := hD.cuspFlipMinusRev
  cuspPlus_hom_inv := hD.cuspPlus_hom_inv
  cuspPlus_inv_hom := hD.cuspPlus_inv_hom
  cuspMinus_hom_inv := hD.cuspMinus_hom_inv
  cuspMinus_inv_hom := hD.cuspMinus_inv_hom

end Canon.Bord2.Oriented
