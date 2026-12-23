import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Cusps
import Canon.Other.Proofs.Lemmas.Category.Monoidal.PairContexts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.TensorUnitSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingLoops
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Thin

/-!
# Loops of cusps in the reduced oriented presentation

As pastings of cusps between powers of the circle are shuffles and the births of two circles are
fixed by shuffles, neither two evaluations side by side nor, through the duality of the points,
the folds of three alternating strands have pastings to themselves other than the identity.

## Main results

* `Canon.Bord2.Oriented.Reduced.hasNoLoops_separate`.
* `Canon.Bord2.Oriented.Reduced.hasNoLoops_foldLeft_pos`,
  `Canon.Bord2.Oriented.Reduced.hasNoLoops_foldRight_neg`.
-/

noncomputable section

namespace Canon.Bord2.Oriented.Reduced

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

/-- The elbow cells of the generators in the reduced presentation. -/
abbrev presentedCells : ElbowCells posPt negPt evHom coevHom (braiding negPt posPt ≫ evHom)
    (coevHom ≫ braiding posPt negPt) :=
  ElbowCells.ofFirst ⟨genCell .saddle, genCell .saddle'⟩ (genCell .circleBirth)
      (genCell .circleDeath)
    ⟨genCell .cuspPlusDeath, genCell .cuspPlusBirth⟩
    ⟨genCell .cuspMinusDeath, genCell .cuspMinusBirth⟩

section Cusps

/-- The turned zigzag of the positive point is the zigzag, by coherence cells. -/
theorem isPastingIso_turnedZigzagPos :
    IsPastingIso cusps (zigzagSndCongr (Iso.refl (braiding negPt posPt ≫ evHom))
        (coevBraidTwice coevHom) ≪≫ zigzagFlip evHom (coevHom ≫ braiding posPt negPt)) :=
  let e := Free.ofHom (P := cuspPresentation) (a := .tensor plusWord minusWord) Elbow.ev
  let c := Free.ofHom (P := cuspPresentation) (b := .tensor plusWord minusWord) Elbow.coev
  let p₀ : CuspFree := ⟨plusWord⟩
  let m₀ : CuspFree := ⟨minusWord⟩
  let i := zigzagSndCongr (a := m₀) (b := p₀) (Iso.refl (braiding m₀ p₀ ≫ e)) (coevBraidTwice c)
    ≪≫ zigzagFlip e (c ≫ braiding p₀ m₀)
  ⟨isPastingOf_includeCell (P := reducedPresentation) (p := cusps) (a := posPt) (b := posPt) i.hom,
    isPastingOf_includeCell (P := reducedPresentation) (p := cusps) (a := posPt) (b := posPt) i.inv⟩

/-- The turned zigzag of the negative point is the zigzag, by coherence cells. -/
theorem isPastingIso_turnedZigzagNeg :
    IsPastingIso cusps ((zigzagFlip (braiding negPt posPt ≫ evHom) coevHom).symm ≪≫
      zigzagSndCongr (evBraidTwice evHom).symm (Iso.refl (coevHom ≫ braiding posPt negPt))) :=
  let e := Free.ofHom (P := cuspPresentation) (a := .tensor plusWord minusWord) Elbow.ev
  let c := Free.ofHom (P := cuspPresentation) (b := .tensor plusWord minusWord) Elbow.coev
  let p₀ : CuspFree := ⟨plusWord⟩
  let m₀ : CuspFree := ⟨minusWord⟩
  let j := (zigzagFlip (a := m₀) (b := p₀) (braiding m₀ p₀ ≫ e) c).symm ≪≫
    zigzagSndCongr (evBraidTwice e).symm (Iso.refl (c ≫ braiding p₀ m₀))
  ⟨isPastingOf_includeCell (P := reducedPresentation) (p := cusps) (a := negPt) (b := negPt) j.hom,
    isPastingOf_includeCell (P := reducedPresentation) (p := cusps) (a := negPt) (b := negPt) j.inv⟩

/-- All cusps are pastings. -/
theorem isPastingOf_allCusps :
    ((IsPastingOf cusps presentedCells.cuspFst.hom ∧
        IsPastingOf cusps presentedCells.cuspFst.inv) ∧
      IsPastingOf cusps presentedCells.cuspFst'.hom ∧
        IsPastingOf cusps presentedCells.cuspFst'.inv) ∧
    (IsPastingOf cusps presentedCells.cuspSnd.hom ∧
        IsPastingOf cusps presentedCells.cuspSnd.inv) ∧
      IsPastingOf cusps presentedCells.cuspSnd'.hom ∧
        IsPastingOf cusps presentedCells.cuspSnd'.inv :=
  ⟨⟨⟨.of .plusDeath, .of .plusBirth⟩,
      isPastingIso_turnedZigzagPos.hom.comp (.comp (.of .plusDeath) (.id _)),
      (IsPastingOf.id _).comp (.comp (.of .plusBirth) isPastingIso_turnedZigzagPos.inv)⟩,
    ⟨.of .minusDeath, .of .minusBirth⟩,
    isPastingIso_turnedZigzagNeg.hom.comp (.comp (.of .minusDeath) (.id _)),
    (IsPastingOf.id _).comp (.comp (.of .minusBirth) isPastingIso_turnedZigzagNeg.inv)⟩

/-- The positive point is the dual of the negative one, by the turned elbows. -/
def negDualData : DualData negPt where
  dual := posPt
  ev := braiding negPt posPt ≫ evHom
  coev := coevHom
  zigzag := ⟨(exists_isPastingIso_eq isPastingOf_allCusps.2.2.1).choose⟩
  zigzag' := ⟨(exists_isPastingIso_eq isPastingOf_allCusps.1.2.1).choose⟩

/-- The negative point is the dual of the positive one. -/
def posDualData : DualData posPt where
  dual := negPt
  ev := evHom
  coev := coevHom ≫ braiding posPt negPt
  zigzag := ⟨(exists_isPastingIso_eq isPastingOf_allCusps.1.1.1).choose⟩
  zigzag' := ⟨(exists_isPastingIso_eq isPastingOf_allCusps.2.1.1).choose⟩

end Cusps

section Pairs

/-- The coevaluation is left adjoint to the evaluation. -/
def coevAdjunction : coevHom ⊣ evHom :=
  reducedData.coevAdjunctionOfMorse isReduced_reducedData.cupSaddle
    isReduced_reducedData.cupSaddleEv

/-- Two circles side by side lie over the two loops of two pairs of elbows. -/
abbrev twoCirclesSquare :
    BicatSquare (rightUnitor (unit : reducedPresentation.Free)).hom
      (rightUnitor (unit : reducedPresentation.Free)).hom (circle ≫ circle)
      (tensorHom coevHom coevHom ≫ tensorHom evHom evHom) :=
  BicatSquare.changeSides (Iso.refl _) (tensorComp coevHom coevHom evHom evHom).symm
    (tensorUnitSquare circle circle)

/-- The square of two circles is a pasting of coherence cells. -/
theorem isPastingIso_twoCirclesSquare : IsPastingIso cusps twoCirclesSquare :=
  let e := Free.ofHom (P := cuspPresentation) (a := .tensor plusWord minusWord) Elbow.ev
  let c := Free.ofHom (P := cuspPresentation) (b := .tensor plusWord minusWord) Elbow.coev
  let i : BicatSquare (rightUnitor (unit : CuspFree)).hom (rightUnitor (unit : CuspFree)).hom
      ((c ≫ e) ≫ c ≫ e) (tensorHom c c ≫ tensorHom e e) :=
    BicatSquare.changeSides (Iso.refl _) (tensorComp c c e e).symm
      (tensorUnitSquare (c ≫ e) (c ≫ e))
  ⟨isPastingOf_includeCell (P := reducedPresentation) (p := cusps) (a := unit)
      (b := tensorObj unit unit) i.hom,
    isPastingOf_includeCell (P := reducedPresentation) (p := cusps) (a := unit)
      (b := tensorObj unit unit) i.inv⟩

/-- The births of two circles are fixed by shuffles of two circles. -/
theorem births_shuffle {σ : endoPow circle 2 ≅ endoPow circle 2} (h : IsShuffle circle σ) :
    (genCell .circleBirth ▷ 𝟙 (unit : reducedPresentation.Free) ≫
          circle ◁ genCell .circleBirth) ≫ (λ_ circle).inv ▷ circle ≫ σ.hom =
      (genCell .circleBirth ▷ 𝟙 (unit : reducedPresentation.Free) ≫
          circle ◁ genCell .circleBirth) ≫ (λ_ circle).inv ▷ circle := by
  suffices H : ∀ {m : ℕ} {σ : endoPow circle m ≅ endoPow circle m}, IsShuffle circle σ →
      ∀ hm : m = 2, ∀ {x : 𝟙 (unit : reducedPresentation.Free) ≫ 𝟙 unit ⟶ endoPow circle m},
        HEq x ((genCell .circleBirth ▷ 𝟙 (unit : reducedPresentation.Free) ≫
            circle ◁ genCell .circleBirth) ≫ (λ_ circle).inv ▷ circle) → x ≫ σ.hom = x by
    exact (Category.assoc _ _ _).symm.trans (H h rfl .rfl)
  intro m σ hσ
  induction hσ with
  | refl n => intros; exact Category.comp_id _
  | braid n =>
    intro hm x hx
    obtain rfl : n = 0 := by omega
    cases hx
    have nat : (λ_ circle).inv ▷ circle ≫ (powBraiding circle 0).hom =
        (endUnitBraiding circle circle).hom ≫ (λ_ circle).inv ▷ circle := by
      change _ ≫ (α_ _ _ _).hom ≫ 𝟙 _ ◁ _ ≫ (α_ _ _ _).inv = _
      simp
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) nat).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Unoriented.twoStates_braiding (A := circle) (genCell .circleBirth)))))
  | symm h ih =>
    intro hm x hx
    conv_lhs => rw [← ih hm hx]
    simp
  | trans h h' ih ih' =>
    intro hm x hx
    rw [Iso.trans_hom, ← Category.assoc, ih hm hx, ih' hm hx]
  | succ h ih =>
    intro hm x hx
    rw [isShuffle_eq_refl h (by omega)]
    simp only [whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight]
    exact Category.comp_id _

/-- Two evaluations side by side have no pastings to themselves but the identity. -/
theorem hasNoLoops_evEv : HasNoLoops cusps (tensorHom evHom evHom) := by
  intro Y h
  let W := tensorHom coevHom coevHom
  let r := rightUnitor (unit : reducedPresentation.Free)
  let chart : endoPow circle 2 ≅ (r.hom ≫ W ≫ tensorHom evHom evHom) ≫ r.inv :=
    whiskerRightIso (λ_ circle) circle ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso (circle ≫ circle) r.unit ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso twoCirclesSquare r.inv
  have hchart : IsPastingIso cusps chart :=
    ((isPastingIso_cohIso (.idComp circle)).whiskerRight circle).trans
      ((isPastingIso_cohIso (.compId _)).symm.trans
        (((isPastingIso_cohIso (.rightUnitorUnit .unit)).whiskerLeft _).trans
          ((isPastingIso_cohIso (.compAssoc _ _ _)).trans
            (isPastingIso_twoCirclesSquare.whiskerRight _))))
  obtain ⟨_, σ, hσ, e⟩ := exists_isShuffle_of_isPastingOf
    (chart.hom ≫ (r.hom ◁ W ◁ Y) ▷ r.inv ≫ chart.inv)
    (hchart.hom.comp ((((h.whiskerLeft _).whiskerLeft _).whiskerRight _).comp hchart.inv))
  rw [eqToHom_refl, Category.comp_id, ← Category.assoc, Iso.comp_inv_eq] at e
  let Z := (λ_ circle).inv ▷ circle ≫ σ.hom ≫ (λ_ circle).hom ▷ circle
  have hZ : BicatSquare.IsNatural twoCirclesSquare twoCirclesSquare Z (W ◁ Y) := by
    have := HomFunctor.isEquivalence_postcomp (unit : reducedPresentation.Free)
      (WeakInverse.ofEquivalence r).symm
    refine (postcomp (unit : reducedPresentation.Free) r.inv).map_injective ?_
    change (Z ▷ r.hom ≫ twoCirclesSquare.hom) ▷ r.inv =
      (twoCirclesSquare.hom ≫ r.hom ◁ W ◁ Y) ▷ r.inv
    rw [← cancel_epi ((λ_ circle).hom ▷ circle ≫ (ρ_ (circle ≫ circle)).inv ≫
      (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv)]
    let tail : circle ≫ circle ⟶ (r.hom ≫ W ≫ tensorHom evHom evHom) ≫ r.inv :=
      (ρ_ (circle ≫ circle)).inv ≫ (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv ≫
        twoCirclesSquare.hom ▷ r.inv
    let s : ((𝟙 (unit : reducedPresentation.Free) ≫ circle) ≫ circle) ⟶
        ((𝟙 (unit : reducedPresentation.Free) ≫ circle) ≫ circle) := σ.hom
    have e' : ((λ_ circle).hom ▷ circle ≫ tail) ≫ (r.hom ◁ W ◁ Y) ▷ r.inv =
        s ≫ (λ_ circle).hom ▷ circle ≫ tail := e
    simp only [tail, Category.assoc] at e'
    simp only [comp_whiskerRight, Category.assoc]
    rw [e']
    have slide : ∀ z : circle ≫ circle ⟶ circle ≫ circle,
        (ρ_ (circle ≫ circle)).inv ≫ (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv ≫
          z ▷ r.hom ▷ r.inv =
        z ≫ (ρ_ (circle ≫ circle)).inv ≫ (circle ≫ circle) ◁ r.unit.hom ≫ (α_ _ _ _).inv :=
      fun z => by
        rw [← associator_inv_naturality_left, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc]
    rw [reassoc_of% (slide Z)]
    simp only [Z]
    change _ ≫ ((λ_ circle).inv ▷ circle ≫ s ≫ (λ_ circle).hom ▷ circle) ≫ _ = _
    simp only [Category.assoc, hom_inv_whiskerRight_assoc]
  let X := genCell .circleBirth ▷ 𝟙 (unit : reducedPresentation.Free) ≫
    circle ◁ genCell .circleBirth
  have hX : X ≫ Z = X := by
    refine (congrArg (X ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (λ_ circle).hom ▷ circle) (births_shuffle hσ)).trans ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (X ≫ ·) ((comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ circle) (λ_ circle).inv_hom_id).trans (id_whiskerRight _ _)))).trans
        (Category.comp_id _))
  let K : tensorHom (𝟙 unit) (𝟙 unit) ⟶ W ≫ tensorHom evHom evHom :=
    tensorHom₂ (genCell .circleBirth) (genCell .circleBirth) ≫
      (tensorComp coevHom coevHom evHom evHom).inv
  have hK : BicatSquare.IsNatural (tensorUnitSquare (𝟙 unit) (𝟙 unit)) twoCirclesSquare X K := by
    have := (isNatural_tensorUnitSquare
      (genCell .circleBirth : 𝟙 (unit : reducedPresentation.Free) ⟶ circle)
      (genCell .circleBirth : 𝟙 (unit : reducedPresentation.Free) ⟶ circle)).trans
        (BicatSquare.isNatural_changeSides
        (tensorUnitSquare circle circle) (Iso.refl _) (tensorComp coevHom coevHom evHom evHom).symm)
    rw [Iso.refl_hom, Category.comp_id] at this
    exact this
  have hKY : K ≫ W ◁ Y = K := by
    have h₁ := hK.trans hZ
    refine whiskerLeft_injective_of_iso r.counit ((cancel_epi _).1
      (h₁.symm.trans ((congrArg (· ▷ r.hom ≫ _) hX).trans hK)))
  let adj := BicatAdjunction.tensor coevAdjunction coevAdjunction
  have hU : adj.unit = (tensorId (unit : reducedPresentation.Free) unit).inv ≫ K := rfl
  refine Unoriented.eq_of_whiskerLeft_eq adj.unit adj.counit ?_ ?_
  · calc _ = (ρ_ _).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ _).hom := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; simp
  · rw [hU, Category.assoc, Category.assoc, hKY, Bicategory.whiskerLeft_id, Category.comp_id]

/-- The two pairs removed separately, as a sentence. -/
abbrev separateSentence : tensorObj pair pair ⟶ (unit : reducedPresentation.Free) :=
  tensorHom evHom evHom ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom

/-- Two pairs removed separately have no loops. -/
theorem hasNoLoops_separate : HasNoLoops cusps separateSentence := by
  let l := SymmetricMonoidalBicategoryData.leftUnitor (unit : reducedPresentation.Free)
  have := HomFunctor.isEquivalence_postcomp (tensorObj pair pair) (WeakInverse.ofEquivalence l).symm
  refine HasNoLoops.of_injective (g := separateSentence ≫ l.inv) ?_ (fun θ => θ ▷ l.inv)
    (fun θ θ' h => (postcomp (tensorObj pair pair) l.inv).map_injective h) (id_whiskerRight _ _)
    (fun θ h => h.whiskerRight _)
  exact hasNoLoops_evEv.of_iso
    ((isPastingIso_cohIso (.compAssoc _ _ _)).symm.trans
      (((isPastingIso_cohIso (.leftUnitorUnit .unit)).symm.whiskerLeft _).trans
        (isPastingIso_cohIso (.compId _))))

end Pairs

section Removals

open MonoidalCategory

/-- Two pairs, the first removed by a fold beside the point which then closes it, are removed
separately. -/
theorem whiskerLeft_foldLeft {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    B ◁ (e ▷ A ≫ (λ_ A).hom) ≫ (β_ B A).hom ≫ e =
      ((β_ B ((A ⊗ B) ⊗ A)).hom ≫ (α_ (A ⊗ B) A B).hom) ≫ MonoidalElbows.pairsSeparate e := by
  rw [BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
  congr 1
  simp [MonoidalElbows.pairsSeparate, MonoidalCategory.tensorHom_def]

/-- Two pairs, the second removed by a fold beside the point which then closes it, are removed
separately. -/
theorem whiskerLeft_foldRight {C : Type*} [Category C] [MonoidalCategory C] {A B : C}
    (e : A ⊗ B ⟶ 𝟙_ C) :
    A ◁ ((α_ B A B).hom ≫ B ◁ e ≫ (ρ_ B).hom) ≫ e =
      (A ◁ (α_ B A B).hom ≫ (α_ A B (A ⊗ B)).inv) ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.unitors_equal]
  simp

end Removals

section Folds

/-- A 1-morphism into the positive point has no loops if the negative point beside it, paired,
has none. -/
theorem hasNoLoops_of_negDual {A : reducedPresentation.Free} {f : A ⟶ posPt}
    (h : HasNoLoops cusps (tensorHom (𝟙 negPt) f ≫ (braiding negPt posPt ≫ evHom))) :
    HasNoLoops cusps f := by
  have := negDualData.isEquivalence_evFunctor A
  exact h.of_injective (fun θ => (negDualData.evFunctor A).map θ)
    (fun θ θ' e => (negDualData.evFunctor A).map_injective e)
    ((negDualData.evFunctor A).map_id _)
    (fun θ hθ => ((IsPastingOf.id _).tensor hθ).whiskerRight _)

/-- A 1-morphism into the negative point has no loops if the positive point beside it, paired,
has none. -/
theorem hasNoLoops_of_posDual {A : reducedPresentation.Free} {f : A ⟶ negPt}
    (h : HasNoLoops cusps (tensorHom (𝟙 posPt) f ≫ evHom)) : HasNoLoops cusps f := by
  have := posDualData.isEquivalence_evFunctor A
  exact h.of_injective (fun θ => (posDualData.evFunctor A).map θ)
    (fun θ θ' e => (posDualData.evFunctor A).map_injective e)
    ((posDualData.evFunctor A).map_id _)
    (fun θ hθ => ((IsPastingOf.id _).tensor hθ).whiskerRight _)

/-- A 1-morphism of the class of an invertible one before two pairs removed separately has no
loops. -/
theorem hasNoLoops_of_separate {A : reducedPresentation.Free}
    {f : A ⟶ (unit : reducedPresentation.Free)}
    (K : (⟨Free.mk A.word⟩ : ClassCategory CuspFree) ≅
      ⟨Free.mk (tensorObj pair pair : reducedPresentation.Free).word⟩)
    (h : classOf cusps f = K.hom ≫ classOf cusps separateSentence) : HasNoLoops cusps f := by
  obtain ⟨k, hk⟩ := Quotient.exists_rep K.hom
  obtain ⟨k', hk'⟩ := Quotient.exists_rep K.inv
  obtain ⟨i, -⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := (k : A ⟶ tensorObj pair pair) ≫ (k' : tensorObj pair pair ⟶ A)) (g := 𝟙 A) (by
      refine Eq.trans ?_ K.hom_inv_id
      rw [← hk, ← hk']
      rfl)
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := (k' : tensorObj pair pair ⟶ A) ≫ (k : A ⟶ tensorObj pair pair))
    (g := 𝟙 (tensorObj pair pair)) (by
      refine Eq.trans ?_ K.inv_hom_id
      rw [← hk, ← hk']
      rfl)
  refine HasNoLoops.of_cls (hasNoLoops_separate.comp_left i hj) (h.trans ?_)
  rw [← hk]
  rfl

/-- The fold on the left at the positive point has no loops. -/
theorem hasNoLoops_foldLeft_pos :
    HasNoLoops cusps (ElbowCells.foldLeft (a := posPt) (b := negPt) evHom) :=
  hasNoLoops_of_negDual <| hasNoLoops_of_separate
    (A := tensorObj negPt (tensorObj (tensorObj posPt negPt) posPt))
    (BraidedCategory.braiding (letters .minus)
        (MonoidalCategoryStruct.tensorObj
          (MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus)) (letters .plus)) ≪≫
      MonoidalCategoryStruct.associator
        (MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus)) (letters .plus)
        (letters .minus))
    (whiskerLeft_foldLeft (C := ClassCategory CuspFree) evClass)

/-- The fold on the right at the negative point has no loops. -/
theorem hasNoLoops_foldRight_neg :
    HasNoLoops cusps (ElbowCells.foldRight (a := negPt) (b := posPt) evHom) := by
  refine hasNoLoops_of_posDual ?_
  let K := MonoidalCategory.whiskerLeftIso (letters .plus)
      (MonoidalCategoryStruct.associator (letters .minus) (letters .plus) (letters .minus)) ≪≫
    (MonoidalCategoryStruct.associator (letters .plus) (letters .minus)
      (MonoidalCategoryStruct.tensorObj (letters .plus) (letters .minus))).symm
  exact hasNoLoops_of_separate (A := tensorObj posPt (tensorObj (tensorObj negPt posPt) negPt))
    K (whiskerLeft_foldRight (C := ClassCategory CuspFree) evClass)

end Folds

end Canon.Bord2.Oriented.Reduced
