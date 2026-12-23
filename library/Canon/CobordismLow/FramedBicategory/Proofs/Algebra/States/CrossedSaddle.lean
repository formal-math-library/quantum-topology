/-
Crossed saddles of the free fully dual pair as merges after the unit of the twists.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ForestsExhaust
import Canon.Other.Proofs.Lemmas.Category.Monoidal.FoldClosings

/-!
# A crossed saddle is the unit of the twists and a separate merge

The saddle of the right adjunction in a crossed context, between the loops of two words, is a
2-morphism on a strand. By a triangle it is, up to pastings of cusps, the unit of the twists
inserted in front of the word of the strand, followed by the saddle of the left adjunction between
the two loops. In charts by powers which induce the cancellations the first of these is invisible,
so the crossed saddle merges two circles.

## Main definitions

* `CobordismLow.FreeFramed.strandInsert`: two opposite twists inserted in front of a word.

## Main results

* `CobordismLow.FreeFramed.exists_crossed_unit`: the crossed saddle.
* `CobordismLow.FreeFramed.loopCell_strandInsert`: the inserted twists do not move the charts.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 (ElbowCells.foldLeft)

/-- Conjugates composed through pastings are conjugate to composites through a pasting. -/
theorem exists_comp_conjugate {a b : presentation.Free} {f g g₁ g' k k₁ f' h h' k' : a ⟶ b}
    {η : f ⟶ g} {P : g ⟶ g₁} {Q : g₁ ⟶ g'} {θ : g' ⟶ k} {R : k ⟶ k₁} {η' : f' ⟶ h}
    {θ' : h' ⟶ k'} (hP : IsPastingOf cusps P) (hQ : IsPastingOf cusps Q)
    (hR : IsPastingOf cusps R) (hη : IsConjugate cusps η η') (hθ : IsConjugate cusps θ θ') :
    ∃ M : h ≅ h', IsPastingIso cusps M ∧
      IsConjugate cusps (η ≫ P ≫ Q ≫ θ ≫ R) (η' ≫ M.hom ≫ θ') := by
  obtain ⟨e, rfl, he⟩ := exists_isPastingIso_eq hP
  obtain ⟨e', rfl, he'⟩ := exists_isPastingIso_eq hQ
  obtain ⟨r, rfl, hr⟩ := exists_isPastingIso_eq hR
  obtain ⟨i, j, hi, hj, hij⟩ := hη
  obtain ⟨i', j', hi', hj', hij'⟩ := hθ
  refine ⟨j.symm ≪≫ e ≪≫ e' ≪≫ i', hj.symm.trans (he.trans (he'.trans hi')),
    i, r.symm ≪≫ j', hi, hr.symm.trans hj', ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hij', ← reassoc_of% hij]
  simp

/-- Closed, what follows an endomorphism which is a scalar is beside that scalar. -/
theorem isConjugate_loopCell_scalar {K : posPt ⟶ posPt} {c : (unit : presentation.Free) ⟶ unit}
    {m : coevHom ≫ tensorHom K (𝟙 negPt) ≅ c ≫ coevHom} (hm : IsPastingIso cusps m)
    {f g : posPt ⟶ posPt} (η : f ⟶ g) :
    IsConjugate cusps (loopCell (K ◁ η)) (c ◁ loopCell η) :=
  ((((IsConjugate.tensor_whiskerLeft K η negPt).whiskerRight evHom).trans
      (IsConjugate.whisker_assoc _ _ _)).whiskerLeft _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans ((IsConjugate.congr_whiskerLeft hm _).trans
      (IsConjugate.comp_whiskerLeft _ _ _)))

open MonoidalCategory in
/-- An inserted state folded up is its loop beside the strand. -/
theorem exists_iso_insertState_fold (s : (unit : presentation.Free) ⟶ pairPt)
    (c : (unit : presentation.Free) ⟶ unit) (hc : classOf cusps c = classOf cusps (s ≫ evHom)) :
    ∃ m : coevHom ≫ tensorHom (insertState s ≫ foldPlus) (𝟙 negPt) ≅ c ≫ coevHom,
      IsPastingIso cusps m := by
  refine exists_isPastingIso_of_cls ?_
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let σ : 𝟙_ (ClassCategory CuspFree) ⟶ A ⊗ B := classOf cusps s
  let x : 𝟙_ (ClassCategory CuspFree) ⟶ 𝟙_ _ := classOf cusps c
  have hx : x = σ ≫ evClass := hc
  change coevClass ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (σ ≫ (β_ A B).hom)) ≫ (α_ A B A).inv) ≫
      ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫ (ρ_ A).hom)) ⊗ₘ 𝟙 B) = x ≫ coevClass
  have h₁ : ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (σ ≫ (β_ A B).hom)) ≫ (α_ A B A).inv) ≫
      ((α_ A B A).hom ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ≫ evClass)) ≫ (ρ_ A).hom) =
      (λ_ A).inv ≫ x ▷ A ≫ (λ_ A).hom := by
    simp only [id_tensorHom, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry_assoc, ← hx]
    have := BraidedCategory.braiding_naturality_left x A
    calc (ρ_ A).inv ≫ A ◁ x ≫ (ρ_ A).hom =
        (λ_ A).inv ≫ ((β_ (𝟙_ _) A).hom ≫ A ◁ x) ≫ (ρ_ A).hom := by
          simp [braiding_tensorUnit_left]
      _ = _ := by rw [← this, Category.assoc, braiding_rightUnitor]
  rw [h₁, tensorHom_id]
  calc coevClass ≫ ((λ_ A).inv ≫ x ▷ A ≫ (λ_ A).hom) ▷ B =
      (coevClass ≫ (λ_ (A ⊗ B)).inv) ≫ x ▷ (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom := by monoidal
    _ = x ≫ coevClass := by
        rw [MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
          MonoidalCategory.whisker_exchange_assoc]
        monoidal

open MonoidalCategory in
/-- Closed, a 2-morphism of states turned around beside the strand is that 2-morphism before
what follows. -/
theorem isConjugate_loopCell_turned {g g' : (unit : presentation.Free) ⟶ pairPt} (σ : g ⟶ g')
    (Q : tensorObj pairPt posPt ⟶ posPt) :
    IsConjugate cusps
      (loopCell (((SymmetricMonoidalBicategoryData.leftUnitor posPt).inv ◁
        tensorHom₂ σ (𝟙 (𝟙 posPt))) ▷ Q))
      (σ ▷ ((SymmetricMonoidalBicategoryData.rightUnitor pairPt).hom ≫
        (tensorHom (𝟙 pairPt) coevHom ≫
          ((SymmetricMonoidalBicategoryData.associator pairPt posPt negPt).inv ≫
            (tensorHom Q (𝟙 negPt) ≫ evHom))))) := by
  let α := SymmetricMonoidalBicategoryData.associator (unit : presentation.Free) posPt negPt
  let α' := SymmetricMonoidalBicategoryData.associator pairPt posPt negPt
  let ρ := SymmetricMonoidalBicategoryData.rightUnitor (unit : presentation.Free)
  obtain ⟨m, hm⟩ : ∃ m : (coevHom ≫
        tensorHom (SymmetricMonoidalBicategoryData.leftUnitor posPt).inv (𝟙 negPt)) ≫ α.hom ≅
      ρ.hom ≫ tensorHom (𝟙 (unit : presentation.Free)) coevHom, IsPastingIso cusps m := by
    refine exists_isPastingIso_of_cls ?_
    let A := cuspLetter .plus
    let B := cuspLetter .minus
    change (coevClass ≫ ((λ_ A).inv ⊗ₘ 𝟙 B)) ≫ (α_ (𝟙_ _) A B).hom =
      (ρ_ (𝟙_ (ClassCategory CuspFree))).inv ≫ (𝟙 _ ⊗ₘ coevClass)
    rw [tensorHom_id, id_tensorHom, ← MonoidalCategory.unitors_inv_equal,
      ← MonoidalCategory.leftUnitor_inv_naturality]
    monoidal
  have h₁ := (((((IsConjugate.tensor_whiskerRight
        ((SymmetricMonoidalBicategoryData.leftUnitor posPt).inv ◁ tensorHom₂ σ (𝟙 (𝟙 posPt))) Q
        negPt).trans
      (((IsConjugate.tensor_whiskerLeft _ _ negPt).trans
        ((IsConjugate.tensor_id_id σ posPt negPt).whiskerLeft _)).whiskerRight _)).whiskerRight
          evHom).trans
    ((IsConjugate.whiskerRight_comp _ _ _).trans ((IsConjugate.whisker_assoc _ _ _).trans
      (((IsConjugate.whiskerRight_comp _ _ _).trans
        (IsConjugate.whisker_assoc _ _ _)).whiskerLeft _)))).whiskerLeft coevHom).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
        ((IsConjugate.congr_whiskerLeft hm _).trans (IsConjugate.comp_whiskerLeft _ _ _))))
  exact h₁.trans
    (((((IsConjugate.whisker_assoc _ _ _).symm.trans
      ((IsConjugate.tensor_id_slide σ coevHom).whiskerRight _)).trans
        (IsConjugate.whiskerRight_comp _ _ _)).whiskerLeft _).trans
      ((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.rightUnitor_whiskerRight σ).symm.whiskerRight _).trans
          (IsConjugate.whiskerRight_comp _ _ _))))

open MonoidalCategory in
/-- The counit of the fold behind an inserted state is the saddle of the left adjunction behind
that state, turned around. -/
theorem isConjugate_insertState_counit (s : (unit : presentation.Free) ⟶ pairPt) :
    IsConjugate cusps (insertState s ◁ foldAdjunction.counit)
      (((SymmetricMonoidalBicategoryData.leftUnitor posPt).inv ◁
          tensorHom₂ (s ◁ leftAdjunction.counit) (𝟙 (𝟙 posPt))) ▷
        (braiding pairPt posPt ≫ (tensorHom (𝟙 posPt) (braiding posPt negPt) ≫
          (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).inv))) := by
  obtain ⟨i, hi⟩ : ∃ i : insertState s ≫
        (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).hom ≅
      (SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
        tensorHom (𝟙 posPt) (s ≫ braiding posPt negPt), IsPastingIso cusps i :=
    exists_isPastingIso_of_cls (MonoidalElbows.insertion_associator (C := ClassCategory CuspFree)
      (A := cuspLetter .plus) (B := cuspLetter .minus) (cuspLetter .plus) (classOf cusps s))
  obtain ⟨j, hj⟩ : ∃ j : (s ≫ braiding posPt negPt) ≫ braiding negPt posPt ≅ s,
      IsPastingIso cusps j := by
    refine exists_isPastingIso_of_cls ?_
    let A := cuspLetter .plus
    let B := cuspLetter .minus
    let σ : 𝟙_ (ClassCategory CuspFree) ⟶ A ⊗ B := classOf cusps s
    change (σ ≫ (β_ A B).hom) ≫ (β_ B A).hom = σ
    rw [Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  obtain ⟨k, hk⟩ : ∃ k : (SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
        braiding posPt unit ≅ (SymmetricMonoidalBicategoryData.leftUnitor posPt).inv,
      IsPastingIso cusps k := by
    refine exists_isPastingIso_of_cls ?_
    let A := cuspLetter .plus
    change (ρ_ A).inv ≫ (β_ A (𝟙_ (ClassCategory CuspFree))).hom = (λ_ A).inv
    simp
  have inner : IsConjugate cusps
      ((s ≫ braiding posPt negPt) ◁
        (braiding negPt posPt ◁ (leftAdjunction.counit ▷ braiding posPt negPt)))
      ((s ◁ leftAdjunction.counit) ▷ braiding posPt negPt) :=
    (IsConjugate.comp_whiskerLeft _ _ _).symm.trans ((IsConjugate.congr_whiskerLeft hj _).trans
      (IsConjugate.whisker_assoc _ _ _).symm)
  have turned : IsConjugate cusps
      ((SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ◁
        tensorHom₂ (𝟙 (𝟙 posPt)) (s ◁ leftAdjunction.counit))
      (((SymmetricMonoidalBicategoryData.leftUnitor posPt).inv ◁
        tensorHom₂ (s ◁ leftAdjunction.counit) (𝟙 (𝟙 posPt))) ▷ braiding pairPt posPt) :=
    ((IsConjugate.id_tensor (𝟙 posPt) _).whiskerLeft _).trans
      ((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
          (IsConjugate.congr_whiskerLeft hk _)).whiskerRight _))
  exact ((isConjugate_fold_counit.whiskerLeft _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans ((IsConjugate.congr_whiskerLeft hi _).trans
      ((IsConjugate.comp_whiskerLeft _ _ _).trans
        ((((IsConjugate.whisker_assoc _ _ _).symm.trans
          (((IsConjugate.id_tensor_whiskerLeft _ _ _).symm.trans
            (((IsConjugate.refl _).tensor inner).trans
              (isConjugate_id_tensor_whiskerRight _ _ _))).whiskerRight _)).whiskerLeft _).trans
          (((IsConjugate.whiskerRight_comp _ _ _).whiskerLeft _).trans
            (IsConjugate.whisker_assoc _ _ _).symm)))))).trans
    ((turned.whiskerRight _).trans (IsConjugate.whiskerRight_comp _ _ _))

/-- Closings of composites on a strand are composites. -/
theorem loopCell_strand_comp {x : presentation.Free} (k : posPt ⟶ x) (T : posPt ⟶ posPt)
    {f g h : x ⟶ posPt} (η : f ⟶ g) (θ : g ⟶ h) :
    loopCell ((k ◁ (η ≫ θ)) ▷ T) = loopCell ((k ◁ η) ▷ T) ≫ loopCell ((k ◁ θ) ▷ T) := by
  rw [Bicategory.whiskerLeft_comp, comp_whiskerRight, loopCell_comp]

/-- The unit of the twists inserted in front of a word. -/
abbrev strandInsert (v : List Bool) :
    IntPowers.word rightTwist leftTwist v ⟶
      IntPowers.word rightTwist leftTwist (false :: true :: v) :=
  (λ_ _).inv ≫ strandAdjunction.unit ▷ IntPowers.word rightTwist leftTwist v ≫ (α_ _ _ _).hom

open MonoidalCategory in
/-- The closing of the fold behind a turned state is the evaluation twisted by what follows. -/
theorem exists_iso_turned_wordEv (v : List Bool) :
    ∃ m : (SymmetricMonoidalBicategoryData.rightUnitor pairPt).hom ≫
        (tensorHom (𝟙 pairPt) coevHom ≫
          ((SymmetricMonoidalBicategoryData.associator pairPt posPt negPt).inv ≫
            (tensorHom ((braiding pairPt posPt ≫ (tensorHom (𝟙 posPt) (braiding posPt negPt) ≫
                (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).inv)) ≫
              (ElbowCells.foldLeft evHom ≫
                (rightTwist ≫ IntPowers.word rightTwist leftTwist v))) (𝟙 negPt) ≫ evHom))) ≅
      wordEv (true :: v), IsPastingIso cusps m := by
  refine exists_isPastingIso_of_cls ?_
  let A := cuspLetter .plus
  let B := cuspLetter .minus
  let T : A ⟶ A := classOf cusps (rightTwist ≫ IntPowers.word rightTwist leftTwist v)
  change (ρ_ (A ⊗ B)).inv ≫ (𝟙 (A ⊗ B) ⊗ₘ coevClass) ≫ (α_ (A ⊗ B) A B).inv ≫
      ((((β_ (A ⊗ B) A).hom ≫ (𝟙 A ⊗ₘ (β_ A B).hom) ≫ (α_ A B A).inv) ≫
        ((evClass ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ T) ⊗ₘ 𝟙 B) ≫ evClass = (T ⊗ₘ 𝟙 B) ≫ evClass
  have h : ((β_ (A ⊗ B) A).hom ≫ (𝟙 A ⊗ₘ (β_ A B).hom) ≫ (α_ A B A).inv) ≫
      (evClass ⊗ₘ 𝟙 A) ≫ (λ_ A).hom = (α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ evClass) ≫
        (ρ_ A).hom := by
    have he : evClass ▷ A ≫ (λ_ A).hom =
        (β_ (A ⊗ B) A).hom ≫ A ◁ evClass ≫ (ρ_ A).hom := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]
    simp only [id_tensorHom, tensorHom_id]
    rw [he, BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc A (β_ A B).hom, SymmetricCategory.symmetry,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, SymmetricCategory.symmetry,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
    simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ _ T, h, id_tensorHom, tensorHom_id, tensorHom_id]
  have hz : (ρ_ B).inv ≫ B ◁ coevClass ≫ (α_ B A B).inv ≫
      ((β_ B A).hom ≫ evClass) ▷ B ≫ (λ_ B).hom = 𝟙 B := by
    have := isZigzag_cusps.turn.fst
    rwa [Category.assoc, SymmetricCategory.symmetry, Category.comp_id] at this
  calc _ = A ◁ ((ρ_ B).inv ≫ B ◁ coevClass ≫ (α_ B A B).inv ≫
          ((β_ B A).hom ≫ evClass) ▷ B ≫ (λ_ B).hom) ≫ T ▷ B ≫ evClass := by monoidal
    _ = _ := by rw [hz, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A crossed saddle of the right adjunction between the loops of two words is, up to pastings,
the unit of the twists on the loop of the second word and a separate merge of the two loops. -/
theorem exists_crossed_unit (w v : List Bool) :
    ∃ M : wordLoop w ≫ wordLoop (false :: true :: v) ≅
        wordState w ≫ (evHom ≫ evLeftHom) ≫ wordEv (true :: v),
      IsPastingIso cusps M ∧ IsConjugate cusps
        (inContext pairPt doubleCoevHom
          (crossedWith (IntPowers.word rightTwist leftTwist v)
            (IntPowers.word rightTwist leftTwist w)) rightAdjunction.unit)
        (wordLoop w ◁ loopCell (strandInsert v) ≫ M.hom ≫
          wordState w ◁ (leftAdjunction.counit ▷ wordEv (true :: v))) := by
  let T := IntPowers.word rightTwist leftTwist v
  let u := strandAdjunction.unit
  obtain ⟨m, hm⟩ := exists_iso_insertState_fold (wordState w) (wordLoop w)
    (Category.assoc (classOf cusps coevHom)
      (classOf cusps (tensorHom (IntPowers.word rightTwist leftTwist w) (𝟙 negPt))) evClass).symm
  obtain ⟨y, hy⟩ := exists_iso_turned_wordEv v
  have hA : IsConjugate cusps (loopCell ((insertState (wordState w) ◁ (foldPlus ◁ u)) ▷ T))
      (wordLoop w ◁ loopCell (strandInsert v)) := by
    refine IsConjugate.trans ?_ ((isConjugate_loopCell_scalar hm (u ▷ T)).trans (.whiskerLeft ?_ _))
    · exact (((((IsConjugate.comp_whiskerLeft _ _ _).symm.whiskerRight _).trans
        (IsConjugate.whisker_assoc _ _ _)).tensor (.refl _)).whiskerRight _).whiskerLeft _
    · refine ((IsConjugate.tensor ?_ (.refl _)).whiskerRight _).whiskerLeft _
      refine ⟨λ_ _, α_ _ _ _, isPastingIso_cohIso (.idComp _),
        by constructor <;> repeat' constructor, ?_⟩
      simp [strandInsert, T, u]
  have hB : IsConjugate cusps
      (loopCell ((insertState (wordState w) ◁
        ((foldAdjunction.counit ▷ ElbowCells.foldLeft evHom) ▷ rightTwist)) ▷ T))
      (wordState w ◁ (leftAdjunction.counit ▷ wordEv (true :: v))) := by
    refine IsConjugate.trans ((((?_ : IsConjugate cusps _ _).tensor (.refl _)).whiskerRight
      _).whiskerLeft _) ((isConjugate_loopCell_turned _ _).trans
        ((IsConjugate.congr_whiskerRight _ hy).trans (IsConjugate.whisker_assoc _ _ _)))
    exact ((((IsConjugate.whiskerRight_comp _ _ _).whiskerLeft _).trans
      (IsConjugate.whisker_assoc _ _ _).symm).whiskerRight _).trans
      ((IsConjugate.whiskerRight_comp _ _ _).trans
        (((IsConjugate.congr_whiskerRight _
          (isPastingIso_cohIso (.compAssoc _ _ _)).symm).trans
          (((isConjugate_insertState_counit (wordState w)).whiskerRight _))).trans
            (IsConjugate.whiskerRight_comp _ _ _)))
  have hc : IsConjugate cusps
      (inContext pairPt doubleCoevHom
          (crossedWith T (IntPowers.word rightTwist leftTwist w)) rightAdjunction.unit)
      (loopCell ((insertState (wordState w) ◁ (foldLeftAdjunction.unit ▷ foldPlus)) ▷ T)) :=
    (isConjugate_crossed T _ _).trans
      (((((isConjugate_foldLeft_unit.symm.whiskerRight _).whiskerLeft _).whiskerRight _).tensor
        (.refl _)).whiskerRight _ |>.whiskerLeft _)
  rw [unit_whiskerRight_eq_comp foldAdjunction foldLeftAdjunction] at hc
  simp only [comp_whiskerRight, Category.assoc] at hc
  erw [loopCell_strand_comp, loopCell_strand_comp, loopCell_strand_comp, loopCell_strand_comp,
    loopCell_strand_comp, loopCell_strand_comp, loopCell_strand_comp] at hc
  have hp : ∀ {f g : tensorObj pairPt posPt ⟶ posPt} {η : f ⟶ g}, IsPastingOf cusps η →
      IsPastingOf cusps (loopCell ((insertState (wordState w) ◁ η) ▷ T)) :=
    fun h ↦
      ((((h.whiskerLeft _).whiskerRight _).tensor (.id (𝟙 negPt))).whiskerRight _).whiskerLeft _
  refine (exists_comp_conjugate (hp ?_) (hp ?_) ((hp ?_).comp (hp ?_)) hA hB).imp fun M h ↦
    ⟨h.1, hc.trans (isConjugate_pasting_comp (hp ?_) (isConjugate_pasting_comp (hp ?_) h.2))⟩
  all_goals repeat' constructor

/-- The inserted twists do not move the charts. -/
theorem loopCell_strandInsert (κ : evLeftHom ≅ coevHom ≫ tensorHom leftTwist (𝟙 negPt))
    (v : List Bool) :
    loopCell (strandInsert v) ≫
        (circleChart κ (twistPowers.chart twistChartRight twistChartLeft
          (false :: true :: v))).hom =
      (circleChart κ (twistPowers.chart twistChartRight twistChartLeft v)).hom ≫
        eqToHom (congrArg (fun q ↦
          universalData.circlePowers.circle universalData.adjLeft (q + 1))
          (IntPowers.degree_removePair (false) [] v).symm) := by
  have e : ∀ {p q : ℤ} (h : p = q),
      loopCell (eqToHom (congrArg twistPowers.pow h)) ≫ (circleComparison κ q).hom =
        (circleComparison κ p).hom ≫ eqToHom (congrArg (fun q ↦
          universalData.circlePowers.circle universalData.adjLeft (q + 1)) h) := by
    intro p q h
    subst h
    rw [show loopCell (eqToHom (congrArg twistPowers.pow (rfl : p = p))) = 𝟙 _ from
      inContext_id _ _ _ _, Category.id_comp]
    exact (Category.comp_id _).symm
  have hu : strandAdjunction.unit =
      (twistPowers.cancel twistChartRight twistChartLeft false).inv := by
    rw [← strandAdjunction_universalData]
    exact (congrArg Iso.inv universalData.cancel_strandPowers_false).symm
  have h := twistPowers.chart_removePair twistChartRight twistChartLeft false v []
  have hs : strandInsert v =
      (IntPowers.removePair (twistPowers.cancel twistChartRight twistChartLeft false) v []).inv :=
    (congrArg (fun t ↦ (λ_ _).inv ≫ t ▷ _ ≫ (α_ _ _ _).hom) hu).trans
      (Category.assoc _ _ _).symm
  have hφ : strandInsert v ≫
      (twistPowers.chart twistChartRight twistChartLeft (false :: true :: v)).hom =
      (twistPowers.chart twistChartRight twistChartLeft v).hom ≫
        eqToHom (congrArg twistPowers.pow (IntPowers.degree_removePair false [] v).symm) := by
    rw [hs, Iso.inv_comp_eq]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Iso.eq_comp_inv (eqToIso (congrArg twistPowers.pow
      (IntPowers.degree_removePair false [] v)))).2 h.symm
  change loopCell (strandInsert v) ≫ loopCell _ ≫ (circleComparison κ _).hom =
    (loopCell _ ≫ (circleComparison κ _).hom) ≫ _
  rw [← Category.assoc, ← loopCell_comp, hφ, loopCell_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (e (IntPowers.degree_removePair false [] v).symm)

end CobordismLow.FreeFramed
