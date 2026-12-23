/-
The merge of a cap and pants at the head carries the actions behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinMates
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinUnit
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitInserted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ElbowPrism
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts

/-!
# Merges at the head along actions

A factor slides past a cap and a cup as past their composite, naturally in that composite.  So a
cell from a cap and a cup to the identity commutes with the carried actions, and hence so does the
comparison of a cap with pants which it gives with the left unit, and likewise backward.

## Main results

* `Push.Forest.isNatural_capMu_carries`, `Push.Forest.isNatural_capSplit_carries`.
* `Push.Forest.isNatural_mergeHead`, `Push.Forest.isNatural_splitHead`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Behind a factor a cancelled pair of 1-cells is cancelled. -/
theorem compTensorLeft_cancel (x : M) {p q r s : M} (E : p ⟶ q) (L : q ⟶ r) (L' : r ⟶ q)
    (I : q ⟶ s) (η : L ≫ L' ≅ 𝟙 q) :
    (compTensorLeft x (E ≫ L) (L' ≫ I)).hom ≫ tensorHom₂ (𝟙 (𝟙 x))
        ((α_ E L (L' ≫ I)).hom ≫ E ◁ ((α_ L L' I).inv ≫ η.hom ▷ I ≫ (λ_ I).hom)) =
      (compTensorLeft x E L).inv ▷ _ ≫ _ ◁ (compTensorLeft x L' I).inv ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 x) E ◁ ((α_ _ _ _).inv ≫ ((compTensorLeft x L L').hom ≫
          tensorHom₂ (𝟙 (𝟙 x)) η.hom ≫ (tensorId x q).hom) ▷ _ ≫ (λ_ _).hom) ≫
            (compTensorLeft x E I).hom := by
  have split : ∀ {p q : M} {f g h : p ⟶ q} (y : f ⟶ g) (z : g ⟶ h),
      tensorHom₂ (𝟙 (𝟙 x)) (y ≫ z) = tensorHom₂ (𝟙 (𝟙 x)) y ≫ tensorHom₂ (𝟙 (𝟙 x)) z := by
    intro p q f g h y z
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have e₁ := compTensorLeft_assoc x E L (L' ≫ I)
  have e₂ := HomFunctor.compTensorLeft_natural_right x E
    ((α_ L L' I).inv ≫ η.hom ▷ I ≫ (λ_ I).hom)
  rw [← cancel_epi ((compTensorLeft x E L).hom ▷ tensorHom (𝟙 x) (L' ≫ I)), split,
    reassoc_of% e₁, ← e₂]
  simp only [hom_inv_whiskerRight_assoc]
  have e₃ : (compTensorLeft x L (L' ≫ I)).hom ≫ tensorHom₂ (𝟙 (𝟙 x))
      ((α_ L L' I).inv ≫ η.hom ▷ I ≫ (λ_ I).hom) =
      _ ◁ (compTensorLeft x L' I).inv ≫ (α_ _ _ _).inv ≫ ((compTensorLeft x L L').hom ≫
        tensorHom₂ (𝟙 (𝟙 x)) η.hom ≫ (tensorId x q).hom) ▷ _ ≫ (λ_ _).hom := by
    rw [← cancel_epi (_ ◁ (compTensorLeft x L' I).hom), ← cancel_epi (α_ _ _ _).hom,
      ← reassoc_of% compTensorLeft_assoc x L L' I, ← split, Iso.hom_inv_id_assoc, split,
      ← reassoc_of% HomFunctor.compTensorLeft_natural_left x η.hom I]
    have h := compTensorLeft_id_comp x I
    rw [← cancel_epi ((tensorId x q).hom ▷ tensorHom (𝟙 x) I), hom_inv_whiskerRight_assoc] at h
    rw [h]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← Bicategory.whiskerLeft_comp_assoc, e₃]
  simp only [Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight,
    associator_naturality_right_assoc]

variable {a : M} {m : tensorObj a a ⟶ a} {i : (unit : M) ⟶ a} {e : a ⟶ (unit : M)}

/-- A factor slides past a cap and a cup as past their composite. -/
theorem isCompatible_capCupSlide (c : M) :
    IsCompatible (BicatSquare.paste (capSlide e c) (cupSlide i c))
      (swapElbowSquare (e ≫ i) a c)
      (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (capCup i e c))
      (capCup i e (tensorObj a c)) := by
  let E := swapElbowSquare e a c
  let U := swapUnitSquare a c
  let U' : BicatSquare (tensorHom (𝟙 a) (leftUnitor c).inv) (leftUnitor (tensorObj a c)).inv
      (𝟙 (tensorObj a c)) (swapHead a (unit : M) c) := (unitInsertSquare a c).symm
  let I := swapElbowSquare i a c
  have k₀ := (((isCompatible_changeEnds
        (compTensorLeft a (tensorHom e (𝟙 c)) (leftUnitor c).hom) (Iso.refl _)
        (BicatSquare.paste E U)).paste
      (isCompatible_changeEnds
        (compTensorLeft a (leftUnitor c).inv (tensorHom i (𝟙 c))) (Iso.refl _)
        (BicatSquare.paste U' I))).symm.trans
      (isCompatible_paste_assoc E U (BicatSquare.paste U' I))).trans
    ((((isCompatible_paste_assoc U U' I).symm.trans
      (((isCompatible_swapUnitSquare_insert a c).pasteRight I).trans
        (isCompatible_id_paste I))).pasteLeft E).trans (swapElbowSquare_comp e i))
  dsimp only [capSlide, cupSlide]
  refine Eq.mp ?_ k₀
  congr 1
  · ext
    have key := compTensorLeft_cancel a (tensorHom e (𝟙 c)) (leftUnitor c).hom (leftUnitor c).inv
      (tensorHom i (𝟙 c)) (leftUnitor c).unit.symm
    change _ = (compTensorLeft a _ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a))
      ((α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ _ ▷ _ ≫ (λ_ _).hom) ≫
        (compTensorRight e i c).hom)
    rw [← Category.assoc (α_ (tensorHom e (𝟙 c)) _ _).hom, ← Category.comp_id (𝟙 (𝟙 a)),
      HomFunctor.tensorHom₂_comp, ← Category.assoc]
    rw [← whisker_exchange_assoc] at key
    refine Eq.trans ?_ (congrArg (· ≫ _) key.symm)
    simp
  · ext
    simp only [capCup, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp

/-- A factor slides past a doubled identity as past an identity. -/
theorem isNatural_swapElbowSquare_id (b x z : M) :
    IsNatural (u := swapHead x b z) (v := swapHead x b z)
      (swapElbowSquare (𝟙 b) x z).symm (BicatSquare.idSides (swapHead x b z))
      (tensorIso (Iso.refl _) (tensorId b z) ≪≫ tensorId x _).hom
      (tensorId b (tensorObj x z)).hom := by
  have e : (swapElbowSquare (𝟙 b) x z).symm =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl (𝟙 b)) (tensorId x z))
        (swapHeadNat (𝟙 x) (𝟙 b) (𝟙 z)) := by
    ext
    simp [swapElbowSquare]
  rw [e, swapHeadNat_id, BicatSquare.changeSides_changeSides]
  simp only [IsNatural]
  simp

/-- The slide past a composite is natural in it. -/
theorem swapElbowSquare_natural' {x p r z : M} {f g : p ⟶ r} (η : f ⟶ g) :
    IsNatural (u := swapHead x p z) (v := swapHead x r z)
      (swapElbowSquare f x z).symm (swapElbowSquare g x z).symm
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ η (𝟙 (𝟙 z)))) (tensorHom₂ η (𝟙 _)) := by
  have e : ∀ {p r : M} (f : p ⟶ r), (swapElbowSquare f x z).symm =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId x z))
        (swapHeadNat (𝟙 x) f (𝟙 z)) := fun f => by ext; simp [swapElbowSquare]
  rw [e, e]
  refine (swapHeadNat_natural (𝟙 (𝟙 x)) η (𝟙 (𝟙 z))).changeSides ?_ ?_
  · simp
  · simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [HomFunctor.tensorHom₂_id]

variable {X : M} (p : tensorObj a X ⟶ X)

/-- Composites of changed squares change the ends of the composite. -/
theorem comp_changeEnds {B : Type*} [Bicategory B] {a₀ b₀ a₁ b₁ a₂ b₂ : B} {u u' : a₀ ⟶ b₀}
    {v v' : a₁ ⟶ b₁} {w w' : a₂ ⟶ b₂} {f : a₀ ⟶ a₁} {g : b₀ ⟶ b₁} {f' : a₁ ⟶ a₂} {g' : b₁ ⟶ b₂}
    (P : u ≅ u') (Q : v ≅ v') (R : w ≅ w') (s : BicatSquare u v f g)
    (t : BicatSquare v w f' g') :
    BicatSquare.comp (BicatSquare.changeEnds P Q s) (BicatSquare.changeEnds Q R t) =
      BicatSquare.changeEnds P R (BicatSquare.comp s t) := by
  ext
  simp

/-- A cap and a cup carry a shifted action as their slide and squares do. -/
theorem capCarries_comp_cupCarries :
    (capCarries e p).comp (cupCarries i p) =
      BicatSquare.changeSides (compTensorLeft a (capHead e X) (cupHead i X)) (Iso.refl _)
        (BicatSquare.paste
          (BicatSquare.comp
            (Iso.symm (capSlide e X) :
              BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
                (capHead e (tensorObj a X)))
            (Iso.symm (cupSlide i X) :
              BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
                (cupHead i (tensorObj a X))))
          (BicatSquare.comp
            (Iso.symm (capHeadNat e p) :
              BicatSquare (tensorHom (𝟙 a) p) p (capHead e (tensorObj a X)) (capHead e X))
            (Iso.symm (cupHeadNat i p) :
              BicatSquare p (tensorHom (𝟙 a) p) (cupHead i (tensorObj a X)) (cupHead i X)))) := by
  dsimp only [capCarries, cupCarries, Carries.comp]
  rw [comp_changeEnds, ← BicatSquare.comp_paste]
  ext
  simp

/-- A cell from a cap and a cup commutes with the slide past them. -/
theorem isNatural_capMu_slide (μ : e ≫ i ⟶ 𝟙 a) (c : M) :
    IsNatural (u := swapHead a a c) (v := swapHead a a c)
      (BicatSquare.comp
        (Iso.symm (capSlide e c) :
          BicatSquare (swapHead a a c) (𝟙 (tensorObj a c)) (tensorHom (𝟙 a) (capHead e c))
            (capHead e (tensorObj a c)))
        (Iso.symm (cupSlide i c) :
          BicatSquare (𝟙 (tensorObj a c)) (swapHead a a c) (tensorHom (𝟙 a) (cupHead i c))
            (cupHead i (tensorObj a c))))
      (BicatSquare.idSides (swapHead a a c))
      ((compTensorLeft a _ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (capMu μ c) ≫ (tensorId a _).hom)
      (capMu μ (tensorObj a c)) := by
  have h₁ := (isCompatible_capCupSlide (i := i) (e := e) c).isNatural_symm
  rw [BicatSquare.paste_symm] at h₁
  have k := (h₁.trans (swapElbowSquare_natural' μ)).trans (isNatural_swapElbowSquare_id a a c)
  convert k using 1
  · change (compTensorLeft a _ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a))
        ((capCup i e c).hom ≫ tensorHom₂ μ (𝟙 (𝟙 c)) ≫ (tensorId a c).hom) ≫
          (tensorId a _).hom =
      (((compTensorLeft a _ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (capCup i e c).hom) ≫
          tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ μ (𝟙 (𝟙 c)))) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (tensorId a c).hom ≫ (tensorId a _).hom
    simp only [Category.assoc]
    rw [← reassoc_of% HomFunctor.tensorHom₂_comp, ← reassoc_of% HomFunctor.tensorHom₂_comp,
      Category.comp_id, Category.comp_id, Category.assoc]
  · simp [capMu]

/-- A cell from a cap and a cup respects the carried actions. -/
theorem isNatural_capMu_carries (μ : e ≫ i ⟶ 𝟙 a) :
    IsNatural ((capCarries e p).comp (cupCarries i p)) (Carries.id (shift p))
      (tensorHom₂ (𝟙 (𝟙 a)) (capMu μ X)) (capMu μ X) := by
  have h₁ := isNatural_capMu_slide μ (e := e) (i := i) X
  have h₂ := isNatural_symm_iff.2 (capMu_natural μ (i := i) (e := e) p)
  rw [BicatSquare.paste_symm, Canon.BicatSquare.id_symm] at h₂
  have k := h₁.paste h₂
  rw [BicatSquare.paste_idSides] at k
  rw [capCarries_comp_cupCarries]
  refine k.changeSides ?_ ?_
  · simp
  · simp

/-- A split into a cap and a cup commutes with the slide past them. -/
theorem isNatural_capSplit_slide (μ' : 𝟙 a ⟶ e ≫ i) (c : M) :
    IsNatural (u := swapHead a a c) (v := swapHead a a c)
      (BicatSquare.idSides (swapHead a a c))
      (BicatSquare.comp
        (Iso.symm (capSlide e c) :
          BicatSquare (swapHead a a c) (𝟙 (tensorObj a c)) (tensorHom (𝟙 a) (capHead e c))
            (capHead e (tensorObj a c)))
        (Iso.symm (cupSlide i c) :
          BicatSquare (𝟙 (tensorObj a c)) (swapHead a a c) (tensorHom (𝟙 a) (cupHead i c))
            (cupHead i (tensorObj a c))))
      ((tensorId a _).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) (capSplit μ' c) ≫ (compTensorLeft a _ _).inv)
      (capSplit μ' (tensorObj a c)) := by
  have h₁ := (isCompatible_capCupSlide (i := i) (e := e) c).isNatural_symm
  rw [BicatSquare.paste_symm] at h₁
  have k := ((isNatural_swapElbowSquare_id a a c).inv_cells.trans
    (swapElbowSquare_natural' μ')).trans h₁.inv_cells
  convert k using 1
  · change (tensorId a _).inv ≫ tensorHom₂ (𝟙 (𝟙 a))
        ((tensorId a c).inv ≫ tensorHom₂ μ' (𝟙 (𝟙 c)) ≫ (capCup i e c).inv) ≫
          (compTensorLeft a _ _).inv =
      (((tensorId a _).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) (tensorId a c).inv) ≫
          tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ μ' (𝟙 (𝟙 c)))) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (capCup i e c).inv ≫ (compTensorLeft a _ _).inv
    simp only [Category.assoc]
    rw [← reassoc_of% HomFunctor.tensorHom₂_comp, ← reassoc_of% HomFunctor.tensorHom₂_comp,
      Category.comp_id, Category.comp_id, Category.assoc]
  · simp [capSplit]

/-- A split into a cap and a cup respects the carried actions. -/
theorem isNatural_capSplit_carries (μ' : 𝟙 a ⟶ e ≫ i) :
    IsNatural (Carries.id (shift p)) ((capCarries e p).comp (cupCarries i p))
      (tensorHom₂ (𝟙 (𝟙 a)) (capSplit μ' X)) (capSplit μ' X) := by
  have h₁ := isNatural_capSplit_slide μ' (e := e) (i := i) X
  have h₂ := isNatural_symm_iff.2 (capSplit_natural μ' (i := i) (e := e) p)
  rw [BicatSquare.paste_symm, Canon.BicatSquare.id_symm] at h₂
  have k := h₁.paste h₂
  rw [BicatSquare.paste_idSides] at k
  rw [capCarries_comp_cupCarries]
  refine k.changeSides ?_ ?_
  · simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.symm_hom]
  · simp

/-- A natural cell in front of a carrying 1-morphism is natural. -/
theorem isNatural_whiskerRight_carries {Y Z : M} {p : tensorObj a X ⟶ X}
    {p' : tensorObj a Y ⟶ Y} {p'' : tensorObj a Z ⟶ Z} {G H : X ⟶ Y} {ψ : G ⟶ H}
    {e₁ : Carries p p' G} {e₂ : Carries p p' H}
    (h : IsNatural e₁ e₂ (tensorHom₂ (𝟙 (𝟙 a)) ψ) ψ) {F : Y ⟶ Z} (d : Carries p' p'' F) :
    IsNatural (e₁.comp d) (e₂.comp d) (tensorHom₂ (𝟙 (𝟙 a)) (ψ ▷ F)) (ψ ▷ F) := by
  refine (h.comp (BicatSquare.isNatural_refl d)).changeSides ?_ ?_
  · simp only [Bicategory.whiskerLeft_id, Category.comp_id]
    exact (HomFunctor.compTensorLeft_natural_left a ψ F).symm
  · simp

variable {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {c : M}
  {q : tensorObj a (tensorObj a c) ⟶ tensorObj a c}

/-- The merge of a cap and pants carries an action when the left unit respects it. -/
theorem isNatural_mergeHead (μ : e ≫ i ⟶ 𝟙 a) (J : Carries (shift q) q (pantsHead m c))
    (hJ : Respects (pantsLeftUnit l c) ((cupCarries i q).comp J) (Carries.id q)) :
    IsNatural (capCarries e q) J (tensorHom₂ (𝟙 (𝟙 a)) (mergeHead l μ c)) (mergeHead l μ c) := by
  have r := ((respects_rightUnitor (capCarries e q)).symm.trans
    (hJ.symm.whiskerLeft (capCarries e q))).trans
      (respects_assoc (capCarries e q) (cupCarries i q) J).symm
  have k := (IsNatural.trans r
    (isNatural_whiskerRight_carries (isNatural_capMu_carries q μ) J)).trans (respects_leftUnitor J)
  convert k using 1
  · simp only [mergeHead, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [mateForward, bicategoricalComp]
  · simp [mergeHead, mateForward, bicategoricalComp]

/-- The split of pants into a cap carries an action when the left unit respects it. -/
theorem isNatural_splitHead (μ' : 𝟙 a ⟶ e ≫ i) (J : Carries (shift q) q (pantsHead m c))
    (hJ : Respects (pantsLeftUnit l c) ((cupCarries i q).comp J) (Carries.id q)) :
    IsNatural J (capCarries e q) (tensorHom₂ (𝟙 (𝟙 a)) (splitHead l μ' c))
      (splitHead l μ' c) := by
  have r := ((respects_assoc (capCarries e q) (cupCarries i q) J).trans
    (hJ.whiskerLeft (capCarries e q))).trans (respects_rightUnitor (capCarries e q))
  have k := (IsNatural.trans (respects_leftUnitor J).symm
    (isNatural_whiskerRight_carries (isNatural_capSplit_carries q μ') J)).trans r
  convert k using 1
  · simp only [splitHead, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [mateBackward, bicategoricalComp]
  · simp [splitHead, mateBackward, bicategoricalComp]

end BordismPresentation.Push.Forest
