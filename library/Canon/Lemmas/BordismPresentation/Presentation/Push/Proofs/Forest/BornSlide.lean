/-
A factor slides past a cell born at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ClosedNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Brackets

/-!
# A born cell slides past a factor

A factor slides past a cup followed by a cap as past their composite on the unit, and past an
identity of the unit trivially.  So the slides carry a cell born at the head behind the factor to
the one born in front of it, and a cup followed by a cap carries every action to itself along the
born cell.

## Main results

* `Push.Forest.bornCell_slide`: a born cell behind a factor and in front of it.
* `Push.Forest.bornCell_carries`, `Push.Forest.dyingCell_carries`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Image

variable {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C] (F : B ⥤ᵖ C) {x y z : B}
  {L : x ⟶ z} {R : z ⟶ x} {g g₁ : z ⟶ z} {I : z ⟶ y} {E : y ⟶ z} (t : g ≅ 𝟙 z)
  (ε : L ≫ R ≅ 𝟙 x) (k : I ≫ E ≅ g₁)

/-- The image of a cell born between an equivalence and its inverse. -/
theorem map₂_born (η : g ⟶ g₁) :
    (whiskerLeftIso (F.map L)
          (whiskerRightIso (F.map₂Iso t ≪≫ F.mapId z) _ ≪≫ λ_ _) ≪≫
        ((F.mapComp L R).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId x)).inv ≫
      F.map L ◁ F.map₂ η ▷ F.map R ≫
        ((whiskerRightIso (F.mapComp L I) _ ≪≫ whiskerLeftIso _ (F.mapComp E R)) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
            whiskerRightIso ((F.mapComp I E).symm ≪≫ F.map₂Iso k) _)).inv =
    (F.mapId x).inv ≫
      F.map₂ ((whiskerLeftIso L (whiskerRightIso t R ≪≫ λ_ R) ≪≫ ε).inv ≫ L ◁ η ▷ R ≫
        (α_ _ _ _ ≪≫ whiskerLeftIso L ((α_ _ _ _).symm ≪≫ whiskerRightIso k R)).inv) ≫
      (F.mapComp (L ≫ I) (E ≫ R)).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [map₂_associator_inv, map₂_leftUnitor_inv]

/-- The image of a cell dying between an equivalence and its inverse. -/
theorem map₂_dying (η : g₁ ⟶ g) :
    ((whiskerRightIso (F.mapComp L I) _ ≪≫ whiskerLeftIso _ (F.mapComp E R)) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
            whiskerRightIso ((F.mapComp I E).symm ≪≫ F.map₂Iso k) _)).hom ≫
      F.map L ◁ F.map₂ η ▷ F.map R ≫
        (whiskerLeftIso (F.map L)
            (whiskerRightIso (F.map₂Iso t ≪≫ F.mapId z) _ ≪≫ λ_ _) ≪≫
          ((F.mapComp L R).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId x)).hom =
    (F.mapComp (L ≫ I) (E ≫ R)).inv ≫
      F.map₂ ((α_ _ _ _ ≪≫ whiskerLeftIso L ((α_ _ _ _).symm ≪≫ whiskerRightIso k R)).hom ≫
        L ◁ η ▷ R ≫ (whiskerLeftIso L (whiskerRightIso t R ≪≫ λ_ R) ≪≫ ε).hom) ≫
      (F.mapId x).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [map₂_associator_inv]

end Image

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

/-- A factor slides past an inserted unit trivially. -/
abbrev insertedUnit (a X : M) :
    BicatSquare (tensorHom (𝟙 a) (leftUnitor X).inv) (leftUnitor (tensorObj a X)).inv
      (𝟙 (tensorObj a X)) (swapHead a unit X) :=
  λ_ _ ≪≫ (leftUnitorInvSwapHead a X).symm

/-- A factor slides past a 1-cell of the unit at the head. -/
abbrev slideClosed (x : (unit : M) ⟶ unit) (a X : M) :=
  BicatSquare.paste (insertedUnit a X)
    (BicatSquare.paste (swapElbowSquare x a X) (swapUnitSquare a X))

/-- The slide past the identity of the middle is the identity square. -/
theorem isCompatible_swapElbowId (a X : M) :
    IsCompatible (swapElbowSquare (𝟙 (unit : M)) a X) (BicatSquare.id (swapHead a unit X))
      (tensorIso (Iso.refl (𝟙 a)) (tensorId unit X) ≪≫ tensorId a (tensorObj unit X))
      (tensorId unit (tensorObj a X)) := by
  simp only [IsCompatible, swapElbowSquare]
  rw [swapHeadNat_id]
  generalize swapHead a (unit : M) X = S
  generalize tensorId a (tensorObj unit X) = J, tensorId unit (tensorObj a X) = K,
    tensorIso (Iso.refl (𝟙 a)) (tensorId unit X) = I
  have e : tensorHom₂ (𝟙 (𝟙 (unit : M))) (tensorId a X).inv ≫
      tensorHom₂ (𝟙 (𝟙 (unit : M))) (tensorId a X).hom = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp]
    simp [HomFunctor.tensorHom₂_id]
  dsimp [BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
  simp
  erw [← Bicategory.whiskerLeft_comp_assoc, e, Bicategory.whiskerLeft_id, Category.id_comp]

/-- The squares of an inserted and a removed unit cancel. -/
theorem isCompatible_insertedUnit (a X : M) :
    IsCompatible
      (BicatSquare.paste
        (insertedUnit a X) (swapUnitSquare a X))
      (BicatSquare.id (𝟙 (tensorObj a X)))
      (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor X))).counit
      (leftUnitor (tensorObj a X)).counit := by
  have hz := isZigzag_tensorLeft_inv a (leftUnitor X)
  unfold IsCompatible insertedUnit swapUnitSquare swapHeadLeftUnitor
  generalize WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor X)) = W at hz ⊢
  obtain ⟨ω, κ⟩ := W
  simp only [IsZigzag, Iso.symm_hom] at hz
  generalize leftUnitorInvSwapHead a X = μ
  generalize (leftUnitor (tensorObj a X)).counit = ε
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  let F := tensorHom (𝟙 a) (leftUnitor X).hom
  let K := tensorHom (𝟙 a) (leftUnitor X).inv
  let S := swapHead a (unit : M) X
  let A := (leftUnitor (tensorObj a X)).hom
  let A' := (leftUnitor (tensorObj a X)).inv
  have hz' : (ρ_ K).inv ≫ K ◁ ω.hom ≫ (α_ K F K).inv ≫ κ.hom ▷ K ≫ (λ_ K).hom = 𝟙 K := by
    rw [hz]
    simp [F, K]
  symm
  calc
    _ = 𝟙 _ ⊗≫ μ.inv ▷ A ⊗≫ K ◁ ω.hom ▷ (S ≫ A) ⊗≫
          ((K ≫ F) ◁ (μ.hom ▷ A ⊗≫ ε.hom) ≫ κ.hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
      dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ μ.inv ▷ A ⊗≫
          ((ρ_ K).inv ≫ K ◁ ω.hom ≫ (α_ K F K).inv ≫ κ.hom ▷ K ≫ (λ_ K).hom) ▷ (S ≫ A) ⊗≫
            μ.hom ▷ A ⊗≫ ε.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ (μ.inv ≫ μ.hom) ▷ A ⊗≫ ε.hom ⊗≫ 𝟙 _ := by
      rw [hz']; dsimp only [F, K, S, A, A']; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [F, K, S, A, A']; bicategory

/-- A factor slides past the identity of the unit trivially. -/
theorem isCompatible_slideClosed_id (a X : M) :
    IsCompatible (slideClosed (𝟙 (unit : M)) a X) (BicatSquare.id (𝟙 (tensorObj a X)))
      (whiskerLeftIso (tensorHom (𝟙 a) (leftUnitor X).inv)
          (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) (tensorId unit X) ≪≫
            tensorId a (tensorObj unit X)) _ ≪≫ λ_ _) ≪≫
        (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor X))).counit)
      (closedUnit (tensorObj a X)) :=
  ((((isCompatible_swapElbowId a X).pasteRight _).trans
    (isCompatible_id_paste _)).pasteLeft _).trans (isCompatible_insertedUnit a X)

variable (i : unit ⟶ a) (e : a ⟶ unit)

/-- The slides past a cup and a cap are the slide past their composite. -/
theorem isCompatible_cupCapSlide (X : M) :
    IsCompatible (BicatSquare.paste (cupSlide i X) (capSlide e X)) (slideClosed (i ≫ e) a X)
      ((whiskerRightIso (compTensorLeft a _ _).symm _ ≪≫
          whiskerLeftIso _ (compTensorLeft a _ _).symm) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorLeft a _ _ ≪≫
            tensorIso (Iso.refl (𝟙 a)) (compTensorRight i e X)) _))
      (cupCap i e (tensorObj a X)) := by
  have h := ((BicatSquare.isCompatible_changeEnds (compTensorLeft a (leftUnitor X).inv
        (tensorHom i (𝟙 X))) (Iso.refl _)
        (BicatSquare.paste (insertedUnit a X) (swapElbowSquare i a X))).symm.paste
      (BicatSquare.isCompatible_changeEnds (compTensorLeft a (tensorHom e (𝟙 X))
        (leftUnitor X).hom) (Iso.refl _)
        (BicatSquare.paste (swapElbowSquare e a X) (swapUnitSquare a X))).symm).trans
    ((isCompatible_paste_assoc _ _ _).trans
      (((isCompatible_paste_assoc _ _ _).symm.trans
        ((swapElbowSquare_comp (x := a) (z := X) i e).pasteRight _)).pasteLeft _))
  convert h using 1
  rfl
  ext
  simp [cupCap]

/-- The slide past a 1-cell of the unit is natural in it. -/
theorem slideClosed_natural {x y : (unit : M) ⟶ unit} (η : x ⟶ y) (a X : M) :
    𝟙 (tensorObj a X) ◁ (leftUnitor (tensorObj a X)).inv ◁
          tensorHom₂ η (𝟙 (𝟙 (tensorObj a X))) ▷ (leftUnitor (tensorObj a X)).hom ≫
        (slideClosed y a X).hom =
      (slideClosed x a X).hom ≫
        (tensorHom (𝟙 a) (leftUnitor X).inv ◁
          tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ η (𝟙 (𝟙 X))) ▷
            tensorHom (𝟙 a) (leftUnitor X).hom) ▷ 𝟙 _ := by
  have hE : ∀ z : (unit : M) ⟶ unit, swapElbowSquare z a X =
      (BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl z) (tensorId a X))
        (swapHeadNat (𝟙 a) z (𝟙 X))).symm := fun z => by ext; simp [swapElbowSquare]
  have hn : BicatSquare.IsNatural (swapElbowSquare x a X).symm (swapElbowSquare y a X).symm
      (tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ η (𝟙 (𝟙 X))))
      (tensorHom₂ η (𝟙 (𝟙 (tensorObj a X)))) := by
    rw [hE, hE]
    refine (swapHeadNat_natural (𝟙 (𝟙 a)) η (𝟙 (𝟙 X))).changeSides ?_ ?_
    · simp
    · simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
      erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
      simp [HomFunctor.tensorHom₂_id]
  rw [← isNatural_symm_iff]
  simp only [BicatSquare.paste_symm]
  have k := (isNatural_refl (insertedUnit a X).symm).comp
    (hn.comp (isNatural_refl (swapUnitSquare a X).symm))
  simpa using k

variable {i e}

/-- The slides carry a born cell behind a factor to the one in front of it. -/
theorem bornCell_slide (ν : 𝟙 (unit : M) ⟶ i ≫ e) (X : M) :
    𝟙 (tensorObj a X) ◁ bornCell ν (tensorObj a X) ≫
        (BicatSquare.paste (cupSlide i X) (capSlide e X)).hom =
      (BicatSquare.id (𝟙 (tensorObj a X))).hom ≫
        ((tensorId a X).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) (bornCell ν X) ≫
          (compTensorLeft a (cupHead i X) (capHead e X)).inv) ▷ 𝟙 _ := by
  have h₁ := (isCompatible_slideClosed_id a X).symm
  have h₂ := (isCompatible_cupCapSlide i e X).symm
  have hA := slideClosed_natural ν a X
  have hm := map₂_born (SymmetricMonoidalHomomorphism.leftTensoring a) (tensorId unit X)
    (leftUnitor X).counit (compTensorRight i e X) (tensorHom₂ ν (𝟙 (𝟙 X)))
  simp only [leftTensoring_mapId] at hm
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq] at h₁ h₂
  simp only [IsCompatible, Iso.symm_hom] at h₁ h₂
  simp only [bornCell, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [h₂, reassoc_of% hA, reassoc_of% h₁, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (fun z => _ ≫ z ▷ _)
    (hm.trans (by rw [SymmetricMonoidalHomomorphism.compTensorLeft_eq]; rfl))

/-- The slides carry a dying cell in front of a factor to the one behind it. -/
theorem dyingCell_slide (ν : i ≫ e ⟶ 𝟙 (unit : M)) (X : M) :
    𝟙 (tensorObj a X) ◁ dyingCell ν (tensorObj a X) ≫ (BicatSquare.id (𝟙 (tensorObj a X))).hom =
      (BicatSquare.paste (cupSlide i X) (capSlide e X)).hom ≫
        ((compTensorLeft a (cupHead i X) (capHead e X)).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (dyingCell ν X) ≫ (tensorId a X).hom) ▷ 𝟙 _ := by
  have h₁ := isCompatible_slideClosed_id a X
  have h₂ := isCompatible_cupCapSlide i e X
  have hA := slideClosed_natural ν a X
  have hm := map₂_dying (SymmetricMonoidalHomomorphism.leftTensoring a) (tensorId unit X)
    (leftUnitor X).counit (compTensorRight i e X) (tensorHom₂ ν (𝟙 (𝟙 X)))
  simp only [leftTensoring_mapId] at hm
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq] at h₁ h₂
  simp only [IsCompatible] at h₁ h₂
  simp only [dyingCell, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [h₁, reassoc_of% hA, reassoc_of% h₂, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (fun z => _ ≫ z ▷ _)
    (hm.trans (by rw [SymmetricMonoidalHomomorphism.compTensorLeft_eq]; rfl))

variable {X : M} (p : tensorObj a X ⟶ X)

/-- The identity squares of an action are those of carrying by the identity. -/
theorem isCompatible_idPast :
    IsCompatible
      (BicatSquare.paste (BicatSquare.id (𝟙 (tensorObj a X))).symm (BicatSquare.id p).symm)
      (BicatSquare.idSides p) (λ_ p) (λ_ p) := by
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A cup followed by a cap carries an action to itself along a born cell. -/
theorem bornCell_carries (ν : 𝟙 (unit : M) ⟶ i ≫ e) :
    BicatSquare.IsNatural (Carries.id p) ((cupCarries i p).comp (capCarries e p))
      (tensorHom₂ (𝟙 (𝟙 a)) (bornCell ν X)) (bornCell ν X) := by
  have h₁ := isNatural_symm_iff.2 (bornCell_slide (a := a) ν X)
  have h₂ := isNatural_symm_iff.2 (bornCell_natural ν p)
  have h := h₁.paste h₂
  simp only [BicatSquare.paste_symm] at h
  rw [BicatSquare.comp_paste] at h
  exact (h.congr (isCompatible_idPast p)
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp
      (BicatSquare.isCompatible_changeEnds _ _ _))).changeSides
    (by simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]) (by simp)

/-- A cup followed by a cap carries an action to itself along a dying cell. -/
theorem dyingCell_carries (ν : i ≫ e ⟶ 𝟙 (unit : M)) :
    BicatSquare.IsNatural ((cupCarries i p).comp (capCarries e p)) (Carries.id p)
      (tensorHom₂ (𝟙 (𝟙 a)) (dyingCell ν X)) (dyingCell ν X) := by
  have h₁ := isNatural_symm_iff.2 (dyingCell_slide (a := a) ν X)
  have h₂ := isNatural_symm_iff.2 (dyingCell_natural ν p)
  have h := h₁.paste h₂
  simp only [BicatSquare.paste_symm] at h
  rw [BicatSquare.comp_paste] at h
  exact (h.congr
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp
      (BicatSquare.isCompatible_changeEnds _ _ _)) (isCompatible_idPast p)).changeSides
    (by simp) (by simp)

end BordismPresentation.Push.Forest
