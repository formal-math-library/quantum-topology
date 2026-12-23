/-
A factor passes the right unit of pants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPantsPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitNatural

/-!
# A factor passes the right unit of pants

A factor in front of a cup merged from the right slides past the cup and past the pants, or waits
until they have disappeared.  These agree: between units they are structural cells, and both are
natural in the cup and in the pants.

## Main results

* `Push.Forest.rightUnitPassed_eq`: the two cells agree.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory BicategoricalCoherence
  BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {b b₁ b' b₁' x x₁ c X Y : M}

/-- A new second factor multiplied into the first disappears, for any right action. -/
abbrev rightUnitAt {i : unit ⟶ b'} {m : tensorObj b b' ⟶ b}
    (r : tensorHom (𝟙 b) i ≫ m ≅ (rightUnitor b).inv) (c : M) :
    tensorHom (𝟙 b) (cupHead i c) ≫ pantsAt m c ≅ 𝟙 (tensorObj b c) :=
  whiskerRightIso ((compTensorLeft b (leftUnitor c).inv (tensorHom i (𝟙 c))).symm ≪≫
      whiskerRightIso (tensorLeftUnitorInv b c) _) _ ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor b).hom (𝟙 c))
      (whiskerRightIso (associatorNatSecond b i c).symm
        ((associator b b' c).inv ≫ tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor b).hom (𝟙 c) ≫ tensorHom (tensorHom (𝟙 b) i) (𝟙 c))
      (whiskerRightIso (associator b b' c).unit.symm (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor b).hom (𝟙 c))
      (compTensorRight (tensorHom (𝟙 b) i) m c ≪≫ tensorIso r (Iso.refl _)) ≪⊗≫
    ((WeakInverse.ofEquivalence (rightUnitor b)).tensorRight c).unit.symm

/-- A factor slides past a cup merged from the right. -/
def rightUnitPassed (i : unit ⟶ b') (m : tensorObj b b' ⟶ b) (x c : M) :
    tensorHom (𝟙 x) (tensorHom (𝟙 b) (cupHead i c) ≫ pantsAt m c) ≫ swapHead x b c ≅
      swapHead x b c ≫
        tensorHom (𝟙 b) (cupHead i (tensorObj x c)) ≫ pantsAt m (tensorObj x c) :=
  whiskerRightIso (compTensorLeft x _ _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (pantsPassing m x c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫
      whiskerRightIso (swapHeadNat (𝟙 x) (𝟙 b) (cupHead i c)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (compTensorLeft b _ _ ≪≫
        tensorIso (Iso.refl _) ((cupPassing i x c).symm ≪≫ λ_ _))) _ ≪≫ α_ _ _ _

/-- A factor waits until a cup merged from the right has disappeared. -/
def rightUnitMoved {i : unit ⟶ b'} {m : tensorObj b b' ⟶ b}
    (r : tensorHom (𝟙 b) i ≫ m ≅ (rightUnitor b).inv) (x c : M) :
    tensorHom (𝟙 x) (tensorHom (𝟙 b) (cupHead i c) ≫ pantsAt m c) ≫ swapHead x b c ≅
      swapHead x b c ≫
        tensorHom (𝟙 b) (cupHead i (tensorObj x c)) ≫ pantsAt m (tensorObj x c) :=
  whiskerRightIso (tensorIso (Iso.refl _) (rightUnitAt r c) ≪≫ tensorId x _) _ ≪≫ λ_ _ ≪≫
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (rightUnitAt r (tensorObj x c)).symm

section Natural

variable {i : unit ⟶ b'} {m : tensorObj b b' ⟶ b} {i₁ : unit ⟶ b₁'}
  {m₁ : tensorObj b₁ b₁' ⟶ b₁} {f : b ⟶ b₁} {f' : b' ⟶ b₁'}
  (sI : BicatSquare i i₁ (𝟙 (unit : M)) f') (sM : BicatSquare m m₁ (tensorHom f f') f)
  {r : tensorHom (𝟙 b) i ≫ m ≅ (rightUnitor b).inv}
  {r₁ : tensorHom (𝟙 b₁) i₁ ≫ m₁ ≅ (rightUnitor b₁).inv}

/-- The right unit is natural along squares compatible with it. -/
theorem rightUnitAt_natural
    (hr : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) sI) sM)
      (rightUnitorNat f).mate r r₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (cupNat sI F)) (pantsNat sM F))
      (BicatSquare.id (tensorHom f F)) (rightUnitAt r X) (rightUnitAt r₁ Y) := by
  dsimp only [rightUnitAt, bicategoricalIsoComp, bicategoricalIso, WeakInverse.ofEquivalence,
    WeakInverse.tensorRight]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | exact isCompatible_compTensorRight _ _ _
      | exact (isCompatible_compTensorRight _ _ _).symm
      | exact tensorLeftUnitorInv_natural _ _
      | exact (isCompatible_associator_unit _ _ _).symm
      | exact (isCompatible_associatorNat_squares _ _ _).symm
      | exact hr.tensor (isCompatible_id_paste _)
      | exact hr.tensor (isCompatible_refl _)
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | exact isCompatible_paste_id _
      | exact (isCompatible_paste_id _).symm
    | exact isCompatible_paste_assoc _ _ _
    | exact ((isCompatible_tensor_id f F).symm.trans
        (((isCompatible_paste_mate (rightUnitorNat f)).symm.tensor (isCompatible_refl _)).trans
          (isCompatible_compTensorRight _ _ _).symm)).symm
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The squares of a cup merged from the right, along squares of the cup and the pants. -/
abbrev insertedNat (F : X ⟶ Y) :
    BicatSquare (tensorHom (𝟙 b) (cupHead i X) ≫ pantsAt m X)
      (tensorHom (𝟙 b₁) (cupHead i₁ Y) ≫ pantsAt m₁ Y) (tensorHom f F) (tensorHom f F) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (cupNat sI F)) (pantsNat sM F)

/-- The slide past a cup merged from the right is natural. -/
theorem rightUnitPassed_natural (g : x ⟶ x₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (insertedNat sI sM F))
        (swapHeadNat g f F))
      (BicatSquare.paste (swapHeadNat g f F) (insertedNat sI sM (tensorHom g F)))
      (rightUnitPassed i m x X) (rightUnitPassed i₁ m₁ x₁ Y) := by
  dsimp only [rightUnitPassed, insertedNat]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (pantsPassing_natural sM g F).symm
      | exact (cupPassing_natural sI g F).symm
      | exact isCompatible_swapHeadNat_squares _ _ _
      | exact isCompatible_id_paste _
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | apply IsCompatible.trans
      | apply IsCompatible.tensor
      | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The waiting factor is natural. -/
theorem rightUnitMoved_natural
    (hr : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) sI) sM)
      (rightUnitorNat f).mate r r₁) (g : x ⟶ x₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (insertedNat sI sM F))
        (swapHeadNat g f F))
      (BicatSquare.paste (swapHeadNat g f F) (insertedNat sI sM (tensorHom g F)))
      (rightUnitMoved r x X) (rightUnitMoved r₁ x₁ Y) := by
  dsimp only [rightUnitMoved, insertedNat]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact rightUnitAt_natural sI sM hr F
      | exact (rightUnitAt_natural sI sM hr (tensorHom g F)).symm
      | exact isCompatible_id_paste _
      | exact (isCompatible_paste_id _).symm
      | exact isCompatible_tensor_id _ _
      | apply IsCompatible.trans
      | apply IsCompatible.tensor
      | exact isCompatible_refl _

end Natural

/-- A right unit cell is a square from the one of a unit, compatible with it. -/
theorem isCompatible_rightUnit_target {i : unit ⟶ b'} {m : tensorObj b b' ⟶ b}
    (r : tensorHom (𝟙 b) i ≫ m ≅ (rightUnitor b).inv) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b))
          (Iso.refl _ : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i))
        (r ≪≫ (ρ_ _).symm :
          BicatSquare (rightUnitor b).inv m (tensorHom (𝟙 b) i) (𝟙 b)))
      (rightUnitorNat (𝟙 b)).mate
      (whiskerRightIso (tensorId b unit) (rightUnitor b).inv ≪≫ λ_ _) r := by
  have e : BicatSquare.tensor (BicatSquare.id (𝟙 b))
      (Iso.refl _ : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i) = Iso.refl _ := by
    ext
    change (tensorComp _ _ _ _).hom ≫
      tensorHom₂ ((ρ_ (𝟙 b)).hom ≫ (λ_ (𝟙 b)).inv) (𝟙 (𝟙 (unit : M) ≫ i)) ≫
        (tensorComp _ _ _ _).inv = 𝟙 _
    simp [HomFunctor.tensorHom₂_id]
  rw [e, SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_id',
      BicatSquare.mate_changeSides, BicatSquare.mate_idSides, BicatSquare.IsCompatible]
  dsimp [BicatSquare.paste, BicatSquare.changeSides, BicatSquare.idSides,
    whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Between units the two agree, as structural cells do. -/
theorem rightUnitPassed_unit (b x c : M) :
    rightUnitPassed (𝟙 (unit : M)) (rightUnitor b).inv x c =
      rightUnitMoved (whiskerRightIso (tensorId b unit) (rightUnitor b).inv ≪≫ λ_ _) x c := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim c fun t => cond t b x
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (rightUnitPassed (𝟙 unit) (rightUnitor (l (some true))).inv (l (some false)) (l none))
    (rightUnitMoved (whiskerRightIso (tensorId _ unit) (rightUnitor (l (some true))).inv ≪≫ λ_ _)
      (l (some false)) (l none))))

/-- **A factor slides past a cup merged from the right as it waits.** -/
theorem rightUnitPassed_eq {i : unit ⟶ b'} {m : tensorObj b b' ⟶ b}
    (r : tensorHom (𝟙 b) i ≫ m ≅ (rightUnitor b).inv) (x c : M) :
    rightUnitPassed i m x c = rightUnitMoved r x c := by
  let sI : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i := Iso.refl _
  let sM : BicatSquare (rightUnitor b).inv m (tensorHom (𝟙 b) i) (𝟙 b) := r ≪≫ (ρ_ _).symm
  have h := rightUnitPassed_natural sI sM (𝟙 x) (𝟙 c)
  rw [rightUnitPassed_unit] at h
  exact isCompatible_eq_snd (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId x _) h
    (rightUnitMoved_natural sI sM (isCompatible_rightUnit_target r) (𝟙 x) (𝟙 c))

end BordismPresentation.Push.Forest
