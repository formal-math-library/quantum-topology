/-
Cells of closed 1-cells at the head are natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Heads

/-!
# Closed 1-cells at the head

A 1-cell of the unit applied at the head commutes with what follows it, naturally in the 1-cell.
An identity applied at the head is an identity and a cup followed by a cap is their composite
applied at the head, both compatibly with these squares.  So a cell from the identity of the unit
to `u ≫ e` gives at the head a cell natural in what follows.

## Main definitions

* `Push.Forest.closedSquare`, `Push.Forest.closedUnit`, `Push.Forest.bornCell`,
  `Push.Forest.dyingCell`.

## Main results

* `Push.Forest.bornCell_natural`, `Push.Forest.dyingCell_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

/-- A closed 1-cell at the head commutes with what follows it. -/
abbrev closedSquare (x : (unit : M) ⟶ unit) {c c' : M} (h : c ⟶ c') :
    BicatSquare ((leftUnitor c).inv ≫ tensorHom x (𝟙 c) ≫ (leftUnitor c).hom)
      ((leftUnitor c').inv ≫ tensorHom x (𝟙 c') ≫ (leftUnitor c').hom) h h :=
  BicatSquare.paste (leftUnitorNat h).mate
    (BicatSquare.paste (elbowExchangeSquare x h) (leftUnitorNat h))

/-- The square of an identity at the head is an identity square. -/
theorem isCompatible_elbowId {b c c' : M} (h : c ⟶ c') :
    IsCompatible (elbowExchangeSquare (𝟙 b) h) (BicatSquare.id (tensorHom (𝟙 b) h))
      (tensorId b c) (tensorId b c') := by
  dsimp only [elbowExchangeSquare]
  rw [← BicatSquare.id_id]
  exact isCompatible_tensor_id _ _

/-- The squares of two 1-cells at the head give that of their composite. -/
theorem isCompatible_elbowComp {b d r c c' : M} (f : b ⟶ d) (g : d ⟶ r) (h : c ⟶ c') :
    IsCompatible (BicatSquare.paste (elbowExchangeSquare f h) (elbowExchangeSquare g h))
      (elbowExchangeSquare (f ≫ g) h) (compTensorRight f g c) (compTensorRight f g c') := by
  dsimp only [elbowExchangeSquare]
  rw [← BicatSquare.paste_idSides]
  exact isCompatible_compTensorRight _ _ _

/-- An identity at the head is an identity. -/
def closedUnit (c : M) :
    (leftUnitor c).inv ≫ tensorHom (𝟙 (unit : M)) (𝟙 c) ≫ (leftUnitor c).hom ≅ 𝟙 c :=
  whiskerLeftIso _ (whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _) ≪≫ (leftUnitor c).counit

/-- The identity at the head commutes with what follows as the identity does. -/
theorem isCompatible_closedUnit {c c' : M} (h : c ⟶ c') :
    IsCompatible (closedSquare (𝟙 unit) h) (BicatSquare.id h) (closedUnit c) (closedUnit c') := by
  dsimp only [closedUnit]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_id_paste _
      | exact isCompatible_mate_paste _
      | exact isCompatible_elbowId _
      | apply IsCompatible.trans

variable (i : unit ⟶ a) (e : a ⟶ unit)

/-- A cup followed by a cap commutes with what follows as their composite does. -/
theorem isCompatible_cupCap {c c' : M} (h : c ⟶ c') :
    IsCompatible (BicatSquare.paste (cupHeadNat i h) (capHeadNat e h))
      (closedSquare (i ≫ e) h) (cupCap i e c) (cupCap i e c') := by
  dsimp only [cupCap, cupHeadNat, capHeadNat]
  repeat' first
    | exact isCompatible_elbowComp _ _ _
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | apply IsCompatible.trans
      | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

variable {i e}

/-- A cell between closed 1-cells applied at the head is natural in what follows. -/
theorem isNatural_closedSquare {x x' : (unit : M) ⟶ unit} (η : x ⟶ x') {c c' : M} (h : c ⟶ c') :
    h ◁ (leftUnitor c').inv ◁ tensorHom₂ η (𝟙 (𝟙 c')) ▷ (leftUnitor c').hom ≫
        (closedSquare x' h).hom =
      (closedSquare x h).hom ≫
        ((leftUnitor c).inv ◁ tensorHom₂ η (𝟙 (𝟙 c)) ▷ (leftUnitor c).hom) ▷ h := by
  have hη : IsNatural (BicatSquare.idSides x).symm (BicatSquare.idSides x').symm η η := by
    rw [isNatural_symm_iff]
    simp [idSides]
  have ht := hη.tensor (isNatural_refl (BicatSquare.id h).symm)
  rw [← BicatSquare.tensor_symm, ← BicatSquare.tensor_symm] at ht
  have k := (isNatural_refl (leftUnitorNat h).mate.symm).comp
    (ht.comp (isNatural_refl (leftUnitorNat h).symm))
  rw [← isNatural_symm_iff]
  simp only [BicatSquare.paste_symm]
  simpa using k

/-- A cell born at the head. -/
def bornCell (ν : 𝟙 (unit : M) ⟶ i ≫ e) (c : M) : 𝟙 c ⟶ cupHead i c ≫ capHead e c :=
  (closedUnit c).inv ≫
    (leftUnitor c).inv ◁ tensorHom₂ ν (𝟙 (𝟙 c)) ▷ (leftUnitor c).hom ≫ (cupCap i e c).inv

/-- A cell dying at the head. -/
def dyingCell (ν : i ≫ e ⟶ 𝟙 (unit : M)) (c : M) : cupHead i c ≫ capHead e c ⟶ 𝟙 c :=
  (cupCap i e c).hom ≫
    (leftUnitor c).inv ◁ tensorHom₂ ν (𝟙 (𝟙 c)) ▷ (leftUnitor c).hom ≫ (closedUnit c).hom

/-- A cell born at the head is natural in what follows. -/
theorem bornCell_natural (ν : 𝟙 (unit : M) ⟶ i ≫ e) {c c' : M} (h : c ⟶ c') :
    h ◁ bornCell ν c' ≫ (BicatSquare.paste (cupHeadNat i h) (capHeadNat e h)).hom =
      (BicatSquare.id h).hom ≫ bornCell ν c ▷ h := by
  have hA := isNatural_closedSquare ν h
  have h₁ := (isCompatible_closedUnit h).symm
  have h₂ := (isCompatible_cupCap i e h).symm
  simp only [IsCompatible, Iso.symm_hom] at h₁ h₂
  simp only [bornCell, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at hA ⊢
  rw [h₂, reassoc_of% hA, reassoc_of% h₁]

/-- A cell dying at the head is natural in what follows. -/
theorem dyingCell_natural (ν : i ≫ e ⟶ 𝟙 (unit : M)) {c c' : M} (h : c ⟶ c') :
    h ◁ dyingCell ν c' ≫ (BicatSquare.id h).hom =
      (BicatSquare.paste (cupHeadNat i h) (capHeadNat e h)).hom ≫ dyingCell ν c ▷ h := by
  have hA := isNatural_closedSquare ν h
  have h₁ := isCompatible_closedUnit h
  have h₂ := isCompatible_cupCap i e h
  simp only [IsCompatible] at h₁ h₂
  simp only [dyingCell, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at hA ⊢
  rw [h₁, reassoc_of% hA, reassoc_of% h₂]

end BordismPresentation.Push.Forest
