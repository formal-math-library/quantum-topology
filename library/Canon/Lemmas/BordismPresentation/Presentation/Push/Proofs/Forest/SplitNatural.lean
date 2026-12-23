/-
Splitting at the head is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ClosedNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitNatural

/-!
# Splittings are natural

A cell from the identity to a cap followed by a cup, applied at the head, is natural in what
follows.  Behind a slot and followed by the right unit, it carries pants and a cap to two caps,
naturally.

## Main definitions

* `Push.Forest.capSplit`, `Push.Forest.joinSplit`.

## Main results

* `Push.Forest.capSplit_natural`, `Push.Forest.joinSplit_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Cells

variable {B : Type*} [Bicategory B] {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : B} {g₀ : Y₀ ⟶ Z₀} {g₁ : Y₁ ⟶ Z₁}
  {g₂ : Y₂ ⟶ Z₂} {P : Y₂ ⟶ Y₁} {D : Y₂ ⟶ Y₁} {T : Y₂ ⟶ Y₁} {U : Y₁ ⟶ Y₂} {C : Y₁ ⟶ Y₀}
  {P' : Z₂ ⟶ Z₁} {D' : Z₂ ⟶ Z₁} {T' : Z₂ ⟶ Z₁} {U' : Z₁ ⟶ Z₂} {C' : Z₁ ⟶ Z₀}

/-- A split, a cancellation and a comparison carry one composite to another. -/
abbrev splitCell (θ : 𝟙 Y₂ ⟶ T ≫ U) (r : U ≫ P ≅ 𝟙 Y₁) (n : T ≫ C ≅ D ≫ C) : P ≫ C ⟶ D ≫ C :=
  𝟙 (P ≫ C) ⊗≫ θ ▷ (P ≫ C) ⊗≫ T ◁ r.hom ▷ C ⊗≫ n.hom

/-- Cells natural past squares, composed behind 1-cells, are natural past them. -/
theorem split_natural_eq (p : BicatSquare P P' g₂ g₁) (d : BicatSquare D D' g₂ g₁)
    (t : BicatSquare T T' g₂ g₁) (u : BicatSquare U U' g₁ g₂) (c : BicatSquare C C' g₁ g₀)
    {θ : 𝟙 Y₂ ⟶ T ≫ U} {θ' : 𝟙 Z₂ ⟶ T' ≫ U'} {r : U ≫ P ≅ 𝟙 Y₁} {r' : U' ≫ P' ≅ 𝟙 Z₁}
    {n : T ≫ C ≅ D ≫ C} {n' : T' ≫ C' ≅ D' ≫ C'}
    (hθ : g₂ ◁ θ' ≫ (BicatSquare.paste t u).hom = (BicatSquare.id g₂).hom ≫ θ ▷ g₂)
    (hr : IsCompatible (BicatSquare.paste u p) (BicatSquare.id g₁) r r')
    (hn : IsCompatible (BicatSquare.paste t c) (BicatSquare.paste d c) n n') :
    g₂ ◁ splitCell θ' r' n' ≫ (BicatSquare.paste d c).hom =
      (BicatSquare.paste p c).hom ≫ splitCell θ r n ▷ g₀ := by
  simp only [IsCompatible, BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at hθ hr hn ⊢
  dsimp only [splitCell]
  calc
    _ = 𝟙 _ ⊗≫ g₂ ◁ θ' ▷ (P' ≫ C') ⊗≫ g₂ ◁ T' ◁ r'.hom ▷ C' ⊗≫
          (g₂ ◁ n'.hom ≫ (α_ _ _ _).inv ≫ d.hom ▷ C' ≫ (α_ _ _ _).hom ≫ D ◁ c.hom ≫
            (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g₂ ◁ θ' ▷ (P' ≫ C') ⊗≫
          ((g₂ ≫ T') ◁ r'.hom ▷ C' ≫ t.hom ▷ (𝟙 Z₁ ≫ C')) ⊗≫
            T ◁ c.hom ⊗≫ n.hom ▷ g₀ ⊗≫ 𝟙 _ := by
      rw [hn]; bicategory
    _ = 𝟙 _ ⊗≫ g₂ ◁ θ' ▷ (P' ≫ C') ⊗≫ t.hom ▷ U' ▷ (P' ≫ C') ⊗≫
          T ◁ (g₁ ◁ r'.hom ≫ (ρ_ g₁).hom ≫ (λ_ g₁).inv) ▷ C' ⊗≫
            T ◁ c.hom ⊗≫ n.hom ▷ g₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫
          (g₂ ◁ θ' ≫ (α_ _ _ _).inv ≫ t.hom ▷ U' ≫ (α_ _ _ _).hom ≫ T ◁ u.hom ≫
            (α_ _ _ _).inv) ▷ (P' ≫ C') ⊗≫ T ◁ U ◁ p.hom ▷ C' ⊗≫
            T ◁ r.hom ▷ g₁ ▷ C' ⊗≫ T ◁ c.hom ⊗≫ n.hom ▷ g₀ ⊗≫ 𝟙 _ := by
      rw [hr]; bicategory
    _ = 𝟙 _ ⊗≫ (θ ▷ (g₂ ≫ P') ≫ (T ≫ U) ◁ p.hom) ▷ C' ⊗≫
            T ◁ (r.hom ▷ (g₁ ≫ C') ≫ 𝟙 Y₁ ◁ c.hom) ⊗≫ n.hom ▷ g₀ ⊗≫ 𝟙 _ := by
      rw [hθ]; bicategory
    _ = 𝟙 _ ⊗≫ p.hom ▷ C' ⊗≫ (θ ▷ (P ≫ g₁ ≫ C') ≫ (T ≫ U) ◁ P ◁ c.hom) ⊗≫
            T ◁ r.hom ▷ C ▷ g₀ ⊗≫ n.hom ▷ g₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Cells

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {e : a ⟶ unit}

/-- A cap followed by a cup commutes with what follows as their composite does. -/
theorem isCompatible_capCup {c c' : M} (h : c ⟶ c') :
    IsCompatible (BicatSquare.paste (capHeadNat e h) (cupHeadNat i h))
      (elbowExchangeSquare (e ≫ i) h) (capCup i e c) (capCup i e c') := by
  dsimp only [capCup, cupHeadNat, capHeadNat]
  repeat' first
    | exact isCompatible_elbowComp _ _ _
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_paste_mate _
      | exact (isCompatible_paste_mate _).symm
      | exact isCompatible_id_paste _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- A cell to a cap followed by a cup, at the head. -/
def capSplit (μ' : 𝟙 a ⟶ e ≫ i) (c : M) : 𝟙 (tensorObj a c) ⟶ capHead e c ≫ cupHead i c :=
  (tensorId a c).inv ≫ tensorHom₂ μ' (𝟙 (𝟙 c)) ≫ (capCup i e c).inv

/-- A split at the head is natural in what follows. -/
theorem capSplit_natural (μ' : 𝟙 a ⟶ e ≫ i) {c c' : M} (h : c ⟶ c') :
    tensorHom (𝟙 a) h ◁ capSplit μ' c' ≫
        (BicatSquare.paste (capHeadNat e h) (cupHeadNat i h)).hom =
      (BicatSquare.id (tensorHom (𝟙 a) h)).hom ≫ capSplit μ' c ▷ tensorHom (𝟙 a) h := by
  have hη : IsNatural (BicatSquare.idSides (𝟙 a)).symm (BicatSquare.idSides (e ≫ i)).symm
      μ' μ' := by
    rw [isNatural_symm_iff]
    simp [idSides]
  have ht := hη.tensor (isNatural_refl (BicatSquare.id h).symm)
  rw [← BicatSquare.tensor_symm, ← BicatSquare.tensor_symm, isNatural_symm_iff] at ht
  have h₁ := (isCompatible_elbowId (b := a) h).symm
  have h₂ := (isCompatible_capCup (i := i) (e := e) h).symm
  simp only [IsCompatible, Iso.symm_hom] at h₁ h₂
  simp only [capSplit, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [h₂, reassoc_of% ht, reassoc_of% h₁]

variable (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv) (μ' : 𝟙 a ⟶ e ≫ i)

/-- A split behind a slot. -/
def splitBehind (c : M) :
    𝟙 (tensorObj a (tensorObj a c)) ⟶
      tensorHom (𝟙 a) (capHead e c) ≫ tensorHom (𝟙 a) (cupHead i c) :=
  (tensorId a (tensorObj a c)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) (capSplit μ' c) ≫
    (compTensorLeft a _ _).inv

/-- A split behind a slot is natural in what follows. -/
theorem splitBehind_natural {c c' : M} (h : c ⟶ c') :
    tensorHom (𝟙 a) (tensorHom (𝟙 a) h) ◁ splitBehind μ' c' ≫
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capHeadNat e h))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i h))).hom =
      (BicatSquare.id (tensorHom (𝟙 a) (tensorHom (𝟙 a) h))).hom ≫
        splitBehind μ' c ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) h) := by
  have hs := (isNatural_symm_iff (s := BicatSquare.id (tensorHom (𝟙 a) h))
    (t := BicatSquare.paste (capHeadNat e h) (cupHeadNat i h))).2 (capSplit_natural μ' h)
  have ht := (isNatural_refl (BicatSquare.id (𝟙 a)).symm).tensor hs
  rw [← BicatSquare.tensor_symm, ← BicatSquare.tensor_symm, isNatural_symm_iff] at ht
  have h₁ := (isCompatible_tensor_id (𝟙 a) (tensorHom (𝟙 a) h)).symm
  have h₂ := (isCompatible_compTensorLeft (𝟙 a) (capHeadNat e h) (cupHeadNat i h)).symm
  simp only [IsCompatible, Iso.symm_hom] at h₁ h₂
  simp only [splitBehind, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [h₂, reassoc_of% ht, reassoc_of% h₁]

/-- Pants and a cap carried to two caps by a split of the older slot. -/
def joinSplit (c : M) :
    pantsHead m c ≫ capHead e c ⟶ capHead e (tensorObj a c) ≫ capHead e c :=
  splitCell (splitBehind μ' c) (pantsRightUnit r c) (capHeadNat e (capHead e c))

/-- A split of the older slot under pants is natural in what follows. -/
theorem joinSplit_natural {c c' : M} (h : c ⟶ c') :
    tensorHom (𝟙 a) (tensorHom (𝟙 a) h) ◁ joinSplit r μ' c' ≫
        (BicatSquare.paste (capHeadNat e (tensorHom (𝟙 a) h)) (capHeadNat e h)).hom =
      (BicatSquare.paste (pantsHeadNat m h) (capHeadNat e h)).hom ≫ joinSplit r μ' c ▷ h :=
  split_natural_eq (pantsHeadNat m h) (capHeadNat e (tensorHom (𝟙 a) h))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capHeadNat e h))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i h)) (capHeadNat e h)
    (splitBehind_natural μ' h) (pantsRightUnit_natural r h)
    (isCompatible_capHeadNat_squares e (capHeadNat e h))

end BordismPresentation.Push.Forest
