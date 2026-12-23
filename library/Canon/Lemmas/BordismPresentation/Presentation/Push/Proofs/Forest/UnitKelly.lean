/-
The left unit passes the associativity of pants at the head, and the two units agree.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BirthHead

/-!
# Units at the head

For pants at the head which satisfy the pentagon and the triangle, a new first factor multiplied
into a product disappears as it does multiplied into its first factor (Kelly's lemma), and on a
new cup the two units agree.

## Main definitions

* `Push.Forest.HeadPentagon`, `Push.Forest.HeadTriangle`: the laws at the head.

## Main results

* `Push.Forest.pantsAssoc_leftUnit`: Kelly's lemma.
* `Push.Forest.unitsAgree_of_laws`: the two units agree on a new cup.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {Z Y X W : B} {P : Y ⟶ Z} {P' PH : X ⟶ Y}
  {A : PH ≫ P ≅ P' ≫ P}

/-- A cell which disappears behind a cup and pants is trivial. -/
theorem eq_id_of_unit {x : B} {h : x ⟶ Z} {V : Z ⟶ Y} (R : V ≫ P ≅ 𝟙 Z) {δ : h ⟶ h}
    (e : δ ▷ (V ≫ P) = 𝟙 _) : δ = 𝟙 h := by
  have k : δ ▷ 𝟙 Z = 𝟙 _ := by
    have k' : h ◁ R.hom = h ◁ R.hom ≫ δ ▷ 𝟙 Z := by rw [whisker_exchange, e, Category.id_comp]
    exact ((cancel_epi (h ◁ R.hom)).1 (k'.symm.trans (Category.comp_id _).symm))
  calc δ = (ρ_ h).inv ≫ δ ▷ 𝟙 Z ≫ (ρ_ h).hom := by simp
    _ = 𝟙 h := by rw [k]; simp

/-- A square between units is compatible with its loop. -/
theorem isCompatible_loop {F : Y ⟶ Z} {u : Y ⟶ Y} {v : Z ⟶ Z} (s : BicatSquare u v F F)
    (K : u ≅ 𝟙 Y) (L : v ≅ 𝟙 Z) :
    IsCompatible s
      (BicatSquare.changeSides (Iso.refl F)
        ((ρ_ F).symm ≪≫ whiskerLeftIso F L.symm ≪≫ s ≪≫ whiskerRightIso K F ≪≫ λ_ F)
        (BicatSquare.id F)) K L := by
  simp only [IsCompatible, BicatSquare.changeSides, BicatSquare.id, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ F ◁ (L.hom ≫ L.inv) ⊗≫ (s.hom ≫ K.hom ▷ F) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Kelly's computation: the pentagon, the triangles and the naturality of the right unit. -/
theorem kelly {P'' PH' PP : W ⟶ X} {A' : PH' ≫ P' ≅ P'' ≫ P'} {Ab : PP ≫ PH ≅ PH' ≫ PH}
    {V : Y ⟶ X} {V' : X ⟶ W} {nb : PH ≫ V ≅ V' ≫ PP} {N : PP ≫ P' ≅ P'' ≫ PH}
    {R : V ≫ P' ≅ 𝟙 Y} {R' : V' ≫ P'' ≅ 𝟙 X} {Lb : V ≫ PH ≅ 𝟙 Y} {Lb' : V' ≫ PH' ≅ 𝟙 X}
    {ψ : PH ≅ PH}
    (hE : PP ◁ A.hom ≫ (BicatSquare.paste N A).hom = (BicatSquare.paste Ab A).hom ≫ A'.hom ▷ P)
    (hT : V ◁ A.hom ≫ (α_ _ _ _).inv ≫ R.hom ▷ P = (α_ _ _ _).inv ≫ Lb.hom ▷ P)
    (hT' : V' ◁ A'.hom ≫ (α_ _ _ _).inv ≫ R'.hom ▷ P' = (α_ _ _ _).inv ≫ Lb'.hom ▷ P')
    (hR : IsCompatible (BicatSquare.paste nb N) (BicatSquare.id PH) R' R)
    (hψ : IsCompatible (BicatSquare.paste nb Ab)
      (BicatSquare.changeSides (Iso.refl _) ψ (BicatSquare.id PH)) Lb' Lb) :
    ψ.hom ▷ P = 𝟙 _ := by
  simp only [IsCompatible, BicatSquare.paste, BicatSquare.id, BicatSquare.changeSides,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight, Category.id_comp] at hE hR hψ
  have hψ' : ψ.hom = 𝟙 _ ⊗≫ PH ◁ Lb.inv ⊗≫ nb.hom ▷ PH ⊗≫ V' ◁ Ab.hom ⊗≫
      Lb'.hom ▷ PH ⊗≫ 𝟙 _ := by
    calc ψ.hom = 𝟙 _ ⊗≫ PH ◁ (Lb.inv ≫ Lb.hom) ⊗≫ 𝟙 X ◁ ψ.hom ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ PH ◁ Lb.inv ⊗≫ (PH ◁ Lb.hom ≫ ((ρ_ PH).hom ≫ (λ_ PH).inv) ≫
          𝟙 X ◁ ψ.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hψ]; bicategory
  have hT₁ : Lb.inv ▷ P ≫ (α_ _ _ _).hom ≫ V ◁ A.hom ≫ (α_ _ _ _).inv =
      R.inv ▷ P := by
    rw [← cancel_mono (R.hom ▷ P)]
    simp only [Category.assoc, hT, Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
  have hT₂ : V' ◁ A'.inv ≫ (α_ _ _ _).inv ≫ Lb'.hom ▷ P' = (α_ _ _ _).inv ≫ R'.hom ▷ P' := by
    rw [← hT', whiskerLeft_inv_hom_assoc]
  calc ψ.hom ▷ P = 𝟙 _ ⊗≫ PH ◁ Lb.inv ▷ P ⊗≫ nb.hom ▷ (PH ≫ P) ⊗≫
        V' ◁ (Ab.hom ▷ P ⊗≫ PH' ◁ A.hom ⊗≫ A'.hom ▷ P) ⊗≫ V' ◁ A'.inv ▷ P ⊗≫
        (((V' ≫ PH') ◁ A.inv) ≫ Lb'.hom ▷ (PH ≫ P)) ⊗≫ 𝟙 _ := by
        rw [hψ']
        calc _ = 𝟙 _ ⊗≫ PH ◁ Lb.inv ▷ P ⊗≫ nb.hom ▷ (PH ≫ P) ⊗≫ V' ◁ Ab.hom ▷ P ⊗≫
              V' ◁ PH' ◁ (A.hom ≫ A.inv) ⊗≫ Lb'.hom ▷ (PH ≫ P) ⊗≫ 𝟙 _ := by
                rw [Iso.hom_inv_id]; bicategory
          _ = 𝟙 _ ⊗≫ PH ◁ Lb.inv ▷ P ⊗≫ nb.hom ▷ (PH ≫ P) ⊗≫ V' ◁ Ab.hom ▷ P ⊗≫
              V' ◁ PH' ◁ A.hom ⊗≫ V' ◁ (A'.hom ≫ A'.inv) ▷ P ⊗≫ V' ◁ PH' ◁ A.inv ⊗≫
                Lb'.hom ▷ (PH ≫ P) ⊗≫ 𝟙 _ := by
                rw [A'.hom_inv_id]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ PH ◁ Lb.inv ▷ P ⊗≫ nb.hom ▷ (PH ≫ P) ⊗≫
        V' ◁ (PP ◁ A.hom ⊗≫ N.hom ▷ P ⊗≫ P'' ◁ A.hom) ⊗≫
        (V' ◁ A'.inv ≫ (α_ _ _ _).inv ≫ Lb'.hom ▷ P') ▷ P ⊗≫ A.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      have hE' : Ab.hom ▷ P ⊗≫ PH' ◁ A.hom ⊗≫ A'.hom ▷ P =
          𝟙 _ ⊗≫ (PP ◁ A.hom ⊗≫ N.hom ▷ P ⊗≫ P'' ◁ A.hom) ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ (PP ◁ A.hom ≫ (α_ PP P' P).inv ≫ N.hom ▷ P ≫ (α_ P'' PH P).hom ≫
              P'' ◁ A.hom ≫ (α_ P'' P' P).inv) ⊗≫ 𝟙 _ := by rw [hE]; bicategory
          _ = _ := by bicategory
      rw [hE']; bicategory
    _ = 𝟙 _ ⊗≫ PH ◁ Lb.inv ▷ P ⊗≫ (nb.hom ▷ (PH ≫ P) ≫ (V' ≫ PP) ◁ A.hom) ⊗≫
        V' ◁ N.hom ▷ P ⊗≫ ((V' ≫ P'') ◁ A.hom ≫ R'.hom ▷ (P' ≫ P)) ⊗≫ A.inv ⊗≫ 𝟙 _ := by
      rw [hT₂]; bicategory
    _ = 𝟙 _ ⊗≫ PH ◁ (Lb.inv ▷ P ≫ (α_ _ _ _).hom ≫ V ◁ A.hom ≫ (α_ _ _ _).inv) ⊗≫
        nb.hom ▷ (P' ≫ P) ⊗≫ V' ◁ N.hom ▷ P ⊗≫
          R'.hom ▷ (PH ≫ P) ⊗≫ (A.hom ≫ A.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange R'.hom]; bicategory
    _ = 𝟙 _ ⊗≫ PH ◁ R.inv ▷ P ⊗≫ ((α_ PH V P').inv ≫ nb.hom ▷ P' ≫ (α_ V' PP P').hom ≫
          V' ◁ N.hom ≫ (α_ V' P'' PH).inv ≫ R'.hom ▷ PH) ▷ P ⊗≫ 𝟙 _ := by
      rw [hT₁, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ PH ◁ R.inv ▷ P ⊗≫
          (PH ◁ R.hom ≫ (ρ_ PH).hom ≫ (λ_ PH).inv) ▷ P ⊗≫ 𝟙 _ := by
      rw [hR]; bicategory
    _ = 𝟙 _ ⊗≫ PH ◁ (R.inv ≫ R.hom) ▷ P ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- On a new cup the two units differ by a cell which disappears behind pants. -/
theorem units_whiskerRight {U : Z ⟶ Y} {U' V : Y ⟶ X} {L : U ≫ P ≅ 𝟙 Z} {L' : U' ≫ P' ≅ 𝟙 Y}
    {R : V ≫ P' ≅ 𝟙 Y} {Lb : V ≫ PH ≅ 𝟙 Y} {nU : U ≫ U' ≅ U ≫ V} {nP : P ≫ U ≅ U' ≫ PH}
    (hK : P ◁ L.hom ≫ (BicatSquare.id P).hom = (BicatSquare.paste nP A).hom ≫ L'.hom ▷ P)
    (hT : V ◁ A.hom ≫ (α_ _ _ _).inv ≫ R.hom ▷ P = (α_ _ _ _).inv ≫ Lb.hom ▷ P)
    (hn : (α_ _ _ _).hom ≫ U ◁ nP.hom ≫ (α_ _ _ _).inv ≫ nU.hom ▷ PH ≫ (α_ _ _ _).hom ≫
      U ◁ Lb.hom ≫ (ρ_ U).hom = L.hom ▷ U ≫ (λ_ U).hom) :
    ((ρ_ U).inv ≫ U ◁ L'.inv ≫ (α_ _ _ _).inv ≫ nU.hom ▷ P' ≫ (α_ _ _ _).hom ≫
      U ◁ R.hom ≫ (ρ_ U).hom) ▷ P = 𝟙 _ := by
  simp only [BicatSquare.id, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at hK
  have hK' : L'.inv ▷ P ≫ (α_ _ _ _).hom ≫ U' ◁ A.inv =
      (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ L.inv ≫ (α_ _ _ _).inv ≫ nP.hom ▷ P ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono (U' ◁ A.hom ≫ (α_ _ _ _).inv ≫ L'.hom ▷ P)]
    simp only [Category.assoc] at hK ⊢
    rw [← hK]
    simp
  calc _ = 𝟙 _ ⊗≫ U ◁ L'.inv ▷ P ⊗≫ U ◁ U' ◁ (A.inv ≫ A.hom) ⊗≫ nU.hom ▷ (P' ≫ P) ⊗≫
        U ◁ R.hom ▷ P ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ U ◁ (L'.inv ▷ P ≫ (α_ _ _ _).hom ≫ U' ◁ A.inv) ⊗≫
        ((U ≫ U') ◁ A.hom ≫ nU.hom ▷ (P' ≫ P)) ⊗≫ U ◁ R.hom ▷ P ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ U ◁ P ◁ L.inv ⊗≫ U ◁ nP.hom ▷ P ⊗≫ nU.hom ▷ (PH ≫ P) ⊗≫
        U ◁ (V ◁ A.hom ≫ (α_ _ _ _).inv ≫ R.hom ▷ P) ⊗≫ 𝟙 _ := by
      rw [hK', whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ U ◁ P ◁ L.inv ⊗≫ ((α_ _ _ _).hom ≫ U ◁ nP.hom ≫ (α_ _ _ _).inv ≫
        nU.hom ▷ PH ≫ (α_ _ _ _).hom ≫ U ◁ Lb.hom ≫ (ρ_ U).hom) ▷ P ⊗≫ 𝟙 _ := by
      rw [hT]; bicategory
    _ = 𝟙 _ ⊗≫ ((U ≫ P) ◁ L.inv ≫ L.hom ▷ (U ≫ P)) ⊗≫ 𝟙 _ := by rw [hn]; bicategory
    _ = 𝟙 _ ⊗≫ (L.hom ≫ L.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)

/-- The left unit of the pants at the head, behind a further factor. -/
abbrev unitBehind (c : M) :
    tensorHom (𝟙 a) (cupHead i (tensorObj a c)) ≫ tensorHom (𝟙 a) (pantsHead m c) ≅
      𝟙 (tensorObj a (tensorObj a c)) :=
  compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (pantsLeftUnit l c) ≪≫ tensorId a _

/-- The triangle at the head: a new middle factor disappears by either unit. -/
def HeadTriangle (c : M) : Prop :=
  tensorHom (𝟙 a) (cupHead i (tensorObj a c)) ◁ (pantsAssoc α c).hom ≫ (α_ _ _ _).inv ≫
      (pantsRightUnit r (tensorObj a c)).hom ▷ pantsHead m c =
    (α_ _ _ _).inv ≫ (unitBehind l c).hom ▷ pantsHead m c

/-- The pentagon at the head: the associativity of pants carries its own squares. -/
def HeadPentagon (c : M) : Prop :=
  IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsAssoc α c))
      (pantsAssoc α c))
    (BicatSquare.paste (pantsHeadNat m (pantsHead m c)) (pantsAssoc α c))
    (pantsAssoc α (tensorObj a c)) (pantsAssoc α c)

variable {α l r}

/-- **Kelly's lemma at the head**: a new first factor multiplied into a product disappears as it
does multiplied into the first factor of the product. -/
theorem pantsAssoc_leftUnit {c : M} (hP : HeadPentagon α c) (hT : HeadTriangle α l r c)
    (hT' : HeadTriangle α l r (tensorObj a c)) :
    IsCompatible (BicatSquare.paste (cupHeadNat i (pantsHead m c)) (pantsAssoc α c))
      (BicatSquare.id (pantsHead m c)) (pantsLeftUnit l (tensorObj a c)) (pantsLeftUnit l c) := by
  let P := pantsHead m c
  let s := BicatSquare.paste (cupHeadNat i P) (pantsAssoc α c)
  let δ : P ≅ P := (ρ_ P).symm ≪≫ whiskerLeftIso P (pantsLeftUnit l c).symm ≪≫ s ≪≫
    whiskerRightIso (pantsLeftUnit l (tensorObj a c)) P ≪≫ λ_ P
  have h : IsCompatible s (BicatSquare.changeSides (Iso.refl P) δ (BicatSquare.id P))
      (pantsLeftUnit l (tensorObj a c)) (pantsLeftUnit l c) :=
    isCompatible_loop s _ _
  have ht : BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (BicatSquare.changeSides (Iso.refl P) δ (BicatSquare.id P)) =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl (𝟙 a)) δ)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.id P)) := by
    rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)), BicatSquare.tensor_changeSides,
      tensorIso_refl, BicatSquare.changeSides_refl]
  have hψ := (isCompatible_compTensorLeft (𝟙 a) (cupHeadNat i P) (pantsAssoc α c)).trans
    (((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor h).trans
      (ht ▸ (isCompatible_tensor_id (𝟙 a) P).changeSides (Iso.refl _)
        (tensorIso (Iso.refl (𝟙 a)) δ)))
  have key := kelly hP hT hT' (pantsRightUnit_natural r P) hψ
  have hn := cupHeadNat_natural (i := i) δ.hom
  have hδ : δ.hom = 𝟙 P := by
    refine eq_id_of_unit (pantsLeftUnit l c) ?_
    simp only [IsNatural] at hn
    have hn' : δ.hom ▷ cupHead i (tensorObj a c) = (cupHeadNat i P).hom ≫
        cupHead i (tensorObj a (tensorObj a c)) ◁ (tensorIso (Iso.refl (𝟙 a)) δ).hom ≫
          (cupHeadNat i P).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]; exact hn
    calc _ = (α_ _ _ _).inv ≫ (δ.hom ▷ cupHead i (tensorObj a c)) ▷ P ≫ (α_ _ _ _).hom := by
          simp [P]
      _ = 𝟙 _ ⊗≫ (cupHeadNat i P).hom ▷ P ⊗≫ cupHead i (tensorObj a (tensorObj a c)) ◁
            ((tensorIso (Iso.refl (𝟙 a)) δ).hom ▷ P) ⊗≫ (cupHeadNat i P).inv ▷ P ⊗≫ 𝟙 _ := by
          rw [hn']; bicategory
      _ = 𝟙 _ ⊗≫ ((cupHeadNat i P).hom ≫ (cupHeadNat i P).inv) ▷ P ⊗≫ 𝟙 _ := by
          rw [key]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hδ' : δ = Iso.refl P := Iso.ext hδ
  rw [hδ', BicatSquare.changeSides_refl] at h
  exact h

variable (l r) in
/-- The comparison of the two units on a new cup. -/
def unitsCell (c : M) : cupHead i c ≅ cupHead i c :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (pantsLeftUnit l c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cupHeadNat i (cupHead i c)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsRightUnit r c) ≪≫ ρ_ _

/-- The comparison of the two units is natural in what follows. -/
theorem unitsCell_natural {X Y : M} (F : X ⟶ Y) :
    IsCompatible (cupHeadNat i F) (cupHeadNat i F) (unitsCell l r X) (unitsCell l r Y) := by
  dsimp only [unitsCell]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (pantsLeftUnit_natural F l).symm
      | exact pantsRightUnit_natural r F
      | exact isCompatible_cupHeadNat_squares i (cupHeadNat i F)
      | exact (isCompatible_paste_id _).symm
      | exact isCompatible_paste_id _
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- On a new cup the two units agree, from the laws at the head in front of an object. -/
theorem cupHead_unitsAgree {c : M} (hP : HeadPentagon α c) (hT : HeadTriangle α l r c)
    (hT' : HeadTriangle α l r (tensorObj a c)) :
    cupHead i c ◁ (pantsRightUnit r c).hom =
      (α_ _ _ _).inv ≫ (cupHeadNat i (cupHead i c)).inv ▷ pantsHead m c ≫ (α_ _ _ _).hom ≫
        cupHead i c ◁ (pantsLeftUnit l c).hom := by
  let Z := tensorObj a c
  let U := cupHead i Z
  have hn : (α_ _ _ _).hom ≫ U ◁ (cupHeadNat i (pantsHead m c)).hom ≫ (α_ _ _ _).inv ≫
      (cupHeadNat i U).hom ▷ tensorHom (𝟙 a) (pantsHead m c) ≫ (α_ _ _ _).hom ≫
        U ◁ (unitBehind l c).hom ≫ (ρ_ U).hom =
      (pantsLeftUnit l c).hom ▷ U ≫ (λ_ U).hom := by
    have h := cupHeadNat_natural (i := i) (pantsLeftUnit l c).hom
    rw [cupHeadNat_comp, cupHeadNat_id] at h
    simp only [IsNatural, BicatSquare.changeSides, BicatSquare.comp, BicatSquare.idSides,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, id_whiskerRight, Category.id_comp,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h
    have h' := congrArg (fun η => η ≫ U ◁ (tensorId a Z).hom ≫ (ρ_ U).hom) h
    simp only [Category.assoc, U, Z, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id,
      Category.comp_id] at h'
    rw [h']
    simp only [unitBehind, Iso.trans_hom, Bicategory.whiskerLeft_comp, Category.assoc, U, Z]
    simp
  have h' : (unitsCell l r Z).hom ▷ pantsHead m c = 𝟙 _ := by
    simp only [unitsCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    exact units_whiskerRight (pantsAssoc_leftUnit hP hT hT') hT hn
  have hN := unitsCell_natural (l := l) (r := r) (cupHead i c)
  have hV : (unitsCell l r c).hom ▷ tensorHom (𝟙 a) (cupHead i c) =
      (cupHeadNat i (cupHead i c)).inv ≫ cupHead i c ◁ (unitsCell l r Z).hom ≫
        (cupHeadNat i (cupHead i c)).hom := by
    rw [Iso.eq_inv_comp]; exact Eq.symm hN
  have hδ : (unitsCell l r c).hom = 𝟙 _ := by
    refine eq_id_of_unit (pantsRightUnit r c) ?_
    calc _ = (α_ _ _ _).inv ≫
          ((unitsCell l r c).hom ▷ tensorHom (𝟙 a) (cupHead i c)) ▷ pantsHead m c ≫
            (α_ _ _ _).hom := by simp
      _ = 𝟙 _ ⊗≫ (cupHeadNat i (cupHead i c)).inv ▷ pantsHead m c ⊗≫
            cupHead i c ◁ ((unitsCell l r Z).hom ▷ pantsHead m c) ⊗≫
              (cupHeadNat i (cupHead i c)).hom ▷ pantsHead m c ⊗≫ 𝟙 _ := by
          rw [hV]; bicategory
      _ = 𝟙 _ ⊗≫ ((cupHeadNat i (cupHead i c)).inv ≫ (cupHeadNat i (cupHead i c)).hom) ▷
            pantsHead m c ⊗≫ 𝟙 _ := by rw [h']; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [unitsCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hδ
  rw [← cancel_mono (ρ_ (cupHead i c)).hom]
  rw [← cancel_epi ((ρ_ (cupHead i c)).inv ≫ cupHead i c ◁ (pantsLeftUnit l c).inv ≫
    (α_ _ _ _).inv ≫ (cupHeadNat i (cupHead i c)).hom ▷ pantsHead m c ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc]
  rw [hδ]
  simp

/-- **The two units agree on a new cup**, from the pentagon and the triangle at the head. -/
theorem unitsAgree_of_laws (hP : ∀ q, HeadPentagon α (slots a q))
    (hT : ∀ q, HeadTriangle α l r (slots a q)) : UnitsAgree l r :=
  fun q => cupHead_unitsAgree (hP q) (hT q) (hT (q + 1))

end BordismPresentation.Push.Forest
