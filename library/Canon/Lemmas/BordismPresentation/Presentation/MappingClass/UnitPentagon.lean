/-
The pentagon of a pseudomonoid at a unit on the third of four inputs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PastedSquares
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# The pentagon at a unit

For a product `m` with associator and unitors, the pentagon at a unit on the third of four
inputs is, by the triangle equation at two of them, an equation between the associator on the
first three inputs and the right unitor of the product.

## Main results

* `BordismPresentation.MappingClass.pentagon_rightUnit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Unit

variable {M : Type*} [Bicategory M] (C : MonoidalBicategory M) {A : M}
  (u : C.tensorUnit.unit ⟶ A) (m : C.tensorObj A A ⟶ A)

/-- A product passes a 1-cell at the second input. -/
abbrev passSquare :
    C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ≫ C.tensorHom m (𝟙 A) ≅
      C.tensorHom m (𝟙 C.tensorUnit.unit) ≫ C.tensorHom (𝟙 A) u :=
  C.tensorNat (whiskerRightIso (C.tensorIdIso A A) m ≪≫ λ_ m ≪≫ (ρ_ m).symm) (idNat u)

/-- An identity square tensored with a 1-cell. -/
theorem tensor_id_square :
    (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A))).inv =
      (C.tensorIdIso C.tensorUnit.unit A).hom ▷ C.tensorHom u (𝟙 A) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        C.tensorHom u (𝟙 A) ◁ (C.tensorIdIso A A).inv := by
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
    TensorAssociator.tensorHom, idNat, tensorator]
  rw [show ((λ_ u).hom ≫ (ρ_ u).inv ×ₘ 𝟙 (𝟙 A ≫ 𝟙 A)) =
      (λ_ (u ×ₘ 𝟙 A : ((_, _) : M × M) ⟶ (_, _))).hom ≫ (ρ_ (u ×ₘ 𝟙 A)).inv from
    Prod.ext rfl (by simp [unitors_equal])]
  exact map₂_unitors C.tensor (u ×ₘ 𝟙 A)

/-- A unit at the middle input contracted. -/
abbrev leftContract (lu : C.tensorHom u (𝟙 A) ≫ m ≅ C.tensorUnit.lApp A) :
    C.tensorHom (𝟙 A) (C.tensorHom u (𝟙 A)) ≫ C.tensorHom (𝟙 A) m ≅
      C.tensorHom (𝟙 A) (C.tensorUnit.lApp A) :=
  tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) lu

/-- The same, after a product. -/
abbrev leftContractPair (lu : C.tensorHom u (𝟙 A) ≫ m ≅ C.tensorUnit.lApp A) :
    C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) (C.tensorHom u (𝟙 A)) ≫
        C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) m ≅
      C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) (C.tensorUnit.lApp A) :=
  tensorator C.tensor _ _ _ _ ≪≫
    C.tensorHomIso (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (λ_ (𝟙 A))) lu

/-- The unit at the middle input past a product. -/
theorem leftContract_slide (lu : C.tensorHom u (𝟙 A) ≫ m ≅ C.tensorUnit.lApp A) :
    𝟙 (C.tensorHom m (C.tensorHom (𝟙 C.tensorUnit.unit) (𝟙 A)) ≫ _) ⊗≫
      C.tensorHom m (C.tensorHom (𝟙 C.tensorUnit.unit) (𝟙 A)) ◁ (leftContract C u m lu).inv ⊗≫
      (C.tensorNat (whiskerRightIso (C.tensorIdIso A A) m ≪≫ λ_ m ≪≫ (ρ_ m).symm)
        (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A)))).inv ▷ C.tensorHom (𝟙 A) m ⊗≫
      C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) (C.tensorHom u (𝟙 A)) ◁
        (C.tensorInterchange₂ m m).hom ⊗≫
      (leftContractPair C u m lu).hom ▷ C.tensorHom m (𝟙 A) ⊗≫
      (C.tensorHomIso (C.tensorIdIso A A) (Iso.refl (C.tensorUnit.lApp A))).hom ▷
        C.tensorHom m (𝟙 A) =
    (C.tensorNat (idNat m) (C.tensorUnit.lNat (𝟙 A))).hom := by
  let e := C.tensorHom (𝟙 A) (𝟙 A)
  let ι := C.tensorIdIso A A
  let sm : (m ×ₘ e) ≫ (𝟙 A ×ₘ m) ⟶ (e ×ₘ m) ≫ (m ×ₘ 𝟙 A) :=
    ((ρ_ m).hom ≫ (λ_ m).inv ≫ ι.inv ▷ m) ×ₘ (ι.hom ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv)
  have hc : mapSquare C.tensor sm = (C.tensorInterchange₂ m m).hom := by
    have h' : sm = (𝟙 m ×ₘ ι.hom) ▷ (𝟙 A ×ₘ m) ≫
        (((ρ_ m).hom ≫ (λ_ m).inv) ×ₘ ((λ_ m).hom ≫ (ρ_ m).inv)) ≫
          (ι.inv ×ₘ 𝟙 m) ▷ (m ×ₘ 𝟙 A) := by
      apply Prod.ext <;> simp [sm, e]
    rw [h']
    simp only [mapSquare, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Category.assoc]
    simp [e, ι, tensorator, TensorAssociator.tensorInterchange₂,
      TensorAssociator.tensorInterchange, TensorAssociator.tensorHomIso]
  let e₁ : e ≫ e ⟶ 𝟙 (C.tensorObj A A) :=
    (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (λ_ (𝟙 A)) ≪≫ ι).hom
  have he₁ : e₁ = ι.hom ▷ e ≫ (λ_ e).hom ≫ ι.hom := by
    have := C.tensor.map₂_left_unitor (𝟙 A ×ₘ 𝟙 A)
    simp only [e₁, Iso.trans_hom, TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom]
    erw [this]
    simp [e, ι, tensorator, TensorAssociator.tensorIdIso]
  have hs := tensor_id_square C u (A := A)
  have hl : (C.tensorUnit.lNat (𝟙 A)).hom = (C.tensorIdIso C.tensorUnit.unit A).hom ▷
      C.tensorUnit.lApp A ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    refine (Pseudofunctor.StrongTrans.naturality_id_hom C.tensorUnit.leftUnitor.hom A).trans ?_
    have h : C.tensor.map₂Iso ((Bicategory.Prod.sectR C.tensorUnit.unit M).mapId A) =
        Iso.refl _ := Iso.ext (C.tensor.map₂_id _)
    simp [TensorUnit.lApp, TensorAssociator.tensorIdIso, h]
    erw [Iso.refl_trans, whiskerLeft_id, Category.comp_id]
    rfl
  rw [← hc]
  refine Eq.trans ?_ (mapped_flat C.tensor
    (H := (m ×ₘ C.tensorHom (𝟙 C.tensorUnit.unit) (𝟙 A)))
    (F := (𝟙 A ×ₘ C.tensorHom u (𝟙 A))) (n' := (𝟙 A ×ₘ m))
    (l₁ := (𝟙 A ×ₘ C.tensorUnit.lApp A)) (P' := (e ×ₘ C.tensorHom u (𝟙 A)))
    (g₅ := (m ×ₘ e)) (g₆ := (e ×ₘ m)) (n := (m ×ₘ 𝟙 A))
    (l₇ := (𝟙 (C.tensorObj A A) ×ₘ C.tensorUnit.lApp A))
    (Iso.prod (λ_ (𝟙 A)) lu)
    ((whiskerRightIso ι m ≪≫ λ_ m ≪≫ (ρ_ m).symm).inv ×ₘ
      (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A))).inv) sm (e₁ ×ₘ lu.hom)
    ((idNat m).hom ×ₘ (C.tensorUnit.lNat (𝟙 A)).hom) ?_)
  · have hσ : mapSquare C.tensor ((whiskerRightIso ι m ≪≫ λ_ m ≪≫ (ρ_ m).symm).inv ×ₘ
          (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A))).inv) =
        (C.tensorNat (whiskerRightIso ι m ≪≫ λ_ m ≪≫ (ρ_ m).symm)
          (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A)))).inv := by
      simp [mapSquare, TensorAssociator.tensorNat, tensorator, TensorAssociator.tensorHomIso]
    have hp : (C.tensor.mapComp (e ×ₘ C.tensorHom u (𝟙 A)) (e ×ₘ m)).inv ≫
          C.tensor.map₂ (e₁ ×ₘ lu.hom) =
        (leftContractPair C u m lu).hom ≫
          (C.tensorHomIso (C.tensorIdIso A A) (Iso.refl (C.tensorUnit.lApp A))).hom := by
      simp only [leftContractPair, e₁, tensorator, TensorAssociator.tensorHomIso,
        Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
        Category.assoc, ← PrelaxFunctor.map₂_comp]
      congr 2
      apply Prod.ext <;> simp [ι]
    erw [hσ, hp]
    simp [bicategoricalComp, e, ι, leftContract, tensorator, TensorAssociator.tensorHomIso]
  · apply Prod.ext
    · simp [sm, he₁, idNat, e, ι]
      generalize C.tensorIdIso A A = ι'
      calc _ = 𝟙 _ ⊗≫ ι'.inv ▷ m ⊗≫
            ((C.tensorHom (𝟙 A) (𝟙 A) ◁ ι'.inv ≫ ι'.hom ▷ C.tensorHom (𝟙 A) (𝟙 A)) ▷ m) ⊗≫
            ι'.hom ▷ m ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (ι'.inv ≫ ι'.hom) ▷ m ⊗≫ (ι'.inv ≫ ι'.hom) ▷ m ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    · simp [sm, hs, hl, e, ι]
      generalize C.tensorIdIso C.tensorUnit.unit A = ι'
      calc _ = 𝟙 _ ⊗≫ (C.tensorHom (𝟙 C.tensorUnit.unit) (𝟙 A) ◁ lu.inv ≫
            ι'.hom ▷ (C.tensorHom u (𝟙 A) ≫ m)) ⊗≫ lu.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ ι'.hom ▷ C.tensorUnit.lApp A ⊗≫ (lu.inv ≫ lu.hom) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable (α : C.tensorHom m (𝟙 A) ≫ m ≅ C.assocApp A A A ≫ C.tensorHom (𝟙 A) m ≫ m)
  (lu : C.tensorHom u (𝟙 A) ≫ m ≅ C.tensorUnit.lApp A)
  (q : C.tensorHom (𝟙 A) u ≫ m ≅ C.tensorUnit.rApp A)

/-- A unit at the last input contracted. -/
abbrev rightContract :
    C.tensorHom (𝟙 A) (C.tensorHom (𝟙 A) u) ≫ C.tensorHom (𝟙 A) m ≅
      C.tensorHom (𝟙 A) (C.tensorUnit.rApp A) :=
  tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) q

/-- A unit at the second input contracted, before a further input. -/
abbrev rightContractFirst : C.tensorHom (C.tensorHom (𝟙 A) u) (𝟙 A) ≫ C.tensorHom m (𝟙 A) ≅
    C.tensorHom (C.tensorUnit.rApp A) (𝟙 A) :=
  tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso q (λ_ (𝟙 A))

/-- A unit at the middle input contracted through the associator. -/
abbrev unitFirst : C.tensorHom (C.tensorHom (𝟙 A) u) (𝟙 A) ≫ C.assocApp A A A ≫
      C.tensorHom (𝟙 A) m ≅ C.tensorHom (C.tensorUnit.rApp A) (𝟙 A) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (C.assocNat (𝟙 A) u (𝟙 A)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (C.assocApp A C.tensorUnit.unit A) (leftContract C u m lu) ≪≫
      C.twoUnitors.middleApp A A

/-- The triangle equation at a unit. -/
theorem unitFirst_spec
    (ht : Pseudomonoid.TriangleLaw C.twoUnitors m u α lu q) :
    C.tensorHom (C.tensorHom (𝟙 A) u) (𝟙 A) ◁ α.hom ⊗≫ (unitFirst C u m lu).hom ▷ m =
      𝟙 _ ⊗≫ (rightContractFirst C u m q).hom ▷ m := by
  have el : ((C.tensorCompLeft A (C.tensorHom u (𝟙 A)) m).symm ≪≫
      C.tensorHomIso (Iso.refl (𝟙 A)) lu) = leftContract C u m lu := by
    ext
    simp [leftContract, TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso,
      tensorator, ← PrelaxFunctor.map₂_comp]
  have er : ((C.tensorCompRight (C.tensorHom (𝟙 A) u) m A).symm ≪≫
      C.tensorHomIso q (Iso.refl (𝟙 A))) = rightContractFirst C u m q := by
    ext
    simp [rightContractFirst, TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso,
      tensorator, ← PrelaxFunctor.map₂_comp]
  unfold Pseudomonoid.TriangleLaw at ht
  rw [el, er] at ht
  rw [← ht]
  simp only [unitFirst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The pentagon after a unit at the third of four inputs. -/
theorem pentagon_rightUnit (hp : Pseudomonoid.PentagonLaw C.pentagonator m α)
    (ht : Pseudomonoid.TriangleLaw C.twoUnitors m u α lu q) :
    𝟙 (C.tensorHom (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u) (𝟙 A) ≫
        C.tensorHom (C.tensorHom m (𝟙 A)) (𝟙 A) ≫ C.tensorHom m (𝟙 A) ≫ m) ⊗≫
      C.tensorHom (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u) (𝟙 A) ◁
        (C.tensorRightIso₂₃ α A).hom ▷ m ⊗≫
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (C.tensorNat (C.assocNat (𝟙 A) (𝟙 A) u) (idNat (𝟙 A))) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (C.tensorHom (C.assocApp A A C.tensorUnit.unit) (𝟙 A))
          (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (rightContract C u m q) (λ_ (𝟙 A))) ≪≫
        (tensorator C.tensor _ _ _ _ ≪≫
          C.tensorHomIso (C.twoUnitors.rightApp A A) (λ_ (𝟙 A)))).hom ▷
            (C.tensorHom m (𝟙 A) ≫ m) ⊗≫
      𝟙 (C.tensorHom (C.tensorUnit.rApp (C.tensorObj A A)) (𝟙 A) ≫ C.tensorHom m (𝟙 A) ≫ m) =
    𝟙 _ ⊗≫ (C.tensorNat (passSquare C u m) (Iso.refl (𝟙 A ≫ 𝟙 A))).hom ▷
        (C.tensorHom m (𝟙 A) ≫ m) ⊗≫
      C.tensorHom (C.tensorHom m (𝟙 C.tensorUnit.unit)) (𝟙 A) ◁
        (rightContractFirst C u m q).hom ▷ m ⊗≫
      (C.tensorNat (C.tensorUnit.rNat m) (idNat (𝟙 A))).hom ▷ m ⊗≫ 𝟙 _ := by
  refine pentagon_unit α (C.tensorRightIso₂₃ α A) (C.assocNat (𝟙 A) m (𝟙 A))
    (C.tensorLeftIso₂₃ A α) (C.pentagonator.app A A A A) (C.assocNat m (𝟙 A) (𝟙 A))
    (C.tensorInterchange₂ m m) (C.assocNat (𝟙 A) (𝟙 A) m)
    (rightContractFirst C u m q) (unitFirst C u m lu)
    (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (rightContractFirst C u m q))
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (C.tensorNat (idNat (𝟙 A)) (C.assocNat (𝟙 A) u (𝟙 A))) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (C.tensorHom (𝟙 A) (C.assocApp A C.tensorUnit.unit A))
        (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (leftContract C u m lu)) ≪≫
      (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (C.twoUnitors.middleApp A A)))
    (C.tensorNat (passSquare C u m) (Iso.refl (𝟙 A ≫ 𝟙 A)))
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (C.tensorNat (C.assocNat (𝟙 A) (𝟙 A) u) (idNat (𝟙 A))) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (C.assocNat (𝟙 A) (C.tensorHom (𝟙 A) u) (𝟙 A)) ≪≫ (α_ _ _ _).symm)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (C.assocNat (C.tensorHom (𝟙 A) (𝟙 A)) u (𝟙 A)) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (leftContractPair C u m lu ≪≫
        C.tensorHomIso (C.tensorIdIso A A) (Iso.refl (C.tensorUnit.lApp A))) ≪≫
      C.twoUnitors.middleApp (C.tensorObj A A) A)
    _ _ hp (unitFirst_spec C u m α lu q ht) ?_ ?_ ?_
  · have h := mapped_triangle C.tensor
      (J := (𝟙 A ×ₘ C.tensorHom (C.tensorHom (𝟙 A) u) (𝟙 A)))
      (n := (𝟙 A ×ₘ C.tensorHom m (𝟙 A))) (m := (𝟙 A ×ₘ m))
      (a := (𝟙 A ×ₘ C.assocApp A A A)) (n' := (𝟙 A ×ₘ C.tensorHom (𝟙 A) m))
      (r := (𝟙 A ×ₘ C.tensorHom (C.tensorUnit.rApp A) (𝟙 A)))
      (𝟙 A ◁ (λ_ (𝟙 A)).inv ×ₘ α.hom) ((λ_ (𝟙 A)).hom ×ₘ (rightContractFirst C u m q).hom)
      (𝟙 A ◁ (λ_ (𝟙 A)).hom ≫ (λ_ (𝟙 A)).hom ×ₘ (unitFirst C u m lu).hom) ?_
    · have eα : (C.tensorLeftIso₂₃ A α).hom =
          (C.tensor.mapComp (𝟙 A ×ₘ C.tensorHom m (𝟙 A)) (𝟙 A ×ₘ m)).inv ≫
            C.tensor.map₂ (show (𝟙 A ×ₘ C.tensorHom m (𝟙 A)) ≫ (𝟙 A ×ₘ m) ⟶
              (𝟙 A ×ₘ C.assocApp A A A) ≫ (𝟙 A ×ₘ C.tensorHom (𝟙 A) m) ≫ (𝟙 A ×ₘ m) from
              𝟙 A ◁ (λ_ (𝟙 A)).inv ×ₘ α.hom) ≫
            (C.tensor.mapComp _ _).hom ≫
              _ ◁ (C.tensor.mapComp (𝟙 A ×ₘ C.tensorHom (𝟙 A) m) (𝟙 A ×ₘ m)).hom := by
        rw [show (show (𝟙 A ×ₘ C.tensorHom m (𝟙 A)) ≫ (𝟙 A ×ₘ m) ⟶
              (𝟙 A ×ₘ C.assocApp A A A) ≫ (𝟙 A ×ₘ C.tensorHom (𝟙 A) m) ≫ (𝟙 A ×ₘ m) from
              𝟙 A ◁ (λ_ (𝟙 A)).inv ×ₘ α.hom) =
            ((λ_ (𝟙 A)).hom ×ₘ 𝟙 _) ≫ (𝟙 _ ×ₘ α.hom) ≫
              (show (𝟙 A ×ₘ C.assocApp A A A ≫ C.tensorHom (𝟙 A) m ≫ m) ⟶
                (𝟙 A ×ₘ C.assocApp A A A) ≫ (𝟙 A ×ₘ C.tensorHom (𝟙 A) m ≫ m) from
                (λ_ (𝟙 A)).inv ×ₘ 𝟙 _) ≫
              (𝟙 A ×ₘ C.assocApp A A A) ◁ (show (𝟙 A ×ₘ C.tensorHom (𝟙 A) m ≫ m) ⟶
                (𝟙 A ×ₘ C.tensorHom (𝟙 A) m) ≫ (𝟙 A ×ₘ m) from (λ_ (𝟙 A)).inv ×ₘ 𝟙 _) from
          Prod.ext (by simp [unitors_equal]) (by simp)]
        simp only [Category.assoc, TensorAssociator.tensorLeftIso₂₃,
          TensorAssociator.tensorCompLeft, tensorator,
          TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
          PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_hom,
          whiskerLeft_comp]
        erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
          Pseudofunctor.map₂_whisker_left]
        simp
      rw [eα]
      have e := mapped_contract C.tensor
        (J := (𝟙 A ×ₘ C.tensorHom (C.tensorHom (𝟙 A) u) (𝟙 A)))
        (a := (𝟙 A ×ₘ C.assocApp A A A)) (n := (𝟙 A ×ₘ C.tensorHom (𝟙 A) m))
        (a' := (𝟙 A ×ₘ C.assocApp A C.tensorUnit.unit A))
        (J' := (𝟙 A ×ₘ C.tensorHom (𝟙 A) (C.tensorHom u (𝟙 A))))
        (l₁ := (𝟙 A ×ₘ C.tensorHom (𝟙 A) (C.tensorUnit.lApp A)))
        (r := (𝟙 A ×ₘ C.tensorHom (C.tensorUnit.rApp A) (𝟙 A)))
        ((idNat (𝟙 A)).hom ×ₘ (C.assocNat (𝟙 A) u (𝟙 A)).hom)
        ((λ_ (𝟙 A)).hom ×ₘ (leftContract C u m lu).hom)
        ((λ_ (𝟙 A)).hom ×ₘ (C.twoUnitors.middleApp A A).hom)
      have e' := e.symm.trans (congrArg (fun t => _ ≫ _ ≫ C.tensor.map₂ t)
        (show _ = (𝟙 A ◁ (λ_ (𝟙 A)).hom ≫ (λ_ (𝟙 A)).hom ×ₘ (unitFirst C u m lu).hom) from
          Prod.ext (by simp [idNat, unitors_equal]) (by simp [unitFirst])))
      erw [← e'] at h
      simp only [mapSquare, TensorAssociator.tensorNat, tensorator,
        TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
        PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        at h ⊢
      simp [bicategoricalComp] at h ⊢
      exact h
    · apply Prod.ext
      · simp [unitors_equal]
      · have := unitFirst_spec C u m α lu q ht
        simp [bicategoricalComp] at this ⊢
        exact this
  · refine middle_residual (C.assocNat m (𝟙 A) (𝟙 A)) (C.tensorInterchange₂ m m)
      (C.tensorNat (passSquare C u m) (Iso.refl (𝟙 A ≫ 𝟙 A))) (C.assocNat (𝟙 A) u (𝟙 A))
      (leftContract C u m lu) (C.twoUnitors.middleApp A A)
      (C.assocNat (C.tensorHom (𝟙 A) (𝟙 A)) u (𝟙 A)) (leftContractPair C u m lu)
      (C.tensorHomIso (C.tensorIdIso A A) (Iso.refl (C.tensorUnit.lApp A)))
      (C.twoUnitors.middleApp (C.tensorObj A A) A)
      (C.assocNat m (𝟙 C.tensorUnit.unit) (𝟙 A))
      (C.tensorNat (whiskerRightIso (C.tensorIdIso A A) m ≪≫ λ_ m ≪≫ (ρ_ m).symm)
        (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A)))).inv
      (C.tensorNat (idNat m) (C.tensorUnit.lNat (𝟙 A))).hom _ ?_
      (leftContract_slide C u m lu) ?_
    · let a : (((m ×ₘ 𝟙 C.tensorUnit.unit) ×ₘ 𝟙 A) : (((_, _), _) : (M × M) × M) ⟶ _) ≫
            ((𝟙 A ×ₘ u) ×ₘ 𝟙 A) ⟶
          ((C.tensorHom (𝟙 A) (𝟙 A) ×ₘ u) ×ₘ 𝟙 A) ≫ ((m ×ₘ 𝟙 A) ×ₘ 𝟙 A) :=
        ((whiskerRightIso (C.tensorIdIso A A) m ≪≫ λ_ m ≪≫ (ρ_ m).symm).inv ×ₘ (idNat u).inv) ×ₘ
          𝟙 _
      have h := naturality_square C.associator.hom a
      have e₁ : mapSquare (tensorLeftAssoc C.tensor) a =
          (C.tensorNat (passSquare C u m) (Iso.refl (𝟙 A ≫ 𝟙 A))).inv := by
        erw [tensorLeftAssoc_square, tensorNat_inv, tensorNat_inv]
        rfl
      have e₂ : mapSquare (tensorRightAssoc C.tensor) a =
          (C.tensorNat (whiskerRightIso (C.tensorIdIso A A) m ≪≫ λ_ m ≪≫ (ρ_ m).symm)
            (C.tensorNat (idNat u) (Iso.refl (𝟙 A ≫ 𝟙 A)))).inv := by
        erw [tensorRightAssoc_square, tensorNat_inv, tensorNat_inv]
        rfl
      rw [e₁, e₂] at h
      exact h
    · have h := C.twoUnitors.middle_naturality m (𝟙 A)
      simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        at h
      simp [bicategoricalComp] at h ⊢
      exact h
  · have hx := prism_residual (C.tensorNat (C.assocNat (𝟙 A) (𝟙 A) u) (idNat (𝟙 A)))
      (C.assocNat (𝟙 A) (C.tensorHom (𝟙 A) u) (𝟙 A))
      (C.tensorNat (idNat (𝟙 A)) (C.assocNat (𝟙 A) u (𝟙 A)))
      (C.assocNat (C.tensorHom (𝟙 A) (𝟙 A)) u (𝟙 A))
      (C.assocNat (𝟙 A) (𝟙 A) (C.tensorHom u (𝟙 A)))
      (C.pentagonator.app A A A A) (C.pentagonator.app A A C.tensorUnit.unit A)
      (leftContractPair C u m lu)
      (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (leftContract C u m lu))
      (C.tensorHomIso (C.tensorIdIso A A) (Iso.refl (C.tensorUnit.lApp A)))
      (C.twoUnitors.middleApp (C.tensorObj A A) A) (C.assocNat (𝟙 A) (𝟙 A) m)
      (C.assocNat (𝟙 A) (𝟙 A) (C.tensorUnit.lApp A))
      (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (rightContract C u m q) (λ_ (𝟙 A)))
      (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (rightContractFirst C u m q))
      (C.assocNat (𝟙 A) m (𝟙 A)) (C.assocNat (𝟙 A) (C.tensorUnit.rApp A) (𝟙 A))
      (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (λ_ (𝟙 A)) (C.twoUnitors.middleApp A A))
      (tensorator C.tensor _ _ _ _ ≪≫ C.tensorHomIso (C.twoUnitors.rightApp A A) (λ_ (𝟙 A)))
      ?_ ?_ ?_ ?_
    · simp [bicategoricalComp] at hx ⊢
      exact hx
    · have h := C.pentagonator.naturality (𝟙 A) (𝟙 A) u (𝟙 A)
      simp only [TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat,
        pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
      simp [bicategoricalComp] at h ⊢
      rw [← cancel_mono (α_ (C.assocApp (C.tensorObj A A) C.tensorUnit.unit A)
        (C.assocApp A A (C.tensorObj C.tensorUnit.unit A))
        (C.tensorHom (𝟙 A) (C.tensorHom (𝟙 A) (C.tensorHom u (𝟙 A))))).inv]
      simpa using h
    · let a : ((𝟙 A ×ₘ 𝟙 A) ×ₘ C.tensorHom u (𝟙 A)) ≫ ((𝟙 A ×ₘ 𝟙 A) ×ₘ m) ⟶
          ((𝟙 A ×ₘ 𝟙 A) ×ₘ C.tensorUnit.lApp A) :=
        ((λ_ (𝟙 A)).hom ×ₘ (λ_ (𝟙 A)).hom) ×ₘ lu.hom
      have h := naturality_merge C.associator.hom a
      erw [tensorLeftAssoc_merge, tensorRightAssoc_merge] at h
      simp only [leftContract, leftContractPair, tensorator,
        TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
        Iso.prod_hom]
      exact h
    · let a : ((𝟙 A ×ₘ C.tensorHom (𝟙 A) u) ×ₘ 𝟙 A) ≫ ((𝟙 A ×ₘ m) ×ₘ 𝟙 A) ⟶
          ((𝟙 A ×ₘ C.tensorUnit.rApp A) ×ₘ 𝟙 A) :=
        ((λ_ (𝟙 A)).hom ×ₘ q.hom) ×ₘ (λ_ (𝟙 A)).hom
      have h := naturality_merge C.associator.hom a
      erw [tensorLeftAssoc_merge, tensorRightAssoc_merge] at h
      simp only [rightContract, rightContractFirst, tensorator,
        TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
        Iso.prod_hom]
      exact h
    · have h := C.unitPrism₃ A A A
      simp [bicategoricalComp, TensorAssociator.tensorHomIso, tensorator] at h ⊢
      exact h

end Unit

end BordismPresentation.MappingClass
