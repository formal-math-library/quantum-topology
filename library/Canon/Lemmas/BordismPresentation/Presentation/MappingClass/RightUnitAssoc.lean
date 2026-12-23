/-
The right unitor of a pseudomonoid is compatible with the associator.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.UnitPentagon
import Canon.Lemmas.Bicategory.WhiskerCancel

/-!
# The right unitor and the associator

The pentagon and the triangle equation give the equation of Kelly: the right unitor on the second
of two factors is, through the associator, the right unitor of their product.

## Main results

* `BordismPresentation.MappingClass.rightUnit_assoc`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {M : Type*} [Bicategory M] (C : MonoidalBicategory M) {A : M}
  (u : C.tensorUnit.unit ⟶ A) (m : C.tensorObj A A ⟶ A)
  (α : C.tensorHom m (𝟙 A) ≫ m ≅ C.assocApp A A A ≫ C.tensorHom (𝟙 A) m ≫ m)
  (lu : C.tensorHom u (𝟙 A) ≫ m ≅ C.tensorUnit.lApp A)
  (q : C.tensorHom (𝟙 A) u ≫ m ≅ C.tensorUnit.rApp A)

/-- A cell into the carrier which vanishes after a product with an identity vanishes. -/
theorem eq_of_tensor_mul_eq (q : C.tensorHom (𝟙 A) u ≫ m ≅ C.tensorUnit.rApp A) {X : M}
    {f g : X ⟶ A} {x y : f ⟶ g}
    (h : tensorMap₂ C.tensor x (𝟙 (𝟙 A)) ▷ m = tensorMap₂ C.tensor y (𝟙 (𝟙 A)) ▷ m) : x = y := by
  have hi : ∀ z : f ⟶ g,
      tensorMap₂ C.tensor z (𝟙 (𝟙 C.tensorUnit.unit)) ▷ C.tensorHom (𝟙 A) u ≫
          (C.tensorInterchange g u).hom =
        (C.tensorInterchange f u).hom ≫
          C.tensorHom (𝟙 X) u ◁ tensorMap₂ C.tensor z (𝟙 (𝟙 A)) := by
    intro z
    have hr := tensorMap₂_whiskerRight C.tensor z (𝟙 (𝟙 C.tensorUnit.unit)) (𝟙 A) u
    have hl := tensorMap₂_whiskerLeft C.tensor (𝟙 X) u z (𝟙 (𝟙 A))
    rw [← Iso.inv_comp_eq] at *
    simp only [TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, TensorAssociator.tensorHomIso, Category.assoc]
    rw [← reassoc_of% hr, ← cancel_epi (tensorator C.tensor (𝟙 X) f u (𝟙 A)).inv,
      ← cancel_mono (tensorator C.tensor (𝟙 X) g u (𝟙 A)).hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hl]
    change tensorMap₂ C.tensor ((λ_ f).hom ≫ (ρ_ f).inv) ((ρ_ u).hom ≫ (λ_ u).inv) ≫
      tensorMap₂ C.tensor (z ▷ 𝟙 A) (𝟙 (𝟙 C.tensorUnit.unit) ▷ u) ≫
      tensorMap₂ C.tensor ((ρ_ g).hom ≫ (λ_ g).inv) ((λ_ u).hom ≫ (ρ_ u).inv) = _
    rw [← tensorMap₂_comp, ← tensorMap₂_comp]
    simp
  have h₁ : tensorMap₂ C.tensor x (𝟙 (𝟙 C.tensorUnit.unit)) ▷ C.tensorHom (𝟙 A) u ▷ m =
      tensorMap₂ C.tensor y (𝟙 (𝟙 C.tensorUnit.unit)) ▷ C.tensorHom (𝟙 A) u ▷ m := by
    rw [← cancel_mono ((C.tensorInterchange g u).hom ▷ m), ← comp_whiskerRight,
      ← comp_whiskerRight, hi, hi, comp_whiskerRight, comp_whiskerRight, whisker_assoc,
      whisker_assoc, h]
  have h₂ : tensorMap₂ C.tensor x (𝟙 (𝟙 C.tensorUnit.unit)) ▷ C.tensorUnit.rApp A =
      tensorMap₂ C.tensor y (𝟙 (𝟙 C.tensorUnit.unit)) ▷ C.tensorUnit.rApp A := by
    rw [← cancel_epi (C.tensorHom f (𝟙 C.tensorUnit.unit) ◁ q.hom), whisker_exchange,
      whisker_exchange]
    congr 1
    simp only [whiskerRight_comp]
    rw [h₁]
  have hn : ∀ z : f ⟶ g,
      tensorMap₂ C.tensor z (𝟙 (𝟙 C.tensorUnit.unit)) ▷ C.tensorUnit.rApp A ≫
          (C.tensorUnit.rNat g).hom = (C.tensorUnit.rNat f).hom ≫ C.tensorUnit.rApp X ◁ z :=
    fun z => C.tensorUnit.rightUnitor.hom.naturality_naturality z
  have h₃ : C.tensorUnit.rApp X ◁ x = C.tensorUnit.rApp X ◁ y := by
    rw [← cancel_epi (C.tensorUnit.rNat f).hom, ← hn, ← hn, h₂]
  refine eq_of_whiskerLeft_eq_of_iso
    (⟨C.tensorUnit.rightUnitor.counit.hom.as.app X,
      C.tensorUnit.rightUnitor.counit.inv.as.app X,
      congrArg (fun t => t.as.app X) C.tensorUnit.rightUnitor.counit.hom_inv_id,
      congrArg (fun t => t.as.app X) C.tensorUnit.rightUnitor.counit.inv_hom_id⟩ :
      C.tensorUnit.rightUnitor.inv.app X ≫ C.tensorUnit.rApp X ≅ 𝟙 X) ?_
  exact comp_whiskerLeft_congr _ _ (congrArg (_ ◁ ·) h₃)

/-- **The right unitor is compatible with the associator.** -/
theorem rightUnit_assoc (hp : Pseudomonoid.PentagonLaw C.pentagonator m α)
    (ht : Pseudomonoid.TriangleLaw C.twoUnitors m u α lu q) :
    C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ◁ α.hom ≫
        C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ◁ (α_ _ _ m).inv ≫ (α_ _ _ m).inv ≫
        ((α_ _ _ _).inv ≫ (C.assocNat (𝟙 A) (𝟙 A) u).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          C.assocApp A A C.tensorUnit.unit ◁ (rightContract C u m q).hom ≫
          (C.twoUnitors.rightApp A A).hom) ▷ m =
      (α_ _ _ _).inv ≫ (passSquare C u m).hom ▷ m ≫ (α_ _ _ _).hom ≫
        C.tensorHom m (𝟙 C.tensorUnit.unit) ◁ q.hom ≫ (C.tensorUnit.rNat m).hom := by
  refine eq_of_tensor_mul_eq C u m q ?_
  have E := pentagon_rightUnit C u m α lu q hp ht
  have eα : (C.tensorRightIso₂₃ α A).hom =
      (C.tensor.mapComp (C.tensorHom m (𝟙 A) ×ₘ 𝟙 A) (m ×ₘ 𝟙 A)).inv ≫
        C.tensor.map₂ (show (C.tensorHom m (𝟙 A) ×ₘ 𝟙 A) ≫ (m ×ₘ 𝟙 A) ⟶
          (C.assocApp A A A ×ₘ 𝟙 A) ≫ (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A) ≫ (m ×ₘ 𝟙 A) from
          α.hom ×ₘ 𝟙 A ◁ (λ_ (𝟙 A)).inv) ≫
        (C.tensor.mapComp _ _).hom ≫
          _ ◁ (C.tensor.mapComp (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A) (m ×ₘ 𝟙 A)).hom := by
    rw [show (show (C.tensorHom m (𝟙 A) ×ₘ 𝟙 A) ≫ (m ×ₘ 𝟙 A) ⟶
          (C.assocApp A A A ×ₘ 𝟙 A) ≫ (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A) ≫ (m ×ₘ 𝟙 A) from
          α.hom ×ₘ 𝟙 A ◁ (λ_ (𝟙 A)).inv) =
        (𝟙 _ ×ₘ (λ_ (𝟙 A)).hom) ≫ (α.hom ×ₘ 𝟙 _) ≫
          (show (C.assocApp A A A ≫ C.tensorHom (𝟙 A) m ≫ m ×ₘ 𝟙 A) ⟶
            (C.assocApp A A A ×ₘ 𝟙 A) ≫ (C.tensorHom (𝟙 A) m ≫ m ×ₘ 𝟙 A) from
            𝟙 _ ×ₘ (λ_ (𝟙 A)).inv) ≫
          (C.assocApp A A A ×ₘ 𝟙 A) ◁ (show (C.tensorHom (𝟙 A) m ≫ m ×ₘ 𝟙 A) ⟶
            (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A) ≫ (m ×ₘ 𝟙 A) from 𝟙 _ ×ₘ (λ_ (𝟙 A)).inv) from
      Prod.ext (by simp) (by simp [unitors_equal])]
    simp only [Category.assoc, TensorAssociator.tensorRightIso₂₃, TensorAssociator.tensorCompRight,
      tensorator, TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_hom,
      whiskerLeft_comp]
    erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_whisker_left]
    simp
  have eS := mapped_contract C.tensor
    (J := (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ×ₘ 𝟙 A))
    (a := (C.assocApp A A A ×ₘ 𝟙 A)) (n := (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A))
    (a' := (C.assocApp A A C.tensorUnit.unit ×ₘ 𝟙 A))
    (J' := (C.tensorHom (𝟙 A) (C.tensorHom (𝟙 A) u) ×ₘ 𝟙 A))
    (l₁ := (C.tensorHom (𝟙 A) (C.tensorUnit.rApp A) ×ₘ 𝟙 A))
    (r := (C.tensorUnit.rApp (C.tensorObj A A) ×ₘ 𝟙 A))
    ((C.assocNat (𝟙 A) (𝟙 A) u).hom ×ₘ (idNat (𝟙 A)).hom)
    ((rightContract C u m q).hom ×ₘ (λ_ (𝟙 A)).hom)
    ((C.twoUnitors.rightApp A A).hom ×ₘ (λ_ (𝟙 A)).hom)
  have eR := mapped_rightPath C.tensor
    (P := (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ×ₘ 𝟙 A))
    (g₁ := (C.tensorHom m (𝟙 A) ×ₘ 𝟙 A)) (n := (m ×ₘ 𝟙 A))
    (a₁ := (C.assocApp A A A ×ₘ 𝟙 A)) (g₂ := (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A)) (n₂ := (m ×ₘ 𝟙 A))
    (r₂ := (C.tensorUnit.rApp (C.tensorObj A A) ×ₘ 𝟙 A))
    (α.hom ×ₘ 𝟙 A ◁ (λ_ (𝟙 A)).inv)
    ((α_ _ _ _).inv ≫ ((C.assocNat (𝟙 A) (𝟙 A) u).hom ×ₘ (idNat (𝟙 A)).hom) ▷
        (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A) ≫
      (α_ (C.assocApp A A C.tensorUnit.unit ×ₘ 𝟙 A)
        (C.tensorHom (𝟙 A) (C.tensorHom (𝟙 A) u) ×ₘ 𝟙 A) (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A)).hom ≫
      (C.assocApp A A C.tensorUnit.unit ×ₘ 𝟙 A) ◁
        (show (C.tensorHom (𝟙 A) (C.tensorHom (𝟙 A) u) ×ₘ 𝟙 A) ≫
            (C.tensorHom (𝟙 A) m ×ₘ 𝟙 A) ⟶ (C.tensorHom (𝟙 A) (C.tensorUnit.rApp A) ×ₘ 𝟙 A) from
          (rightContract C u m q).hom ×ₘ (λ_ (𝟙 A)).hom) ≫
      (show (C.assocApp A A C.tensorUnit.unit ×ₘ 𝟙 A) ≫
          (C.tensorHom (𝟙 A) (C.tensorUnit.rApp A) ×ₘ 𝟙 A) ⟶
            (C.tensorUnit.rApp (C.tensorObj A A) ×ₘ 𝟙 A) from
        (C.twoUnitors.rightApp A A).hom ×ₘ (λ_ (𝟙 A)).hom))
  have eL := mapped_leftPath C.tensor
    (P := (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ×ₘ 𝟙 A))
    (g₁ := (C.tensorHom m (𝟙 A) ×ₘ 𝟙 A)) (n := (m ×ₘ 𝟙 A))
    (G := (C.tensorHom m (𝟙 C.tensorUnit.unit) ×ₘ 𝟙 A))
    (J := (C.tensorHom (𝟙 A) u ×ₘ 𝟙 A)) (r₁ := (C.tensorUnit.rApp A ×ₘ 𝟙 A))
    (r₂ := (C.tensorUnit.rApp (C.tensorObj A A) ×ₘ 𝟙 A)) (n₂ := (m ×ₘ 𝟙 A))
    ((passSquare C u m).hom ×ₘ 𝟙 _) (q.hom ×ₘ (λ_ (𝟙 A)).hom)
    ((C.tensorUnit.rNat m).hom ×ₘ (idNat (𝟙 A)).hom)
  erw [eS, ← eα] at eR
  let a : 𝟙 A ≫ 𝟙 A ≫ 𝟙 A ≅ 𝟙 A := λ_ _ ≪≫ λ_ (𝟙 A)
  let b : 𝟙 A ≅ 𝟙 A ≫ 𝟙 A := (λ_ (𝟙 A)).symm
  have key : ∀ x : C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ≫ C.tensorHom m (𝟙 A) ≫ m ⟶
      C.tensorUnit.rApp (C.tensorObj A A) ≫ m,
      tensorMap₂ C.tensor x (a.hom ≫ b.hom) = tensorMap₂ C.tensor (𝟙 _) a.hom ≫
        tensorMap₂ C.tensor x (𝟙 (𝟙 A)) ≫ tensorMap₂ C.tensor (𝟙 _) b.hom := by
    intro x
    rw [← tensorMap₂_comp, ← tensorMap₂_comp]
    simp
  rw [← cancel_mono (whiskerRightIso (C.tensorHomIso (Iso.refl _) b) m).hom,
    ← cancel_epi (whiskerRightIso (C.tensorHomIso (Iso.refl _) a) m).hom]
  change tensorMap₂ C.tensor (𝟙 _) a.hom ▷ m ≫ _ ▷ m ≫ tensorMap₂ C.tensor (𝟙 _) b.hom ▷ m =
    tensorMap₂ C.tensor (𝟙 _) a.hom ▷ m ≫ _ ▷ m ≫ tensorMap₂ C.tensor (𝟙 _) b.hom ▷ m
  rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← key,
    ← key]
  let K := whiskerLeftIso (C.tensor.map (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ×ₘ 𝟙 A))
      (C.tensor.mapComp (C.tensorHom m (𝟙 A) ×ₘ 𝟙 A) (m ×ₘ 𝟙 A)).symm ≪≫
    (C.tensor.mapComp (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u ×ₘ 𝟙 A)
      ((C.tensorHom m (𝟙 A) ×ₘ 𝟙 A) ≫ (m ×ₘ 𝟙 A))).symm
  let K' := C.tensor.mapComp (C.tensorUnit.rApp (C.tensorObj A A) ×ₘ 𝟙 A) (m ×ₘ 𝟙 A)
  rw [← cancel_epi (whiskerRightIso K m).hom, ← cancel_mono (whiskerRightIso K' m).hom]
  simp only [whiskerRightIso_hom, ← comp_whiskerRight, K, K', Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  refine ((congrArg (· ▷ m)
      ((congrArg (fun t => _ ≫ _ ≫ C.tensor.map₂ t ≫ _) ?_).trans eR)).trans ?_).trans
    (congrArg (· ▷ m) ((congrArg (fun t => _ ≫ _ ≫ C.tensor.map₂ t ≫ _) ?_).trans eL)).symm
  · exact Prod.ext (by simp) (by simp [a, b, idNat, unitors_equal]; bicategory)
  · simp only [mapSquare, TensorAssociator.tensorNat, rightContractFirst, tensorator,
      TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom] at E ⊢
    refine Eq.trans ?_ ((congrArg (fun t =>
      (α_ (C.tensorHom (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u) (𝟙 A))
        (C.tensorHom (C.tensorHom m (𝟙 A)) (𝟙 A) ≫ C.tensorHom m (𝟙 A)) m).hom ≫
      C.tensorHom (C.tensorHom (C.tensorHom (𝟙 A) (𝟙 A)) u) (𝟙 A) ◁ (α_ _ _ m).hom ≫ t ≫
      (α_ _ _ m).inv) E).trans ?_) <;> bicategory
  · exact Prod.ext (by simp) (by simp [a, b, idNat, unitors_equal]; bicategory)

end BordismPresentation.MappingClass
