/-
Associativity cells at a unit from the unit cells of a tensor comparison.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit

/-!
# Associativity cells at a unit

A comparison of tensor products with natural unit cells `γ`, `δ` has associativity cells when the
first or the middle object is the unit, natural in the other two objects.

## Main results

* `CategoryTheory.Bicategory.TensorComparison.exists_assocCell_unit_first`,
  `CategoryTheory.Bicategory.TensorComparison.exists_assocCell_unit_middle`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Bicategory

/-- A 2-isomorphism between composites with equivalences on both sides comes from one between
the 1-morphisms. -/
theorem exists_iso_whisker {C : Type*} [Bicategory C] {a b c d : C} {z : a ⟶ b} {q : c ⟶ d}
    (hz : IsEquivalence z) (hq : IsEquivalence q) {x y : b ⟶ c}
    (Φ : z ≫ x ≫ q ≅ z ≫ y ≫ q) : ∃ Γ : x ≅ y, z ◁ Γ.hom ▷ q = Φ.hom := by
  obtain ⟨z', ⟨u⟩, ⟨c₁⟩⟩ := hz
  obtain ⟨q', ⟨u'⟩, ⟨c₂⟩⟩ := hq
  let Ez := (Bicategory.Equivalence.mkOfAdjointifyCounit u c₁).precompEquivalence d
  let Eq' := (Bicategory.Equivalence.mkOfAdjointifyCounit u' c₂).postcompEquivalence b
  let Ψ : x ≫ q ≅ y ≫ q := Ez.fullyFaithfulFunctor.preimageIso Φ
  let Γ : x ≅ y := Eq'.fullyFaithfulFunctor.preimageIso Ψ
  refine ⟨Γ, ?_⟩
  have hΓ : Γ.hom ▷ q = Ψ.hom := Eq'.fullyFaithfulFunctor.map_preimage Ψ.hom
  rw [hΓ]
  exact Ez.fullyFaithfulFunctor.map_preimage Φ.hom

namespace TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {F : M ⥤ᵖ M'} (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)
  {ι : U'.unit ⟶ F.obj U.unit} (hι : Bicategory.IsEquivalence ι) (ν : TwoUnitors U)
  (ν' : TwoUnitors U') (γ : ∀ A, LeftUnitCell χ ι A) (hγ : LeftUnitCellNatural χ ι γ)

include hι ν ν' hγ

set_option maxHeartbeats 800000 in
/-- **Associativity cells with the unit first**, natural in the other two objects. -/
theorem exists_assocCell_unit_first : ∃ Γ : ∀ B C, AssocCell χ U.unit B C,
    ∀ {B C B' C' : M} (g : B ⟶ B') (h : C ⟶ C'),
      SquareComm ((assocSideLeft χ).naturality ((𝟙 U.unit ×ₘ g) ×ₘ h))
        ((assocSideRight χ).naturality ((𝟙 U.unit ×ₘ g) ×ₘ h)) (Γ B C).hom (Γ B' C').hom := by
  let z (B C : M) := S'.tensorHom (S'.tensorHom ι (𝟙 (F.obj B))) (𝟙 (F.obj C))
  let q (B C : M) := F.map (U.lApp (S.tensorObj B C))
  have hz (B C : M) : Bicategory.IsEquivalence (z B C) :=
    isEquivalence_map S'.tensor (isEquivalence_prod (isEquivalence_map S'.tensor
      (isEquivalence_prod hι (isEquivalence_id _))) (isEquivalence_id _))
  have hq (B C : M) : Bicategory.IsEquivalence (q B C) :=
    isEquivalence_map F (isEquivalence_app U.leftUnitor _).1
  let e₁ (B C : M) : z B C ≫
      (S'.tensorHom (χApp χ U.unit B) (𝟙 (F.obj C)) ≫ χApp χ (S.tensorObj U.unit B) C ≫
        F.map (S.assocApp U.unit B C)) ≫ q B C ≅
      S'.tensorHom (U'.lApp (F.obj B)) (𝟙 (F.obj C)) ≫ χApp χ B C :=
    whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso (ν.leftApp B C)) ≪≫
      (χNat χ (U.lApp B) (𝟙 C)).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ (tensorator S'.tensor _ _ _ _) ≪≫
      tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (γ B).symm
        (λ_ _ ≪≫ λ_ _ ≪≫ F.mapId C)) _
  let e₂ (B C : M) : z B C ≫
      (S'.assocApp (F.obj U.unit) (F.obj B) (F.obj C) ≫
        S'.tensorHom (𝟙 (F.obj U.unit)) (χApp χ B C) ≫ χApp χ U.unit (S.tensorObj B C)) ≫
          q B C ≅
      S'.tensorHom (U'.lApp (F.obj B)) (𝟙 (F.obj C)) ≫ χApp χ B C :=
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.assocNat ι (𝟙 (F.obj B)) (𝟙 (F.obj C))) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫
        S'.tensorHomIso (ρ_ ι ≪≫ (λ_ ι).symm)
          (whiskerRightIso (S'.tensorIdIso _ _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm) ≪≫
        (tensorator S'.tensor _ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (γ (S.tensorObj B C)).symm ≪≫ U'.lNat (χApp χ B C)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (ν'.leftApp (F.obj B) (F.obj C)) _
  choose Γ hΓ using fun B C => exists_iso_whisker (hz B C) (hq B C) (e₁ B C ≪≫ (e₂ B C).symm)
  refine ⟨Γ, fun {B C B' C'} g h => ?_⟩
  obtain ⟨r, -, ⟨ε⟩⟩ := hz B C
  obtain ⟨r', ⟨η⟩, -⟩ := hq B' C'
  refine SquareComm.of_whiskerRight (F.mapSquare (U.lNat (S.tensorHom g h))) η.symm
    (SquareComm.of_whiskerLeft (S'.tensorNat (S'.tensorNat (unitSquare ι) (idNat (F.map g)))
      (idNat (F.map h))) ε ?_)
  have h₁ : SquareComm
      (pasteNat (S'.tensorNat (S'.tensorNat (unitSquare ι) (idNat (F.map g))) (idNat (F.map h)))
        (pasteNat ((assocSideLeft χ).naturality ((𝟙 U.unit ×ₘ g) ×ₘ h))
          (F.mapSquare (U.lNat (S.tensorHom g h)))))
      (pasteNat (S'.tensorNat (U'.lNat (F.map g)) (idNat (F.map h))) (χNat χ g h))
      (e₁ B C).hom (e₁ B' C').hom := by
    simp only [e₁, assocSideLeft_naturality, TensorAssociator.tensorHomIso, Iso.trans_hom,
      Iso.symm_hom, Iso.prod_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom]
    repeat' first
      | exact SquareComm.inv _ _ (hγ _)
      | exact SquareComm.map F (ν.left_naturality _ _)
      | exact SquareComm.mapId_hom F _
      | exact χNat_inv_squareComm χ _ _
      | apply SquareComm.comp
      | exact SquareComm.associator_hom _ _ _
      | exact SquareComm.associator_inv _ _ _
      | exact SquareComm.leftUnitor_hom _
      | exact SquareComm.inv _ _ (SquareComm.mapComp_hom F _ _)
      | exact S'.tensorator_squareComm _ _ _ _
      | apply TensorAssociator.tensorNat_squareComm
      | apply SquareComm.whiskerLeft
      | apply SquareComm.whiskerRight
  have h₂ : SquareComm
      (pasteNat (S'.tensorNat (S'.tensorNat (unitSquare ι) (idNat (F.map g))) (idNat (F.map h)))
        (pasteNat ((assocSideRight χ).naturality ((𝟙 U.unit ×ₘ g) ×ₘ h))
          (F.mapSquare (U.lNat (S.tensorHom g h)))))
      (pasteNat (S'.tensorNat (U'.lNat (F.map g)) (idNat (F.map h))) (χNat χ g h))
      (e₂ B C).hom (e₂ B' C').hom := by
    simp only [e₂, assocSideRight_naturality, TensorAssociator.tensorHomIso, Iso.trans_hom,
      Iso.symm_hom, Iso.prod_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom]
    repeat' first
      | exact SquareComm.inv _ _ (hγ _)
      | exact ν'.left_naturality _ _
      | exact S'.tensorIdIso_squareComm
      | exact S'.assocNat_squareComm _ _ _
      | apply SquareComm.comp
      | exact SquareComm.associator_hom _ _ _
      | exact SquareComm.associator_inv _ _ _
      | exact SquareComm.leftUnitor_hom _
      | exact SquareComm.leftUnitor_inv _
      | exact SquareComm.rightUnitor_hom _
      | exact SquareComm.rightUnitor_inv _
      | exact S'.tensorator_squareComm _ _ _ _
      | exact SquareComm.inv _ _ (S'.tensorator_squareComm _ _ _ _)
      | exact U'.lNat_squareComm _
      | apply TensorAssociator.tensorNat_squareComm
      | apply SquareComm.whiskerLeft
      | apply SquareComm.whiskerRight
  rw [hΓ, hΓ]
  exact h₁.comp (SquareComm.inv (e₂ B C) (e₂ B' C') h₂)

variable (δ : ∀ A, RightUnitCell χ ι A) (hδ : RightUnitCellNatural χ ι δ)

include hδ

set_option maxHeartbeats 800000 in
/-- **Associativity cells with the unit in the middle**, natural in the other two objects. -/
theorem exists_assocCell_unit_middle : ∃ Γ : ∀ A C, AssocCell χ A U.unit C,
    ∀ {A C A' C' : M} (f : A ⟶ A') (h : C ⟶ C'),
      SquareComm ((assocSideLeft χ).naturality ((f ×ₘ 𝟙 U.unit) ×ₘ h))
        ((assocSideRight χ).naturality ((f ×ₘ 𝟙 U.unit) ×ₘ h)) (Γ A C).hom (Γ A' C').hom := by
  let z (A C : M) := S'.tensorHom (S'.tensorHom (𝟙 (F.obj A)) ι) (𝟙 (F.obj C))
  let q (A C : M) := F.map (S.tensorHom (𝟙 A) (U.lApp C))
  have hz (A C : M) : Bicategory.IsEquivalence (z A C) :=
    isEquivalence_map S'.tensor (isEquivalence_prod (isEquivalence_map S'.tensor
      (isEquivalence_prod (isEquivalence_id _) hι)) (isEquivalence_id _))
  have hq (A C : M) : Bicategory.IsEquivalence (q A C) :=
    isEquivalence_map F (isEquivalence_map S.tensor
      (isEquivalence_prod (isEquivalence_id _) (isEquivalence_app U.leftUnitor _).1))
  let e₁ (A C : M) : z A C ≫
      (S'.tensorHom (χApp χ A U.unit) (𝟙 (F.obj C)) ≫ χApp χ (S.tensorObj A U.unit) C ≫
        F.map (S.assocApp A U.unit C)) ≫ q A C ≅
      S'.tensorHom (U'.rApp (F.obj A)) (𝟙 (F.obj C)) ≫ χApp χ A C :=
    whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso (ν.middleApp A C)) ≪≫
      (χNat χ (U.rApp A) (𝟙 C)).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ (tensorator S'.tensor _ _ _ _) ≪≫
      tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (δ A)
        (λ_ _ ≪≫ λ_ _ ≪≫ F.mapId C)) _
  let e₂ (A C : M) : z A C ≫
      (S'.assocApp (F.obj A) (F.obj U.unit) (F.obj C) ≫
        S'.tensorHom (𝟙 (F.obj A)) (χApp χ U.unit C) ≫ χApp χ A (S.tensorObj U.unit C)) ≫
          q A C ≅
      S'.tensorHom (U'.rApp (F.obj A)) (𝟙 (F.obj C)) ≫ χApp χ A C :=
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.assocNat (𝟙 (F.obj A)) ι (𝟙 (F.obj C))) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (χNat χ (𝟙 A) (U.lApp C)).symm ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso _ (tensorator S'.tensor _ _ _ _) ≪≫
        tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (λ_ _ ≪≫ λ_ _ ≪≫ F.mapId A)
          (γ C).symm) _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (ν'.middleApp (F.obj A) (F.obj C)) _
  choose Γ hΓ using fun A C => exists_iso_whisker (hz A C) (hq A C) (e₁ A C ≪≫ (e₂ A C).symm)
  refine ⟨Γ, fun {A C A' C'} f h => ?_⟩
  obtain ⟨r, -, ⟨ε⟩⟩ := hz A C
  obtain ⟨r', ⟨η⟩, -⟩ := hq A' C'
  refine SquareComm.of_whiskerRight (F.mapSquare (S.tensorNat (idNat f) (U.lNat h))) η.symm
    (SquareComm.of_whiskerLeft (S'.tensorNat (S'.tensorNat (idNat (F.map f)) (unitSquare ι))
      (idNat (F.map h))) ε ?_)
  have h₁ : SquareComm
      (pasteNat (S'.tensorNat (S'.tensorNat (idNat (F.map f)) (unitSquare ι)) (idNat (F.map h)))
        (pasteNat ((assocSideLeft χ).naturality ((f ×ₘ 𝟙 U.unit) ×ₘ h))
          (F.mapSquare (S.tensorNat (idNat f) (U.lNat h)))))
      (pasteNat (S'.tensorNat (U'.rNat (F.map f)) (idNat (F.map h))) (χNat χ f h))
      (e₁ A C).hom (e₁ A' C').hom := by
    simp only [e₁, assocSideLeft_naturality, TensorAssociator.tensorHomIso, Iso.trans_hom,
      Iso.symm_hom, Iso.prod_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom]
    repeat' first
      | exact hδ _
      | exact SquareComm.map F (ν.middle_naturality _ _)
      | exact SquareComm.mapId_hom F _
      | exact χNat_inv_squareComm χ _ _
      | apply SquareComm.comp
      | exact SquareComm.associator_hom _ _ _
      | exact SquareComm.associator_inv _ _ _
      | exact SquareComm.leftUnitor_hom _
      | exact SquareComm.inv _ _ (SquareComm.mapComp_hom F _ _)
      | exact S'.tensorator_squareComm _ _ _ _
      | apply TensorAssociator.tensorNat_squareComm
      | apply SquareComm.whiskerLeft
      | apply SquareComm.whiskerRight
  have h₂ : SquareComm
      (pasteNat (S'.tensorNat (S'.tensorNat (idNat (F.map f)) (unitSquare ι)) (idNat (F.map h)))
        (pasteNat ((assocSideRight χ).naturality ((f ×ₘ 𝟙 U.unit) ×ₘ h))
          (F.mapSquare (S.tensorNat (idNat f) (U.lNat h)))))
      (pasteNat (S'.tensorNat (U'.rNat (F.map f)) (idNat (F.map h))) (χNat χ f h))
      (e₂ A C).hom (e₂ A' C').hom := by
    simp only [e₂, assocSideRight_naturality, TensorAssociator.tensorHomIso, Iso.trans_hom,
      Iso.symm_hom, Iso.prod_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom]
    repeat' first
      | exact SquareComm.inv _ _ (hγ _)
      | exact ν'.middle_naturality _ _
      | exact SquareComm.mapId_hom F _
      | exact χNat_inv_squareComm χ _ _
      | exact S'.assocNat_squareComm _ _ _
      | apply SquareComm.comp
      | exact SquareComm.associator_hom _ _ _
      | exact SquareComm.associator_inv _ _ _
      | exact SquareComm.leftUnitor_hom _
      | exact S'.tensorator_squareComm _ _ _ _
      | apply TensorAssociator.tensorNat_squareComm
      | apply SquareComm.whiskerLeft
      | apply SquareComm.whiskerRight
  rw [hΓ, hΓ]
  exact h₁.comp (SquareComm.inv (e₂ A C) (e₂ A' C') h₂)

end TensorComparison

end CategoryTheory.Bicategory

end
