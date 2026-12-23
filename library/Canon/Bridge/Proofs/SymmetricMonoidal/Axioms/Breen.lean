/-
The equation of the Breen polytope for a bundled symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Braided

/-!
# The equation (SM5)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

open TensorAssociator

/-- The tensor products of the data are those of the bundle. -/
theorem symMonData_tensorHom {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    @SymmetricMonoidalBicategoryData.tensorHom M.carrier _ (symMonData M) a a' b b' f g =
      M.monoidal.tensorHom f g := rfl

/-- The tensor products of objects of the data are those of the bundle. -/
theorem symMonData_tensorObj (a b : M.carrier) :
    @SymmetricMonoidalBicategoryData.tensorObj M.carrier _ (symMonData M) a b =
      M.monoidal.tensorObj a b := rfl

/-- The units of the associator of the data are those of the bundle. -/
theorem symMonData_associator_unit (a b c : M.carrier) :
    (@SymmetricMonoidalBicategoryData.associator M.carrier _ (symMonData M) a b c).unit =
      M.monoidal.assocUnitIso a b c := rfl

/-- The counits of the associator of the data are those of the bundle. -/
theorem symMonData_associator_counit (a b c : M.carrier) :
    (@SymmetricMonoidalBicategoryData.associator M.carrier _ (symMonData M) a b c).counit =
      M.monoidal.assocCounitIso a b c := rfl

/-- The equation (SM5). -/
theorem symMonData_sm5 (A B C : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM5 M.carrier _ (symMonData M) A B C := by
  have h := M.symmetric.breenPolytope A B C
  simp only [SymmetricMonoidalBicategoryData.SM5,
    SymmetricMonoidalBicategoryData.hexagonatorSplit,
    SymmetricMonoidalBicategoryData.hexagonatorShift,
    symMonData_tensorHom, symMonData_tensorObj, symMonData_associator_hom,
    symMonData_associator_inv, symMonData_associator_unit, symMonData_associator_counit,
    symMonData_braiding, symMonData_braidingNat, symMonData_hexagonatorForward,
    symMonData_hexagonatorReverse]
  let u₁ := M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)
  let u₂ := M.monoidal.assocApp B A C
  let u₃ := M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)
  let u₄ := M.monoidal.assocInvApp B C A
  let u₅ := M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)
  let u₆ := M.monoidal.assocApp C B A
  let v₁ := M.monoidal.assocApp A B C
  let v₂ := M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)
  let v₃ := M.monoidal.assocInvApp A C B
  let v₄ := M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)
  let v₅ := M.monoidal.assocApp C A B
  let v₆ := M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B)
  let Φ : (M.monoidal.assocInvApp A B C ≫ u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ⟶ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆ ≫ M.monoidal.assocInvApp C B A) →
      (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆ ⟶ v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆) := fun m =>
    𝟙 _ ⊗≫ (M.monoidal.assocUnitIso A B C).hom ▷ (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ ≫ u₆) ⊗≫ v₁ ◁ m ▷ u₆ ⊗≫
      (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆) ◁ (M.monoidal.assocCounitIso C B A).hom ⊗≫ 𝟙 _
  refine Eq.trans ?_ (Eq.trans (congrArg Φ h) ?_) <;>
    simp only [Φ, Hexagonators.breenA, Hexagonators.breenB, Hexagonators.hexR₁, Iso.trans_hom,
      Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, u₁, u₂, u₃, u₄, u₅,
      u₆, v₁, v₂, v₃, v₄, v₅, v₆]
  · refine Eq.symm ?_
    calc
      _ = 𝟙 ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
            (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          ((M.monoidal.assocUnitIso A B C).hom ▷ ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
              (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ≫
            (M.monoidal.assocApp A B C ≫ M.monoidal.assocInvApp A B C) ◁
              (𝟙 ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
                (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
              (M.symmetric.hexagonators.hexR A B C).inv ▷ (M.monoidal.assocInvApp B C A ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
              (M.monoidal.assocApp A B C ≫ M.symmetric.braiding.bApp A (M.monoidal.tensorObj B C)) ◁ (M.monoidal.assocUnitIso B C A).inv ▷
                ((M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A))) ⊗≫
          M.monoidal.assocApp A B C ◁ (M.monoidal.assocCounitIso A B C).hom ▷ (M.symmetric.braiding.bApp A (M.monoidal.tensorObj B C) ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          M.monoidal.assocApp A B C ◁ (M.symmetric.braiding.bNat (𝟙 A) (M.symmetric.braiding.bApp B C)).inv ▷ M.monoidal.assocApp C B A ⊗≫
          (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C))) ◁ (M.monoidal.assocCounitIso A C B).inv ▷ (M.symmetric.braiding.bApp A (M.monoidal.tensorObj C B) ≫ M.monoidal.assocApp C B A) ⊗≫
          (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ M.monoidal.assocApp A C B ≫ M.symmetric.braiding.bApp A (M.monoidal.tensorObj C B)) ◁
            (M.monoidal.assocUnitIso C B A).hom ▷ M.monoidal.assocApp C B A ⊗≫
          (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B) ◁
            ((M.symmetric.hexagonators.hexR A C B).hom ▷ (M.monoidal.assocInvApp C B A ≫ M.monoidal.assocApp C B A) ≫
              ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) ◁ (M.monoidal.assocCounitIso C B A).hom) ⊗≫
          𝟙 (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
            (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) := by bicategory
      _ = 𝟙 ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
            (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          (M.symmetric.hexagonators.hexR A B C).inv ▷ (M.monoidal.assocInvApp B C A ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          (M.monoidal.assocApp A B C ≫ M.symmetric.braiding.bApp A (M.monoidal.tensorObj B C)) ◁ (M.monoidal.assocUnitIso B C A).inv ▷ ((M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          leftZigzag (M.monoidal.assocUnitIso A B C).hom (M.monoidal.assocCounitIso A B C).hom ▷
            (M.symmetric.braiding.bApp A (M.monoidal.tensorObj B C) ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          M.monoidal.assocApp A B C ◁ (M.symmetric.braiding.bNat (𝟙 A) (M.symmetric.braiding.bApp B C)).inv ▷ M.monoidal.assocApp C B A ⊗≫
          (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C))) ◁ (M.monoidal.assocCounitIso A C B).inv ▷ (M.symmetric.braiding.bApp A (M.monoidal.tensorObj C B) ≫ M.monoidal.assocApp C B A) ⊗≫
          (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ M.monoidal.assocApp A C B ≫ M.symmetric.braiding.bApp A (M.monoidal.tensorObj C B)) ◁
            leftZigzag (M.monoidal.assocUnitIso C B A).hom (M.monoidal.assocCounitIso C B A).hom ⊗≫
          (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B) ◁ (M.symmetric.hexagonators.hexR A C B).hom ⊗≫
          𝟙 (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
            (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) := by
        rw [← Bicategory.whisker_exchange, ← Bicategory.whisker_exchange]
        bicategory
      _ = _ := by
        erw [(M.monoidal.assocAdjunction A B C).left_triangle,
          (M.monoidal.assocAdjunction C B A).left_triangle]
        bicategory
  · calc
      _ = 𝟙 ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
            (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          (M.monoidal.assocUnitIso A B C).hom ▷ ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
            (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          (M.monoidal.assocApp A B C ≫ M.monoidal.assocInvApp A B C) ◁
            (((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C) ◁ (M.symmetric.hexagonators.hexS B A C).inv ▷ M.monoidal.assocApp C B A ⊗≫
              (M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ◁ (M.monoidal.assocUnitIso B A C).inv ▷
                (M.symmetric.braiding.bApp (M.monoidal.tensorObj B A) C ≫ M.monoidal.assocInvApp C B A ≫ M.monoidal.assocApp C B A)) ⊗≫
          M.monoidal.assocApp A B C ◁
            (((M.monoidal.assocInvApp A B C ◁ (M.symmetric.braiding.bNat (M.symmetric.braiding.bApp A B) (𝟙 C)).hom) ⊗≫
              (M.monoidal.assocInvApp A B C ≫ M.symmetric.braiding.bApp (M.monoidal.tensorObj A B) C) ◁ (M.monoidal.assocCounitIso C A B).inv ▷ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B)) ⊗≫
              (M.symmetric.hexagonators.hexS A B C).hom ▷ (M.monoidal.assocApp C A B ≫ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) ⊗≫
              𝟙 ((M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
                (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B)))) ▷ (M.monoidal.assocInvApp C B A ≫ M.monoidal.assocApp C B A) ≫
            ((M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
              (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) ◁ (M.monoidal.assocCounitIso C B A).hom) ⊗≫
          𝟙 (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
            (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) := by bicategory
      _ = 𝟙 ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
            (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
          ((M.monoidal.assocUnitIso A B C).hom ▷ ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
              (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ≫
            (M.monoidal.assocApp A B C ≫ M.monoidal.assocInvApp A B C) ◁
              (𝟙 ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C ≫ (M.monoidal.tensorHom (𝟙 B) (M.symmetric.braiding.bApp A C)) ≫ M.monoidal.assocInvApp B C A ≫
                (M.monoidal.tensorHom (M.symmetric.braiding.bApp B C) (𝟙 A)) ≫ M.monoidal.assocApp C B A) ⊗≫
              ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.monoidal.assocApp B A C) ◁ (M.symmetric.hexagonators.hexS B A C).inv ▷ M.monoidal.assocApp C B A ⊗≫
              (M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ◁ (M.monoidal.assocUnitIso B A C).inv ▷ (M.symmetric.braiding.bApp (M.monoidal.tensorObj B A) C ≫ M.monoidal.assocInvApp C B A ≫ M.monoidal.assocApp C B A) ⊗≫
              ((M.monoidal.tensorHom (M.symmetric.braiding.bApp A B) (𝟙 C)) ≫ M.symmetric.braiding.bApp (M.monoidal.tensorObj B A) C) ◁ (M.monoidal.assocCounitIso C B A).hom ⊗≫
              (M.symmetric.braiding.bNat (M.symmetric.braiding.bApp A B) (𝟙 C)).hom)) ⊗≫
          M.monoidal.assocApp A B C ◁ (M.monoidal.assocInvApp A B C ≫ M.symmetric.braiding.bApp (M.monoidal.tensorObj A B) C) ◁ (M.monoidal.assocCounitIso C A B).inv ▷ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B)) ⊗≫
          M.monoidal.assocApp A B C ◁ (M.symmetric.hexagonators.hexS A B C).hom ▷ (M.monoidal.assocApp C A B ≫ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) ⊗≫
          𝟙 (M.monoidal.assocApp A B C ≫ (M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
            (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) := by
        rw [← Bicategory.whisker_exchange ((M.monoidal.assocInvApp A B C ◁ (M.symmetric.braiding.bNat (M.symmetric.braiding.bApp A B) (𝟙 C)).hom) ⊗≫
          (M.monoidal.assocInvApp A B C ≫ M.symmetric.braiding.bApp (M.monoidal.tensorObj A B) C) ◁ (M.monoidal.assocCounitIso C A B).inv ▷ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B)) ⊗≫
          (M.symmetric.hexagonators.hexS A B C).hom ▷ (M.monoidal.assocApp C A B ≫ (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))) ⊗≫
          𝟙 ((M.monoidal.tensorHom (𝟙 A) (M.symmetric.braiding.bApp B C)) ≫ M.monoidal.assocInvApp A C B ≫ (M.monoidal.tensorHom (M.symmetric.braiding.bApp A C) (𝟙 B)) ≫ M.monoidal.assocApp C A B ≫
            (M.monoidal.tensorHom (𝟙 C) (M.symmetric.braiding.bApp A B))))]
        bicategory
      _ = _ := by
        rw [← Bicategory.whisker_exchange]
        bicategory

end Canon.Bridge
