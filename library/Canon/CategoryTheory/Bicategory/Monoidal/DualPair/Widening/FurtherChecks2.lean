import Canon.CategoryTheory.Bicategory.Monoidal.DualPair

universe w v u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalBicategory

namespace FurtherChecks2

/-- In a bicategory: if `ηX`, `εX` satisfy the right triangle, and `ηY`, `L`, `N` satisfy the
naturality condition of a unit modification `1 ⟶ l ≫ l•` at `f` (`L`, `N` the naturality cells
of `l`, `l•`), then `N` is the mate of `L` under `εX` and `ηY`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.6.
Catalogue: qt-def-coherent-dual-pair. -/
theorem invNat_eq_mate_aux {B : Type*} [Bicategory B] {a b c d : B} {F : a ⟶ b} {f : c ⟶ d}
    {lX : a ⟶ c} {lY : b ⟶ d} {iX : c ⟶ a} {iY : d ⟶ b}
    (ηX : 𝟙 a ≅ lX ≫ iX) (εX : iX ≫ lX ≅ 𝟙 c) (ηY : 𝟙 b ≅ lY ≫ iY)
    (hR : rightZigzag ηX.hom εX.hom = (ρ_ iX).hom ≫ (λ_ iX).inv)
    (L : F ≫ lY ≅ lX ≫ f) (N : f ≫ iY ≅ iX ≫ F)
    (hmod : F ◁ ηY.hom ≫ ((α_ _ _ _).inv ≫ L.hom ▷ iY ≫ (α_ _ _ _).hom ≫ lX ◁ N.hom ≫
      (α_ _ _ _).inv) = ((ρ_ F).hom ≫ (λ_ F).inv) ≫ ηX.hom ▷ F) :
    N = Iso.refl _ ≪⊗≫ whiskerRightIso εX.symm (f ≫ iY) ≪⊗≫
      whiskerLeftIso iX (whiskerRightIso L.symm iY) ≪⊗≫ whiskerLeftIso (iX ≫ F) ηY.symm ≪⊗≫
      Iso.refl _ := by
  have h1 : lX ◁ N.hom = (α_ _ _ _).inv ≫ L.inv ▷ iY ≫ (α_ _ _ _).hom ≫ F ◁ ηY.inv ≫
      (ρ_ F).hom ≫ (λ_ F).inv ≫ ηX.hom ▷ F ≫ (α_ _ _ _).hom := by
    have e : lX ◁ N.hom = (α_ _ _ _).inv ≫ L.inv ▷ iY ≫ (α_ _ _ _).hom ≫ F ◁ ηY.inv ≫
        (F ◁ ηY.hom ≫ ((α_ _ _ _).inv ≫ L.hom ▷ iY ≫ (α_ _ _ _).hom ≫ lX ◁ N.hom ≫
          (α_ _ _ _).inv)) ≫ (α_ _ _ _).hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_inv_hom_assoc,
        Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    rw [e, hmod]
    simp only [Category.assoc]
  have h2 : N.hom = (λ_ _).inv ≫ εX.inv ▷ _ ≫ (iX ≫ lX) ◁ N.hom ≫ εX.hom ▷ _ ≫
      (λ_ _).hom := by
    rw [whisker_exchange_assoc]
    simp only [whiskerRight_comp, id_whiskerLeft, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  apply Iso.ext
  calc N.hom = (λ_ _).inv ≫ εX.inv ▷ _ ≫ (iX ≫ lX) ◁ N.hom ≫ εX.hom ▷ _ ≫
      (λ_ _).hom := h2
    _ = 𝟙 (f ≫ iY) ⊗≫ εX.inv ▷ (f ≫ iY) ⊗≫ iX ◁ L.inv ▷ iY ⊗≫ (iX ≫ F) ◁ ηY.inv ⊗≫
        (rightZigzag ηX.hom εX.hom) ▷ F ⊗≫ 𝟙 (iX ≫ F) := by
      rw [comp_whiskerLeft, h1]
      bicategory
    _ = 𝟙 (f ≫ iY) ⊗≫ εX.inv ▷ (f ≫ iY) ⊗≫ iX ◁ L.inv ▷ iY ⊗≫ (iX ≫ F) ◁ ηY.inv ⊗≫
        𝟙 (iX ≫ F) := by
      rw [hR]
      bicategory
    _ = _ := by
      simp only [whiskerRight_comp, comp_whiskerLeft, bicategoricalIsoComp,
        BicategoricalCoherence.left'_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
        BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.assoc'_iso,
        BicategoricalCoherence.right_iso, Iso.trans_refl, Iso.trans_assoc, Iso.refl_trans,
        Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Iso.symm_hom,
        whiskerLeftIso_hom, Category.id_comp, Iso.inv_hom_id, Category.comp_id,
        whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id_assoc,
        pentagon_hom_hom_inv_hom_hom_assoc]
      bicategory

end FurtherChecks2

variable {B : Type u₁} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

local notation "𝕀" => M.tensorUnit.unit
local infixr:70 " ⊗ₕ " => M.tensorHom
local notation "𝔩•[" X "]" =>
  @id (X ⟶ M.tensorObj 𝕀 X) (M.tensorUnit.leftUnitor.inv.app X)
local notation "𝔯•[" X "]" =>
  @id (X ⟶ M.tensorObj X 𝕀) (M.tensorUnit.rightUnitor.inv.app X)

/-- The naturality cell `f ≫ l•_Y ≅ l•_X ≫ (1_I ⊗ f)` of `unitorCells` is the mate of
`lNat f : (1_I ⊗ f) ≫ l_Y ≅ l_X ≫ f` under the counit `l•_X ≫ l_X ≅ 1` at `X` and the unit
`1 ≅ l_Y ≫ l•_Y` at `Y`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.6.
Catalogue: qt-def-coherent-dual-pair. -/
theorem lInvNat_eq_mate (X Y : B) (f : X ⟶ Y) : (M.unitorCells X Y f).2.2.2.2.1 = Iso.refl _ ≪⊗≫
    whiskerRightIso (M.unitorCells X X (𝟙 X)).2.1.symm (f ≫ 𝔩•[Y]) ≪⊗≫
    whiskerLeftIso 𝔩•[X] (whiskerRightIso (M.tensorUnit.lNat f).symm 𝔩•[Y]) ≪⊗≫
    whiskerLeftIso (𝔩•[X] ≫ (𝟙 𝕀 ⊗ₕ f)) (M.unitorCells Y Y (𝟙 Y)).1.symm ≪⊗≫ Iso.refl _ :=
  FurtherChecks2.invNat_eq_mate_aux (M.unitorCells X X (𝟙 X)).1 (M.unitorCells X X (𝟙 X)).2.1
    (M.unitorCells Y Y (𝟙 Y)).1
    (Equivalence.right_triangle_hom (M.tensorUnit.leftUnitor.appEquivalence X))
    (M.tensorUnit.lNat f) (M.unitorCells X Y f).2.2.2.2.1
    (by
      have h := M.tensorUnit.leftUnitor.unit.hom.as.naturality f
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom] at h
      exact h)

/-- The naturality cell `f ≫ r•_Y ≅ r•_X ≫ (f ⊗ 1_I)` of `unitorCells` is the mate of
`rNat f : (f ⊗ 1_I) ≫ r_Y ≅ r_X ≫ f` under the counit `r•_X ≫ r_X ≅ 1` at `X` and the unit
`1 ≅ r_Y ≫ r•_Y` at `Y`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.6.
Catalogue: qt-def-coherent-dual-pair. -/
theorem rInvNat_eq_mate (X Y : B) (f : X ⟶ Y) : (M.unitorCells X Y f).2.2.2.2.2 = Iso.refl _ ≪⊗≫
    whiskerRightIso (M.unitorCells X X (𝟙 X)).2.2.2.1.symm (f ≫ 𝔯•[Y]) ≪⊗≫
    whiskerLeftIso 𝔯•[X] (whiskerRightIso (M.tensorUnit.rNat f).symm 𝔯•[Y]) ≪⊗≫
    whiskerLeftIso (𝔯•[X] ≫ (f ⊗ₕ 𝟙 𝕀)) (M.unitorCells Y Y (𝟙 Y)).2.2.1.symm ≪⊗≫
    Iso.refl _ :=
  FurtherChecks2.invNat_eq_mate_aux (M.unitorCells X X (𝟙 X)).2.2.1
    (M.unitorCells X X (𝟙 X)).2.2.2.1 (M.unitorCells Y Y (𝟙 Y)).2.2.1
    (Equivalence.right_triangle_hom (M.tensorUnit.rightUnitor.appEquivalence X))
    (M.tensorUnit.rNat f) (M.unitorCells X Y f).2.2.2.2.2
    (by
      have h := M.tensorUnit.rightUnitor.unit.hom.as.naturality f
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom] at h
      exact h)

end CategoryTheory.Bicategory.MonoidalBicategory
