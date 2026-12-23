/-
The cells of a monoidal homomorphism scaled by invertible scalars.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.OmegaStarNaturality

/-!
# Scaling the cells of a monoidal homomorphism

In a linear monoidal 2-category the sides of (HTA1) are homogeneous in `ω` of degrees three and
two, and the side of (HTA2) through the middle 2-unitor of the target is homogeneous in `ω` and
in the inverse of `γ`.

## Main results

* `CategoryTheory.Bicategory.TensorComparison.hta1Left_smul`,
  `CategoryTheory.Bicategory.TensorComparison.hta1Right_smul`,
  `CategoryTheory.Bicategory.TensorComparison.hta2Left_smul`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory

/-- An isomorphism times an invertible scalar. -/
@[simps]
def Iso.unitSMul {C : Type u₁} [Category.{v₁} C] [Preadditive C] {k : Type w} [CommRing k]
    [Linear k C] {X Y : C} (a : kˣ) (e : X ≅ Y) : X ≅ Y where
  hom := (a : k) • e.hom
  inv := (↑a⁻¹ : k) • e.inv
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

namespace Bicategory

variable {k : Type w} [Field k] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- The modification law survives scaling. -/
theorem SquareComm.smul [LocallyLinear k D] {a b a' b' : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y}
    {σ' : x' ⟶ y'} (h : SquareComm n₁ n₂ σ σ') (c : k) :
    SquareComm n₁ n₂ (c • σ) (c • σ') := by
  simp [SquareComm, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight, show _ = _ from h]

namespace MonoidalBicategory.IsLinear

variable {MD : MonoidalBicategory D}

/-- Tensoring a multiple on the left. -/
theorem map₂_smul_left (hM : MD.IsLinear k) {a b a' b' : D} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (c : k) (η : f ⟶ g) (θ : f' ⟶ g') :
    MD.tensor.map₂ (f := f ×ₘ f') (g := g ×ₘ g') ((c • η) ×ₘ θ) =
      c • MD.tensor.map₂ (f := f ×ₘ f') (g := g ×ₘ g') (η ×ₘ θ) := by
  have h := hM.map₂_add_smul_left (0 : f ⟶ g) η θ c
  have h0 := hM.map₂_add_smul_left (0 : f ⟶ g) 0 θ (1 : k)
  simp only [smul_zero, add_zero, one_smul, left_eq_add, zero_add] at h h0
  simpa [MonoidalBicategory.tensorHom₂, h0] using h

/-- Tensoring a multiple on the right. -/
theorem map₂_smul_right (hM : MD.IsLinear k) {a b a' b' : D} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (c : k) (η : f ⟶ g) (θ : f' ⟶ g') :
    MD.tensor.map₂ (f := f ×ₘ f') (g := g ×ₘ g') (η ×ₘ (c • θ)) =
      c • MD.tensor.map₂ (f := f ×ₘ f') (g := g ×ₘ g') (η ×ₘ θ) := by
  have h := hM.map₂_add_smul_right η (0 : f' ⟶ g') θ c
  have h0 := hM.map₂_add_smul_right η (0 : f' ⟶ g') 0 (1 : k)
  simp only [smul_zero, add_zero, one_smul, left_eq_add, zero_add] at h h0
  simpa [MonoidalBicategory.tensorHom₂, h0] using h

end MonoidalBicategory.IsLinear

namespace TensorComparison

variable [LocallyLinear k D] {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M}
  {U : TensorUnit S} {MD : MonoidalBicategory D} {F : M ⥤ᵖ D}
  (χ : (F.prod F).comp MD.tensor ⟶ S.tensor.comp F)
  (ι : MD.tensorUnit.unit ⟶ F.obj U.unit) (ω : ∀ A B C, AssocCell χ A B C) (a b : kˣ)

set_option maxHeartbeats 1600000 in
/-- The side of (HTA1) through the target has degree three in `ω`. -/
theorem hta1Left_smul (hM : MD.IsLinear k) (A B C E : M) :
    hta1Left χ (fun X Y Z => (ω X Y Z).unitSMul a) MD.pentagonator A B C E =
      ((a : k) ^ 3) • hta1Left χ ω MD.pentagonator A B C E := by
  simp only [hta1Left, bicategoricalComp, ωFig, TensorAssociator.tensorIso33,
    TensorAssociator.tensorHomIso, Iso.symm_symm_eq, Iso.unitSMul_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.prod_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom,
    hM.map₂_smul_left, hM.map₂_smul_right, LocallyLinear.whiskerLeft_smul,
    LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  ring

set_option maxHeartbeats 1600000 in
/-- The side of (HTA1) through the source has degree two in `ω`. -/
theorem hta1Right_smul (π : Pentagonator S) (A B C E : M) :
    hta1Right χ (fun X Y Z => (ω X Y Z).unitSMul a) π A B C E =
      ((a : k) ^ 2) • hta1Right χ ω π A B C E := by
  simp only [hta1Right, bicategoricalComp, ωFig, Iso.unitSMul_hom, Iso.symm_inv,
    LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  congr 1
  ring

set_option maxHeartbeats 1600000 in
/-- The side of (HTA2) through the target is homogeneous in `ω` and in the inverse of `γ`. -/
theorem hta2Left_smul (hM : MD.IsLinear k) (γ : ∀ A, LeftUnitCell χ ι A)
    (δ : ∀ A, RightUnitCell χ ι A) (ν' : TwoUnitors MD.tensorUnit) (A B : M) :
    hta2Left χ ι (fun X Y Z => (ω X Y Z).unitSMul a) (fun X => (γ X).unitSMul b) δ ν' A B =
      ((a : k) * ↑b⁻¹) • hta2Left χ ι ω γ δ ν' A B := by
  simp only [hta2Left, bicategoricalComp, ωFig, γFig, TensorAssociator.tensorIso13,
    TensorAssociator.tensorHomIso, Iso.symm_symm_eq, Iso.unitSMul_hom, Iso.unitSMul_inv,
    Iso.trans_inv, Iso.symm_inv, Iso.prod_inv, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_inv,
    hM.map₂_smul_right, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  ring

end TensorComparison

end Bicategory

end CategoryTheory

end
