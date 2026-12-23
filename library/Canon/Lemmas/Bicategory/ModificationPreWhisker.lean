/-
Whiskering a monoidal modification with a monoidal homomorphism on the source side.
-/
import Canon.Lemmas.Bicategory.SymBicatGeneral

/-!
# Whiskering of monoidal modifications by a homomorphism

For monoidal homomorphism data `F : M → M′` and `G, G′ : M′ → M″`, monoidal transformation data
`θ, θ′ : G → G′` and a modification `m : θ → θ′`, the whiskering `m F` has the components
`m_{F a}`. It is a modification between the whiskerings `θ F` and `θ′ F`, whose tensor and unit
constraints are `MonoidalTransformationData.preWhiskerTensorMod` and
`MonoidalTransformationData.preWhiskerUnitMod`.

* `SymBicatGeneral.tensorComm_preWhisker`: if `m` satisfies the tensor equation, so does `m F`.
* `SymBicatGeneral.unitComm_preWhisker`: if `m` satisfies the unit equation, so does `m F`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

/-- The pasting identity behind the tensor equation of a whiskered modification, for arbitrary
cells of a bicategory: `P`, `P'` are the tensor constraints, `N`, `N'` the naturality cells at
the tensor comparison of the homomorphism, and `μ₂`, `μX`, `μY` components of the
modification. -/
theorem core_preWhisker_tensorComm {C : Type*} [Bicategory C] {X₀ X₁ X₂ X₃ Y Z : C}
    {u u' : X₀ ⟶ X₁} {c' : X₁ ⟶ X₂} {g' : X₂ ⟶ X₃} {c : X₀ ⟶ Y} {v v' : Y ⟶ X₂} {g : Y ⟶ Z}
    {w w' : Z ⟶ X₃} (μ₂ : u ⟶ u') (P : u ≫ c' ≅ c ≫ v) (P' : u' ≫ c' ≅ c ≫ v') (μX : v ⟶ v')
    (N : g ≫ w ≅ v ≫ g') (N' : g ≫ w' ≅ v' ≫ g') (μY : w ⟶ w')
    (hP : μ₂ ▷ c' ≫ P'.hom = P.hom ≫ c ◁ μX) (hN : g ◁ μY ≫ N'.hom = N.hom ≫ μX ▷ g') :
    μ₂ ▷ (c' ≫ g') ≫ (α_ u' c' g').inv ≫ P'.hom ▷ g' ≫ (α_ c v' g').hom ≫ c ◁ N'.inv ≫
        (α_ c g w').inv =
      ((α_ u c' g').inv ≫ P.hom ▷ g' ≫ (α_ c v g').hom ≫ c ◁ N.inv ≫ (α_ c g w).inv) ≫
        (c ≫ g) ◁ μY := by
  have hN' : μX ▷ g' ≫ N'.inv = N.inv ≫ g ◁ μY := by
    rw [Iso.comp_inv_eq, Category.assoc, hN, Iso.inv_hom_id_assoc]
  calc μ₂ ▷ (c' ≫ g') ≫ (α_ u' c' g').inv ≫ P'.hom ▷ g' ≫ (α_ c v' g').hom ≫ c ◁ N'.inv ≫
        (α_ c g w').inv
      = (α_ u c' g').inv ≫ (μ₂ ▷ c' ≫ P'.hom) ▷ g' ≫ (α_ c v' g').hom ≫ c ◁ N'.inv ≫
          (α_ c g w').inv := by
        rw [associator_inv_naturality_left_assoc, comp_whiskerRight, Category.assoc]
    _ = (α_ u c' g').inv ≫ P.hom ▷ g' ≫ (α_ c v g').hom ≫ c ◁ (μX ▷ g' ≫ N'.inv) ≫
          (α_ c g w').inv := by
        rw [hP, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
          whiskerLeft_comp, Category.assoc]
    _ = ((α_ u c' g').inv ≫ P.hom ▷ g' ≫ (α_ c v g').hom ≫ c ◁ N.inv ≫ (α_ c g w).inv) ≫
          (c ≫ g) ◁ μY := by
        rw [hN', whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]
        simp only [Category.assoc]

/-- The pasting identity behind the unit equation of a whiskered modification, for arbitrary
cells of a bicategory: `E`, `E'` are the unit constraints, `N`, `N'` the naturality cells at
the unit comparison of the homomorphism, and `μX`, `μY` components of the modification. -/
theorem core_preWhisker_unitComm {C : Type*} [Bicategory C] {X₀ X₁ X₂ X₃ Y : C} {i : X₀ ⟶ X₁}
    {j : X₁ ⟶ X₂} {w w' : X₂ ⟶ X₃} {v v' : X₁ ⟶ Y} {j' : Y ⟶ X₃} {i' : X₀ ⟶ Y} (μY : w ⟶ w')
    (μX : v ⟶ v') (N : j ≫ w ≅ v ≫ j') (N' : j ≫ w' ≅ v' ≫ j') (E : i ≫ v ≅ i')
    (E' : i ≫ v' ≅ i') (hN : j ◁ μY ≫ N'.hom = N.hom ≫ μX ▷ j')
    (hE : i ◁ μX ≫ E'.hom = E.hom) :
    (i ≫ j) ◁ μY ≫ (α_ i j w').hom ≫ i ◁ N'.hom ≫ (α_ i v' j').inv ≫ E'.hom ▷ j' =
      (α_ i j w).hom ≫ i ◁ N.hom ≫ (α_ i v j').inv ≫ E.hom ▷ j' := by
  calc (i ≫ j) ◁ μY ≫ (α_ i j w').hom ≫ i ◁ N'.hom ≫ (α_ i v' j').inv ≫ E'.hom ▷ j'
      = (α_ i j w).hom ≫ i ◁ (j ◁ μY ≫ N'.hom) ≫ (α_ i v' j').inv ≫ E'.hom ▷ j' := by
        rw [associator_naturality_right_assoc, whiskerLeft_comp, Category.assoc]
    _ = (α_ i j w).hom ≫ i ◁ N.hom ≫ (α_ i v j').inv ≫ (i ◁ μX ≫ E'.hom) ▷ j' := by
        rw [hN, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
          comp_whiskerRight]
    _ = (α_ i j w).hom ≫ i ◁ N.hom ≫ (α_ i v j').inv ≫ E.hom ▷ j' := by rw [hE]

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

/-- The whiskering `m F` of a modification `m : θ → θ′` that satisfies the tensor equation
satisfies the tensor equation for the tensor constraints of the whiskerings `θ F`, `θ′ F`. -/
theorem tensorComm_preWhisker (F : MonoidalHomomorphismData U U')
    {G G' : MonoidalHomomorphismData U' U''} {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (h : TensorComm θ θ' m) (A B : M) :
    S''.tensor.map₂ (m.app (F.obj A) ×ₘ m.app (F.obj B)) ▷ F.compTensorApp G' A B ≫
        (MonoidalTransformationData.preWhiskerTensorMod F θ' A B).hom =
      (MonoidalTransformationData.preWhiskerTensorMod F θ A B).hom ≫
        F.compTensorApp G A B ◁ m.app (F.obj (S.tensorObj A B)) :=
  core_preWhisker_tensorComm (S''.tensor.map₂ (m.app (F.obj A) ×ₘ m.app (F.obj B)))
    (θ.tensorMod (F.obj A) (F.obj B)) (θ'.tensorMod (F.obj A) (F.obj B))
    (m.app (S'.tensorObj (F.obj A) (F.obj B))) (θ.naturality (F.χ.hom.app (A, B)))
    (θ'.naturality (F.χ.hom.app (A, B))) (m.app (F.obj (S.tensorObj A B)))
    (h (F.obj A) (F.obj B)) (m.naturality (F.χ.hom.app (A, B)))

/-- The whiskering `m F` of a modification `m : θ → θ′` that satisfies the unit equation
satisfies the unit equation for the unit constraints of the whiskerings `θ F`, `θ′ F`. -/
theorem unitComm_preWhisker (F : MonoidalHomomorphismData U U')
    {G G' : MonoidalHomomorphismData U' U''} {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (h : UnitComm θ θ' m) :
    (G.ι.hom ≫ G.map F.ι.hom) ◁ m.app (F.obj U.unit) ≫
        (MonoidalTransformationData.preWhiskerUnitMod F θ').hom =
      (MonoidalTransformationData.preWhiskerUnitMod F θ).hom :=
  core_preWhisker_unitComm (m.app (F.obj U.unit)) (m.app U'.unit) (θ.naturality F.ι.hom)
    (θ'.naturality F.ι.hom) θ.unitMod θ'.unitMod (m.naturality F.ι.hom) h

end SymBicatGeneral
