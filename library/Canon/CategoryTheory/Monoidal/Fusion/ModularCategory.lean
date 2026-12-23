import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.CategoryTheory.Monoidal.Center.Modularization
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace RibbonCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

open scoped Classical in
def inverseTwistMatrix : Matrix (SimpleClass C) (SimpleClass C) ℂ :=
  Matrix.diagonal fun i => (twistScalar i.1.out)⁻¹

end RibbonCategory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (C) [Abelian C] [Linear ℂ C] [LeftRigidCategory C] in
def IsComplexPseudounitary : Prop :=
  componentGlobalDim ℂ (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = (frobeniusPerronDimRegular C : ℂ)

variable [RightRigidCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [IsAbsolutelySimple k (𝟙_ C)]

def normalizedFusionMultiplicity (ψ : ∀ X : C, X ≅ (Xᘁ)ᘁ) (W Y Z : C) : k :=
  let d (X : C) : k := IsAbsolutelySimple.scalar k (η_ X Xᘁ ≫ (ψ X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ)
  d W / (d Y * d Z) * doubleDualTensorDefectTrace k ψ W Y Z

def sTildeSubmatrix [BraidedCategory C] (ψ : ∀ X : C, X ≅ (Xᘁ)ᘁ) (D : ObjectProperty C) :
    Matrix {i : SimpleClass C // D i.1.out} (SimpleClass C) k :=
  Matrix.of fun i j =>
    let X := i.1.1.out
    let Y := j.1.out
    let trMinus (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ ((ψ X).inv ≫ f) ≫ ε_ X Xᘁ
    let partialTrPlus : X ⟶ X := (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
      (((β_ X Y).hom ≫ (β_ Y X).hom) ≫ X ◁ (ψ Y).hom) ▷ Yᘁ ≫ (α_ X (Yᘁ)ᘁ Yᘁ).hom ≫
      X ◁ ε_ Yᘁ (Yᘁ)ᘁ ≫ (ρ_ X).hom
    IsAbsolutelySimple.scalar k (trMinus partialTrPlus) /
      (IsAbsolutelySimple.scalar k (trMinus (𝟙 X)) *
        IsAbsolutelySimple.scalar k (η_ Y Yᘁ ≫ (ψ Y).hom ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ))

end MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (D : ObjectProperty C)

def ObjectProperty.fusionJoin [RightRigidCategory C] (A B : ObjectProperty C) : ObjectProperty C :=
  sInf {P | A ≤ P ∧ B ≤ P ∧ P (𝟙_ C) ∧ ObjectProperty.TensorLE P P P ∧ (∀ X, P X → P Xᘁ) ∧
    P.IsStableUnderRetracts ∧ P.IsClosedUnderColimitsOfShape (Discrete WalkingPair)}

structure RelativeHalfBraiding (X : C) where
  β (V : C) : D V → (X ⊗ V ≅ V ⊗ X)
  monoidal (V V' : C) (hV : D V) (hV' : D V') (h : D (V ⊗ V')) : (β (V ⊗ V') h).hom =
    (α_ _ _ _).inv ≫ (β V hV).hom ▷ V' ≫ (α_ _ _ _).hom ≫ V ◁ (β V' hV').hom ≫ (α_ _ _ _).inv
  naturality {V V' : C} (hV : D V) (hV' : D V') (f : V ⟶ V') :
    X ◁ f ≫ (β V' hV').hom = (β V hV).hom ≫ f ▷ X

def RelativeCenter : Type _ := Σ X : C, RelativeHalfBraiding D X

@[ext] structure RelativeCenter.Hom (X Y : RelativeCenter D) where
  f : X.1 ⟶ Y.1
  comm (V : C) (hV : D V) : f ▷ V ≫ (Y.2.β V hV).hom = (X.2.β V hV).hom ≫ V ◁ f

instance : Category (RelativeCenter D) where
  Hom := RelativeCenter.Hom D
  id X := ⟨𝟙 X.1, fun V hV => by
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.f ≫ g.f, fun V hV => by
    rw [comp_whiskerRight, Category.assoc, g.comm V hV, reassoc_of% (f.comm V hV),
      whiskerLeft_comp]⟩
  id_comp f := RelativeCenter.Hom.ext (Category.id_comp f.f)
  comp_id f := RelativeCenter.Hom.ext (Category.comp_id f.f)
  assoc f g h := RelativeCenter.Hom.ext (Category.assoc f.f g.f h.f)

def RelativeCenter.tensorObj (X Y : RelativeCenter D) : RelativeCenter D :=
  ⟨X.1 ⊗ Y.1,
    { β := fun V hV => α_ _ _ _ ≪≫ whiskerLeftIso X.1 (Y.2.β V hV) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (X.2.β V hV) Y.1 ≪≫ α_ _ _ _
      monoidal := fun V V' hV hV' h => by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
          X.2.monoidal V V' hV hV' h, Y.2.monoidal V V' hV hV' h]
        calc
          _ = 𝟙 _ ⊗≫ X.1 ◁ (Y.2.β V hV).hom ▷ V' ⊗≫
              (_ ◁ (Y.2.β V' hV').hom ≫ (X.2.β V hV).hom ▷ _) ⊗≫
                V ◁ (X.2.β V' hV').hom ▷ Y.1 ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      naturality := fun {V V'} hV hV' f => by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
        calc
          _ = 𝟙 _ ⊗≫ X.1 ◁ (Y.1 ◁ f ≫ (Y.2.β V' hV').hom) ⊗≫
              (X.2.β V' hV').hom ▷ Y.1 ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ X.1 ◁ (Y.2.β V hV).hom ⊗≫
              (X.1 ◁ f ≫ (X.2.β V' hV').hom) ▷ Y.1 ⊗≫ 𝟙 _ := by
            rw [Y.2.naturality hV hV' f]; monoidal
          _ = _ := by rw [X.2.naturality hV hV' f]; monoidal }⟩

def RelativeCenter.tensorUnit : RelativeCenter D :=
  ⟨𝟙_ C,
    { β := fun V _ => λ_ V ≪≫ (ρ_ V).symm
      monoidal := fun V V' _ _ _ => by
        simp only [Iso.trans_hom, Iso.symm_hom]; monoidal
      naturality := fun _ _ f => by
        rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
          leftUnitor_naturality_assoc, rightUnitor_inv_naturality f, Category.assoc] }⟩

instance : MonoidalCategory (RelativeCenter D) where
  tensorObj := RelativeCenter.tensorObj D
  whiskerLeft X Y₁ Y₂ f := ⟨X.1 ◁ f.f, fun V hV => by
    simp only [RelativeCenter.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ X.1 ◁ (f.f ▷ V ≫ (Y₂.2.β V hV).hom) ⊗≫
          (X.2.β V hV).hom ▷ Y₂.1 ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.1 ◁ (Y₁.2.β V hV).hom ⊗≫
          ((X.1 ⊗ V) ◁ f.f ≫ (X.2.β V hV).hom ▷ Y₂.1) ⊗≫ 𝟙 _ := by
        rw [f.comm V hV]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal⟩
  whiskerRight {X₁ X₂} f Y := ⟨f.f ▷ Y.1, fun V hV => by
    simp only [RelativeCenter.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (f.f ▷ (Y.1 ⊗ V) ≫ X₂.1 ◁ (Y.2.β V hV).hom) ⊗≫
          (X₂.2.β V hV).hom ▷ Y.1 ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X₁.1 ◁ (Y.2.β V hV).hom ⊗≫
          (f.f ▷ V ≫ (X₂.2.β V hV).hom) ▷ Y.1 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [f.comm V hV]; monoidal⟩
  tensorHom := fun {X₁ Y₁ X₂ Y₂} f g => ⟨f.f ⊗ₘ g.f, fun V hV => by
    have hl : (Y₁.1 ◁ g.f) ▷ V ≫ ((RelativeCenter.tensorObj D Y₁ Y₂).2.β V hV).hom =
        ((RelativeCenter.tensorObj D Y₁ X₂).2.β V hV).hom ≫ V ◁ Y₁.1 ◁ g.f := by
      simp only [RelativeCenter.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
        whiskerRightIso_hom]
      calc
        _ = 𝟙 _ ⊗≫ Y₁.1 ◁ (g.f ▷ V ≫ (Y₂.2.β V hV).hom) ⊗≫
            (Y₁.2.β V hV).hom ▷ Y₂.1 ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ Y₁.1 ◁ (X₂.2.β V hV).hom ⊗≫
            ((Y₁.1 ⊗ V) ◁ g.f ≫ (Y₁.2.β V hV).hom ▷ Y₂.1) ⊗≫ 𝟙 _ := by
          rw [g.comm V hV]; monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    have hr : f.f ▷ X₂.1 ▷ V ≫ ((RelativeCenter.tensorObj D Y₁ X₂).2.β V hV).hom =
        ((RelativeCenter.tensorObj D X₁ X₂).2.β V hV).hom ≫ V ◁ f.f ▷ X₂.1 := by
      simp only [RelativeCenter.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
        whiskerRightIso_hom]
      calc
        _ = 𝟙 _ ⊗≫ (f.f ▷ (X₂.1 ⊗ V) ≫ Y₁.1 ◁ (X₂.2.β V hV).hom) ⊗≫
            (Y₁.2.β V hV).hom ▷ X₂.1 ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ X₁.1 ◁ (X₂.2.β V hV).hom ⊗≫
            (f.f ▷ V ≫ (Y₁.2.β V hV).hom) ▷ X₂.1 ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
        _ = _ := by rw [f.comm V hV]; monoidal
    dsimp only [RelativeCenter.tensorObj] at hl hr ⊢
    rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc, hl, ← Category.assoc, hr,
      Category.assoc, MonoidalCategory.whiskerLeft_comp]⟩
  tensorUnit := RelativeCenter.tensorUnit D
  associator X Y Z :=
    { hom := ⟨(α_ X.1 Y.1 Z.1).hom, fun V hV => by
        simp only [RelativeCenter.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
          whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
        monoidal⟩
      inv := ⟨(α_ X.1 Y.1 Z.1).inv, fun V hV => by
        simp only [RelativeCenter.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
          whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
        monoidal⟩
      hom_inv_id := RelativeCenter.Hom.ext (Iso.hom_inv_id _)
      inv_hom_id := RelativeCenter.Hom.ext (Iso.inv_hom_id _) }
  leftUnitor X :=
    { hom := ⟨(λ_ X.1).hom, fun V hV => by
        simp only [RelativeCenter.tensorObj, RelativeCenter.tensorUnit, Iso.trans_hom,
          whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight]
        monoidal⟩
      inv := ⟨(λ_ X.1).inv, fun V hV => by
        simp only [RelativeCenter.tensorObj, RelativeCenter.tensorUnit, Iso.trans_hom,
          whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight]
        monoidal⟩
      hom_inv_id := RelativeCenter.Hom.ext (Iso.hom_inv_id _)
      inv_hom_id := RelativeCenter.Hom.ext (Iso.inv_hom_id _) }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.1).hom, fun V hV => by
        simp only [RelativeCenter.tensorObj, RelativeCenter.tensorUnit, Iso.trans_hom,
          whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp]
        monoidal⟩
      inv := ⟨(ρ_ X.1).inv, fun V hV => by
        simp only [RelativeCenter.tensorObj, RelativeCenter.tensorUnit, Iso.trans_hom,
          whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp]
        monoidal⟩
      hom_inv_id := RelativeCenter.Hom.ext (Iso.hom_inv_id _)
      inv_hom_id := RelativeCenter.Hom.ext (Iso.inv_hom_id _) }
  tensorHom_def f g := RelativeCenter.Hom.ext (MonoidalCategory.tensorHom_def f.f g.f)
  id_tensorHom_id X Y := RelativeCenter.Hom.ext (MonoidalCategory.id_tensorHom_id X.1 Y.1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    RelativeCenter.Hom.ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.f f₂.f g₁.f g₂.f)
  whiskerLeft_id X Y := RelativeCenter.Hom.ext (MonoidalCategory.whiskerLeft_id X.1 Y.1)
  id_whiskerRight X Y := RelativeCenter.Hom.ext (MonoidalCategory.id_whiskerRight X.1 Y.1)
  associator_naturality f₁ f₂ f₃ :=
    RelativeCenter.Hom.ext (MonoidalCategory.associator_naturality f₁.f f₂.f f₃.f)
  leftUnitor_naturality f :=
    RelativeCenter.Hom.ext (MonoidalCategory.leftUnitor_naturality f.f)
  rightUnitor_naturality f :=
    RelativeCenter.Hom.ext (MonoidalCategory.rightUnitor_naturality f.f)
  pentagon W X Y Z := RelativeCenter.Hom.ext (MonoidalCategory.pentagon W.1 X.1 Y.1 Z.1)
  triangle X Y := RelativeCenter.Hom.ext (MonoidalCategory.triangle X.1 Y.1)

def Center.toRelativeCenter : Center C ⥤ RelativeCenter D where
  obj X := ⟨X.1, ⟨fun V _ => X.2.β V, fun V V' _ _ _ => X.2.monoidal V V',
    fun _ _ f => X.2.naturality f⟩⟩
  map f := ⟨f.f, fun V _ => f.comm V⟩

section Unitary

variable (C) [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [DaggerCategory C]

class IsHermitianFusionCategory : Prop extends IsDaggerMonoidal C, IsStarCategory C where
  isFusionCategory : IsFusionCategory ℂ C
  nondegenerate {X : C} (f : 𝟙_ C ⟶ X) : (∀ g : 𝟙_ C ⟶ X, f ≫ g† = 0) → f = 0

open scoped ComplexOrder in
class IsUnitaryFusionCategory [IsAbsolutelySimple ℂ (𝟙_ C)] : Prop
    extends IsHermitianFusionCategory C where
  positive {X : C} (f : 𝟙_ C ⟶ X) : f ≠ 0 → 0 < IsAbsolutelySimple.scalar ℂ (f ≫ f†)

end Unitary

end CategoryTheory

open CategoryTheory MonoidalCategory

namespace ModularSymbol

variable {L : Type w} [Fintype L] [DecidableEq L] {Λ : LabelSet L}

structure Categorification (M : ModularSymbol Λ) (C : Type u) [Category.{v} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)] where
  isModular : RibbonCategory.IsModular C
  label : L ≃ SimpleClass C
  label_unit : Nonempty ((label Λ.unit).1.out ≅ 𝟙_ C)
  fusionCoeff_eq (i j k : L) : (fusionCoeff ℂ (label i) (label j) (label k) : ℚ) = M.N i j k
  sMatrix_eq (i j : L) : RibbonCategory.sMatrix C (label i) (label j) = M.sTilde i j
  twist_eq (i : L) : RibbonCategory.twistScalar (label i).1.out = M.twist i

end ModularSymbol
