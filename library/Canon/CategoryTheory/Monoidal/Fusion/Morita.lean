import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Monoidal.Action.Balanced
import Canon.CategoryTheory.Monoidal.Fusion.FusionCat
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.CategoryTheory.Monoidal.Module.Rex
import Canon.CategoryTheory.Monoidal.TwistedCenter
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Fusion categories with any unit, their bimodule categories and the Drinfeld cocentre

* `CategoryTheory.MultiFus`, `CategoryTheory.Fus`: fusion categories in the sense of Freed and
  Teleman, whose unit object need not be simple.
* `CategoryTheory.Fus.Hom`, `CategoryTheory.MultiFus.Bimodule`: finite semisimple bimodule
  categories.
* `CategoryTheory.rightDoubleDual`, `CategoryTheory.DrinfeldCocenter`: the double dual functor and
  the centre twisted by it.
-/

universe w v u

namespace CategoryTheory

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction

namespace RexCat

/-- A monoidal structure on a finitely cocomplete `k`-linear category makes it a tensor category
when the tensor product is `k`-bilinear and right exact in each variable. -/
class IsTensorCategory (k : Type w) [CommRing k] (A : RexCat.{w, v, u} k) [MonoidalCategory A] :
    Prop where
  isBilinear_tensor : IsBilinear k (C := A) (D := A) (E := A) (curriedTensor A)

end RexCat

/-- A fusion category in the sense of Freed and Teleman, whose unit object need not be simple:
a rigid monoidal abelian `k`-linear category, with bilinear tensor product, that is finite and
semisimple.

See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.4
Convention: 'fusion category' as in the source, which does not assume a simple unit (Freed–Teleman, Remark 1.11(2)): its tensor categories are the algebra objects of `Cat_ℂ`, so this is a multifusion category in the terminology of Etingof–Gelaki–Nikshych–Ostrik; any field `k` (source: `ℂ`). -/
structure MultiFus (k : Type w) [Field k] where
  carrier : Type u
  [str : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RigidCategory carrier]
  [isMultifusion : IsMultifusionCategory k carrier]

attribute [instance] MultiFus.str MultiFus.abelian MultiFus.linear MultiFus.monoidal
  MultiFus.monoidalPreadditive MultiFus.monoidalLinear MultiFus.rigid MultiFus.isMultifusion

/-- An object of the 3-category `Fus` of Freed and Teleman: a fusion category in their sense,
that is a `MultiFus`; the unit object need not be simple (`FusionCat` is the case of a simple
unit). -/
structure Fus (k : Type w) [Field k] extends MultiFus.{w, v, u} k

/-- A 1-morphism of `Fus` from `A` to `B`: a finite semisimple `A`-`B`-bimodule category, linear
in each variable. -/
structure Fus.Hom {k : Type w} [Field k] (A B : Fus.{w, v, u} k) where
  carrier : Type u
  [str : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [left : MonoidalLeftAction A.carrier carrier]
  [right : MonoidalRightAction B.carrier carrier]
  [bimodule : BimoduleAction A.carrier B.carrier carrier]
  isFiniteSemisimple : MonoidalLeftAction.IsFiniteSemisimple k A.carrier carrier
  linear_right : (∀ b : B.carrier, ∃ _ : (MonoidalRightAction.actionRight carrier b).Additive,
      (MonoidalRightAction.actionRight carrier b).Linear k) ∧ ∀ m : carrier,
    ∃ _ : (MonoidalRightAction.actionLeft B.carrier m).Additive,
      (MonoidalRightAction.actionLeft B.carrier m).Linear k

attribute [instance] Fus.Hom.str Fus.Hom.abelian Fus.Hom.linear Fus.Hom.left Fus.Hom.right
  Fus.Hom.bimodule

/-- A 1-morphism from `A` to `B` among fusion categories whose units need not be simple: an
`A`-`B`-bimodule category, linear in each variable, whose underlying `k`-linear category is
finite semisimple abelian.

See more: freed-teleman-gapped-boundary-3d p.5
See more: freed-teleman-gapped-boundary-3d p.4
Convention: any field `k` (source: `ℂ`); the bimodule functors and their natural transformations are the higher morphisms and are no part of this structure. -/
structure MultiFus.Bimodule {k : Type w} [Field k] (A B : MultiFus.{w, v, u} k) where
  carrier : Type u
  [str : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [left : MonoidalLeftAction A.carrier carrier]
  [right : MonoidalRightAction B.carrier carrier]
  [bimodule : BimoduleAction A.carrier B.carrier carrier]
  isFiniteSemisimple : MonoidalLeftAction.IsFiniteSemisimple k A.carrier carrier
  linear_right : (∀ b : B.carrier, ∃ _ : (MonoidalRightAction.actionRight carrier b).Additive,
      (MonoidalRightAction.actionRight carrier b).Linear k) ∧ ∀ m : carrier,
    ∃ _ : (MonoidalRightAction.actionLeft B.carrier m).Additive,
      (MonoidalRightAction.actionLeft B.carrier m).Linear k

attribute [instance] MultiFus.Bimodule.str MultiFus.Bimodule.abelian MultiFus.Bimodule.linear
  MultiFus.Bimodule.left MultiFus.Bimodule.right MultiFus.Bimodule.bimodule

/-- The fusion category with simple unit, as an object of `Fus`. -/
def FusionCat.toFus {k : Type w} [Field k] (A : FusionCat.{w, v, u} k) : Fus.{w, v, u} k where
  carrier := A.carrier

/-- A 1-morphism of `Fus`, read as a bimodule category between the underlying objects. The unit
objects of `A` and `B` need not be simple, so no bimodule category is left out. -/
def Fus.Hom.toBimodule {k : Type w} [Field k] {A B : Fus.{w, v, u} k} (M : A.Hom B) :
    A.toMultiFus.Bimodule B.toMultiFus where
  carrier := M.carrier
  left := M.left
  right := M.right
  bimodule := M.bimodule
  isFiniteSemisimple := M.isFiniteSemisimple
  linear_right := M.linear_right

section DrinfeldCocenter

open ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private def pairingMate {X X' : C} (Y Y' : C) [ExactPairing X Y] [ExactPairing X' Y']
    (f : X ⟶ X') : Y' ⟶ Y :=
  (ρ_ _).inv ≫ Y' ◁ η_ X Y ≫ Y' ◁ f ▷ Y ≫ (α_ _ _ _).inv ≫ ε_ X' Y' ▷ Y ≫ (λ_ _).hom


private theorem pairingMate_evaluation {X X' Y Y' : C} [ExactPairing X Y] [ExactPairing X' Y']
    (f : X ⟶ X') : pairingMate Y Y' f ▷ X ≫ ε_ X Y = Y' ◁ f ≫ ε_ X' Y' := by
  let : HasRightDual X := ⟨Y⟩
  let : HasRightDual X' := ⟨Y'⟩
  exact rightAdjointMate_comp_evaluation f


private theorem eq_of_evaluation {X Y Z : C} [ExactPairing X Y] (f : Z ⟶ Y) :
    f = (ρ_ Z).inv ≫ Z ◁ η_ X Y ≫ (α_ Z X Y).inv ≫ (f ▷ X ≫ ε_ X Y) ▷ Y ≫ (λ_ Y).hom := by
  calc
    f = f ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ Y ◁ η_ X Y) ⊗≫ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem ext_of_evaluation {X Y Z : C} [ExactPairing X Y] {f g : Z ⟶ Y}
    (h : f ▷ X ≫ ε_ X Y = g ▷ X ≫ ε_ X Y) : f = g := by
  rw [eq_of_evaluation (X := X) f, eq_of_evaluation (X := X) g, h]

private theorem pairingMate_comp {X X' X'' Y Y' Y'' : C} [ExactPairing X Y] [ExactPairing X' Y']
    [ExactPairing X'' Y''] (f : X ⟶ X') (g : X' ⟶ X'') :
    pairingMate Y Y'' (f ≫ g) = pairingMate Y' Y'' g ≫ pairingMate Y Y' f := by
  apply ext_of_evaluation (X := X)
  rw [comp_whiskerRight, Category.assoc, pairingMate_evaluation, pairingMate_evaluation,
    ← whisker_exchange_assoc, pairingMate_evaluation, MonoidalCategory.whiskerLeft_comp_assoc]

private theorem pairingMate_id {X Y : C} [ExactPairing X Y] : pairingMate Y Y (𝟙 X) = 𝟙 Y := by
  apply ext_of_evaluation (X := X)
  rw [pairingMate_evaluation]; simp


private theorem rightAdjointMate_eq_pairingMate {X X' : C} [HasRightDual X] [HasRightDual X']
    (f : X ⟶ X') : fᘁ = pairingMate Xᘁ X'ᘁ f := rfl


private theorem pairingMate_whiskerRight {X₁ X₁' X₂ Y₁ Y₁' Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₁' Y₁'] [ExactPairing X₂ Y₂] (f : X₁ ⟶ X₁') :
    pairingMate (Y₂ ⊗ Y₁) (Y₂ ⊗ Y₁') (f ▷ X₂) = Y₂ ◁ pairingMate Y₁ Y₁' f := by
  symm
  apply ext_of_evaluation (X := X₁ ⊗ X₂)
  rw [pairingMate_evaluation, tensor_evaluation, tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Y₂ ◁ ((pairingMate Y₁ Y₁' f ▷ X₁ ≫ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁' ◁ f ≫ ε_ X₁' Y₁') ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by
      rw [pairingMate_evaluation]
    _ = _ := by monoidal

private theorem pairingMate_whiskerLeft {X₁ X₂ X₂' Y₁ Y₂ Y₂' : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] [ExactPairing X₂' Y₂'] (g : X₂ ⟶ X₂') :
    pairingMate (Y₂ ⊗ Y₁) (Y₂' ⊗ Y₁) (X₁ ◁ g) = pairingMate Y₂ Y₂' g ▷ Y₁ := by
  symm
  apply ext_of_evaluation (X := X₁ ⊗ X₂)
  rw [pairingMate_evaluation, tensor_evaluation, tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (pairingMate Y₂ Y₂' g ▷ ((Y₁ ⊗ X₁) ⊗ X₂) ≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂)) ⊗≫
        ε_ X₂ Y₂ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y₂' ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ (pairingMate Y₂ Y₂' g ▷ X₂ ≫ ε_ X₂ Y₂) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y₂' ◁ (ε_ X₁ Y₁ ▷ X₂ ≫ 𝟙_ C ◁ g) ⊗≫ ε_ X₂' Y₂' := by
      rw [pairingMate_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Y₂' ◁ ((Y₁ ⊗ X₁) ◁ g ≫ ε_ X₁ Y₁ ▷ X₂') ⊗≫ ε_ X₂' Y₂' := by
      rw [whisker_exchange]
    _ = _ := by monoidal

private theorem pairingMate_associator {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] [ExactPairing X₃ Y₃] :
    pairingMate (Y₃ ⊗ (Y₂ ⊗ Y₁)) ((Y₃ ⊗ Y₂) ⊗ Y₁) (α_ X₁ X₂ X₃).hom = (α_ Y₃ Y₂ Y₁).hom := by
  symm
  apply ext_of_evaluation (X := (X₁ ⊗ X₂) ⊗ X₃)
  rw [pairingMate_evaluation]
  simp only [tensor_evaluation]
  monoidal

private theorem unit_evaluation : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl

private theorem pairingMate_leftUnitor_hom {X Y : C} [ExactPairing X Y] :
    pairingMate (Y ⊗ 𝟙_ C) Y (λ_ X).hom = (ρ_ Y).inv := by
  symm
  apply ext_of_evaluation (X := 𝟙_ C ⊗ X)
  rw [pairingMate_evaluation]
  simp only [tensor_evaluation, unit_evaluation]
  monoidal

private theorem pairingMate_leftUnitor_inv {X Y : C} [ExactPairing X Y] :
    pairingMate Y (Y ⊗ 𝟙_ C) (λ_ X).inv = (ρ_ Y).hom := by
  symm
  apply ext_of_evaluation (X := X)
  rw [pairingMate_evaluation]
  simp only [tensor_evaluation, unit_evaluation]
  monoidal

private theorem pairingMate_rightUnitor_hom {X Y : C} [ExactPairing X Y] :
    pairingMate (𝟙_ C ⊗ Y) Y (ρ_ X).hom = (λ_ Y).inv := by
  symm
  apply ext_of_evaluation (X := X ⊗ 𝟙_ C)
  rw [pairingMate_evaluation]
  simp only [tensor_evaluation, unit_evaluation]
  monoidal

private theorem pairingMate_rightUnitor_inv {X Y : C} [ExactPairing X Y] :
    pairingMate Y (𝟙_ C ⊗ Y) (ρ_ X).inv = (λ_ Y).hom := by
  symm
  apply ext_of_evaluation (X := X)
  rw [pairingMate_evaluation]
  simp only [tensor_evaluation, unit_evaluation]
  monoidal


variable [RightRigidCategory C]

variable (C) in
def rightDoubleDual : C ⥤ C where
  obj X := (Xᘁ)ᘁ
  map f := (fᘁ)ᘁ
  map_id X := by simp only [rightAdjointMate_id]
  map_comp f g := by simp only [comp_rightAdjointMate]


private theorem rightDualTensorIso_hom_eq (X Y : C) :
    (rightDualTensorIso X Y).hom = pairingMate ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C) (𝟙 (X ⊗ Y)) :=
  rfl

private theorem rightDualTensorIso_inv_eq (X Y : C) :
    (rightDualTensorIso X Y).inv = pairingMate ((X ⊗ Y)ᘁ : C) ((Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 (X ⊗ Y)) :=
  rfl

private theorem rightDoubleDual_map_eq {X Y : C} (f : X ⟶ Y) :
    (rightDoubleDual C).map f =
      pairingMate ((Yᘁ)ᘁ : C) ((Xᘁ)ᘁ : C) (pairingMate (Xᘁ : C) (Yᘁ : C) f) :=
  rfl


private theorem rightDoubleDual_μ_eq (X Y : C) :
    (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ =
      pairingMate (((X ⊗ Y)ᘁ)ᘁ : C) (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) (rightDualTensorIso X Y).hom := by
  rw [rightDualTensorIso_inv_eq, rightAdjointMate_eq_pairingMate, ← pairingMate_comp,
    Category.comp_id]

private theorem rightDoubleDual_μinv_eq (X Y : C) :
    ((rightDualTensorIso X Y).inv)ᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom =
      pairingMate (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) (((X ⊗ Y)ᘁ)ᘁ : C) (rightDualTensorIso X Y).inv := by
  rw [rightDualTensorIso_hom_eq, rightAdjointMate_eq_pairingMate, ← pairingMate_comp,
    Category.id_comp]


variable (C) in
def unitRightDualIso : 𝟙_ C ≅ (RightRigidCategory.rightDual (𝟙_ C)).rightDual :=
  rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact


private theorem unitRightDualIso_inv_eq : (unitRightDualIso C).inv =
    pairingMate (𝟙_ C) (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual _))
      (𝟙 (𝟙_ C)) := rfl


variable (C) in
instance rightDoubleDual.monoidal : (rightDoubleDual C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso :=
      { hom := pairingMate
          (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual _))ᘁ (𝟙_ C)
          (unitRightDualIso C).inv
        inv := pairingMate (𝟙_ C)
          (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual _))ᘁ
          (unitRightDualIso C).hom
        hom_inv_id := by
          dsimp only [rightDoubleDual]
          rw [← pairingMate_comp, Iso.hom_inv_id, pairingMate_id]
        inv_hom_id := by
          dsimp only [rightDoubleDual]
          rw [← pairingMate_comp, Iso.inv_hom_id, pairingMate_id] }
    μIso X Y :=
      { hom := (rightDualTensorIso Yᘁ Xᘁ).inv ≫ (rightDualTensorIso X Y).homᘁ
        inv := (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom
        hom_inv_id := by
          dsimp only [rightDoubleDual]
          rw [rightDoubleDual_μ_eq, rightDoubleDual_μinv_eq, ← pairingMate_comp, Iso.inv_hom_id,
            pairingMate_id]
        inv_hom_id := by
          dsimp only [rightDoubleDual]
          rw [rightDoubleDual_μ_eq, rightDoubleDual_μinv_eq, ← pairingMate_comp, Iso.hom_inv_id,
            pairingMate_id] }
    μIso_hom_natural_left := fun {X Y} f X' => by
      rw [rightDoubleDual_map_eq, rightDoubleDual_map_eq]
      dsimp only [rightDoubleDual]
      rw [rightDoubleDual_μ_eq, rightDoubleDual_μ_eq, ← pairingMate_whiskerLeft (X₁ := X'ᘁ),
        ← pairingMate_comp, ← pairingMate_comp]
      congr 1
      rw [rightDualTensorIso_hom_eq, rightDualTensorIso_hom_eq,
        ← pairingMate_whiskerRight (X₂ := X'), ← pairingMate_comp, ← pairingMate_comp,
        Category.id_comp, Category.comp_id]
    μIso_hom_natural_right := fun {X Y} X' f => by
      rw [rightDoubleDual_map_eq, rightDoubleDual_map_eq]
      dsimp only [rightDoubleDual]
      rw [rightDoubleDual_μ_eq, rightDoubleDual_μ_eq, ← pairingMate_whiskerRight (X₂ := X'ᘁ),
        ← pairingMate_comp, ← pairingMate_comp]
      congr 1
      rw [rightDualTensorIso_hom_eq, rightDualTensorIso_hom_eq,
        ← pairingMate_whiskerLeft (X₁ := X'), ← pairingMate_comp, ← pairingMate_comp,
        Category.id_comp, Category.comp_id]
    associativity := fun X Y Z => by
      rw [rightDoubleDual_map_eq]
      dsimp only [rightDoubleDual]
      rw [rightDoubleDual_μ_eq, rightDoubleDual_μ_eq, rightDoubleDual_μ_eq, rightDoubleDual_μ_eq,
        ← pairingMate_whiskerLeft (X₁ := Zᘁ), ← pairingMate_whiskerRight (X₂ := Xᘁ),
        ← pairingMate_associator (X₁ := Zᘁ) (X₂ := Yᘁ) (X₃ := Xᘁ) (Y₁ := (Zᘁ)ᘁ)
          (Y₂ := (Yᘁ)ᘁ) (Y₃ := (Xᘁ)ᘁ),
        ← pairingMate_comp, ← pairingMate_comp, ← pairingMate_comp, ← pairingMate_comp]
      congr 1
      rw [rightDualTensorIso_hom_eq X Y, rightDualTensorIso_hom_eq Y Z,
        ← pairingMate_whiskerRight (X₂ := Z), ← pairingMate_whiskerLeft (X₁ := X),
        ← pairingMate_associator (X₁ := X) (X₂ := Y) (X₃ := Z) (Y₁ := Xᘁ) (Y₂ := Yᘁ)
          (Y₃ := Zᘁ),
        rightDualTensorIso_hom_eq, rightDualTensorIso_hom_eq]
      simp only [← pairingMate_comp, Category.id_comp, Category.comp_id,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    left_unitality := fun X => by
      rw [rightDoubleDual_map_eq]
      dsimp only [rightDoubleDual]
      rw [rightDoubleDual_μ_eq, ← pairingMate_rightUnitor_inv (X := Xᘁ),
        ← pairingMate_whiskerLeft (X₁ := Xᘁ) (Y₁ := (Xᘁ)ᘁ), ← pairingMate_comp,
        ← pairingMate_comp]
      congr 1
      rw [← pairingMate_leftUnitor_hom (X := X), rightDualTensorIso_hom_eq,
        unitRightDualIso_inv_eq, ← pairingMate_whiskerRight (X₂ := X) (Y₂ := Xᘁ)]
      simp only [← pairingMate_comp, Category.id_comp, id_whiskerRight]
    right_unitality := fun X => by
      rw [rightDoubleDual_map_eq]
      dsimp only [rightDoubleDual]
      rw [rightDoubleDual_μ_eq, ← pairingMate_leftUnitor_inv (X := Xᘁ),
        ← pairingMate_whiskerRight (X₂ := Xᘁ) (Y₂ := (Xᘁ)ᘁ), ← pairingMate_comp,
        ← pairingMate_comp]
      congr 1
      rw [← pairingMate_rightUnitor_hom (X := X), rightDualTensorIso_hom_eq,
        unitRightDualIso_inv_eq, ← pairingMate_whiskerLeft (X₁ := X) (Y₁ := Xᘁ)]
      simp only [← pairingMate_comp, Category.id_comp, MonoidalCategory.whiskerLeft_id] }

variable (C) in
abbrev DrinfeldCocenter : Type (max u v) := TwistedCenter (rightDoubleDual C)

end DrinfeldCocenter

end CategoryTheory
