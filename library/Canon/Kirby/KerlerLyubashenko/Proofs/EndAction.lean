/-
The action of the end of a ribbon category on the coend of its objects and duals.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.LegTurns
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence

/-!
# The action of the end on the coend

The end `E` of `X ⊗ Xᘁ` acts on the coend `F`: on the leg of `X` it acts through its projection
on the upward strand.  A point `α` of the coend gives the map `actOn α : E ⟶ F`, the action on
`α`, and the product, the unit and the ribbon morphism of `E` are read through it.

## Main definitions

* `Kirby.KL.legU`: the leg of the coend on `X ⊗ Xᘁ`.
* `Kirby.KL.endAct`: the action; `Kirby.KL.actOn`: the action on a point.
* `Kirby.KL.strandMap`: the endomorphism of the coend given by a natural endomorphism of the
  identity on the upward strand.

## Main results

* `Kirby.KL.one_actOn`, `Kirby.KL.mul_actOn`, `Kirby.KL.ribbon_actOn`, `Kirby.KL.comp_actOn`.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Canon Canon.SlicedTangle TensorCat
open Lyubashenko.Contraction CategoryTheory.RibbonCategory.EndConstruction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two contractions of inner factors may be made in either order. -/
theorem innerEval_assoc (A X Y Z : C) :
    innerEval A X (Yᘁ : C) ▷ (Y ⊗ Z) ≫ innerEval A Y Z =
      (α_ (A ⊗ (Xᘁ : C)) (X ⊗ (Yᘁ : C)) (Y ⊗ Z)).hom ≫
        (A ⊗ (Xᘁ : C)) ◁ innerEval X Y Z ≫ innerEval A X Z := by
  simp only [innerEval]
  calc _ = 𝟙 _ ⊗≫ A ◁ ((ε_ X (Xᘁ : C) ▷ ((Yᘁ : C) ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y (Yᘁ : C)) ▷ Z) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((((Xᘁ : C) ⊗ X) ◁ ε_ Y (Yᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ 𝟙_ C) ▷ Z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- The coevaluation is a left unit of the contraction. -/
theorem coevaluation_innerEval (X Z : C) :
    η_ X (Xᘁ : C) ▷ (X ⊗ Z) ≫ innerEval X X Z = (λ_ (X ⊗ Z)).hom := by
  simp only [innerEval]
  calc _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- The twisted braiding that carries `A ⊗ Bᘁ` to `Bᘁ ⊗ A`. -/
def legIso (A B : C) : A ⊗ (Bᘁ : C) ≅ (Bᘁ : C) ⊗ A :=
  whiskerRightIso (Canon.RibbonCategory.twist A) (Bᘁ : C) ≪≫ β_ A (Bᘁ : C)

theorem legIso_natural_left {A A' : C} (f : A ⟶ A') (B : C) :
    f ▷ (Bᘁ : C) ≫ (legIso A' B).hom = (legIso A B).hom ≫ (Bᘁ : C) ◁ f := by
  simp only [legIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, Canon.RibbonCategory.twist_naturality, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left]

theorem legIso_natural_right (A : C) {B B' : C} (f : B ⟶ B') :
    A ◁ rightAdjointMate f ≫ (legIso A B).hom =
      (legIso A B').hom ≫ rightAdjointMate f ▷ A := by
  simp only [legIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right]

variable {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)

/-- The leg of the coend on `X ⊗ Xᘁ`. -/
def legU (X : C) : X ⊗ (Xᘁ : C) ⟶ F := (legIso X X).hom ≫ j X

variable {j} (hj : IsRightDualCoend F j)

/-- The leg on a pair with its left end pointing up is the leg on `X ⊗ Xᘁ`. -/
theorem pairLeg_up_eq (X : C) :
    pairLeg j (X, true) = X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv := by
  refine (pairLeg_up X).trans ?_
  change (X ◁ (ρ_ (Xᘁ : C)).hom ≫ (Canon.RibbonCategory.twist X).hom ▷ (Xᘁ : C) ≫
    (β_ X (Xᘁ : C)).hom) ≫ j X ≫ (ρ_ F).inv = X ◁ (ρ_ (Xᘁ : C)).hom ≫
      (((Canon.RibbonCategory.twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫ j X) ≫ (ρ_ F).inv
  simp only [Category.assoc]

include hj

theorem legU_natural {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ legU j Y = X ◁ rightAdjointMate f ≫ legU j X := by
  rw [legU, legU, reassoc_of% legIso_natural_left f Y, reassoc_of% legIso_natural_right X f,
    hj.dinatural f]

/-- Beside an object the legs are universal. -/
theorem existsUnique_legU_desc (P : C) {Z : C} (k : ∀ X : C, P ⊗ (X ⊗ (Xᘁ : C)) ⟶ Z)
    (hk : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      P ◁ (f ▷ (Yᘁ : C)) ≫ k Y = P ◁ (X ◁ rightAdjointMate f) ≫ k X) :
    ∃! a : P ⊗ F ⟶ Z, ∀ X : C, P ◁ legU j X ≫ a = k X := by
  obtain ⟨a, ha, hu⟩ := existsUnique_whisker_comp hj P (𝟙_ C)
    (fun X => P ◁ ((ρ_ _).hom ≫ (legIso X X).inv) ≫ k X) fun A B g => by
      have e₁ : rightAdjointMate g ▷ A ≫ (legIso A A).inv =
          (legIso A B).inv ≫ A ◁ rightAdjointMate g := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← legIso_natural_right, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have e₂ : (Bᘁ : C) ◁ g ≫ (legIso B B).inv = (legIso A B).inv ≫ g ▷ (Bᘁ : C) := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← legIso_natural_left, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      simp only [← whiskerLeft_comp_assoc, rightUnitor_naturality_assoc, e₁, e₂]
      simp only [whiskerLeft_comp, Category.assoc, hk g]
  refine ⟨P ◁ (ρ_ F).inv ≫ a, fun X => ?_, fun b hb => ?_⟩
  · show P ◁ legU j X ≫ P ◁ (ρ_ F).inv ≫ a = k X
    rw [← whiskerLeft_comp_assoc, rightUnitor_inv_naturality, legU, comp_whiskerRight,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ha, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc]
    simp
  · rw [← hu (P ◁ (ρ_ F).hom ≫ b) fun X => ?_, whiskerLeft_inv_hom_assoc]
    rw [← whiskerLeft_comp_assoc, rightUnitor_naturality, ← hb X, ← whiskerLeft_comp_assoc]
    simp [legU]

/-- The legs beside an object are jointly epimorphic. -/
theorem legU_hom_ext {P Z : C} {a b : P ⊗ F ⟶ Z}
    (e : ∀ X : C, P ◁ legU j X ≫ a = P ◁ legU j X ≫ b) : a = b := by
  obtain ⟨c, -, hu⟩ := existsUnique_legU_desc hj P (fun X => P ◁ legU j X ≫ b) fun X Y f => by
    simp only [← whiskerLeft_comp_assoc, legU_natural hj f]
  rw [hu a e, hu b fun _ => rfl]

/-- A natural endomorphism of the identity gives an endomorphism of the coend through the upward
strand. -/
theorem existsUnique_strandMap (n : 𝟭 C ⟶ 𝟭 C) :
    ∃! a : F ⟶ F, ∀ X : C, legU j X ≫ a = n.app X ▷ (Xᘁ : C) ≫ legU j X := by
  obtain ⟨a, ha, hu⟩ := existsUnique_legU_desc hj (𝟙_ C)
    (fun X => (λ_ (X ⊗ (Xᘁ : C))).hom ≫ n.app X ▷ (Xᘁ : C) ≫ legU j X) fun X Y f => by
      simp only [leftUnitor_naturality_assoc, ← comp_whiskerRight_assoc]
      rw [show f ≫ n.app Y = n.app X ≫ f from n.naturality f, comp_whiskerRight_assoc]
      exact congrArg ((λ_ _).hom ≫ ·) ((congrArg (n.app X ▷ (Yᘁ : C) ≫ ·)
        (legU_natural hj f)).trans (whisker_exchange_assoc _ _ _).symm)
  refine ⟨(λ_ F).inv ≫ a, fun X => ?_, fun b hb => ?_⟩
  · show legU j X ≫ (λ_ F).inv ≫ a = _
    rw [leftUnitor_inv_naturality_assoc, ha, Iso.inv_hom_id_assoc]
  · rw [← hu ((λ_ F).hom ≫ b) fun X => ?_, Iso.inv_hom_id_assoc]
    rw [leftUnitor_naturality_assoc, hb]

/-- The endomorphism of the coend of a natural endomorphism on the upward strand. -/
def strandMap (n : 𝟭 C ⟶ 𝟭 C) : F ⟶ F := (existsUnique_strandMap hj n).exists.choose

theorem legU_strandMap (n : 𝟭 C ⟶ 𝟭 C) (X : C) :
    legU j X ≫ strandMap hj n = n.app X ▷ (Xᘁ : C) ≫ legU j X :=
  (existsUnique_strandMap hj n).exists.choose_spec X

/-- A wedge acts on the coend. -/
theorem existsUnique_act {M : C} (π : ∀ X : C, M ⟶ X ⊗ (Xᘁ : C))
    (hπ : ∀ {X Y : C} (f : X ⟶ Y),
      π X ≫ f ▷ (Xᘁ : C) = π Y ≫ Y ◁ rightAdjointMate f) :
    ∃! a : M ⊗ F ⟶ F, ∀ X : C, M ◁ legU j X ≫ a =
      π X ▷ (X ⊗ (Xᘁ : C)) ≫ innerEval X X (Xᘁ : C) ≫ legU j X :=
  existsUnique_legU_desc hj M
    (fun X => π X ▷ (X ⊗ (Xᘁ : C)) ≫ innerEval X X (Xᘁ : C) ≫ legU j X) fun X Y f => by
      rw [whisker_exchange_assoc, ← reassoc_of% innerEval_slide Y (Yᘁ : C) f,
        ← comp_whiskerRight_assoc, ← hπ, comp_whiskerRight_assoc,
        reassoc_of% innerEval_naturality_left f X (Yᘁ : C), legU_natural hj,
        ← reassoc_of% innerEval_naturality_right X X (rightAdjointMate f), whisker_exchange_assoc]

variable [CategoryTheory.RibbonCategory C] (E : CategoryTheory.RibbonCategory.LyubashenkoEnd C)

/-- The action of the end on the coend. -/
def endAct : E.obj ⊗ F ⟶ F :=
  (existsUnique_act hj E.π E.dinatural).exists.choose

theorem legU_endAct (X : C) : E.obj ◁ legU j X ≫ endAct hj E =
    E.π X ▷ (X ⊗ (Xᘁ : C)) ≫ innerEval X X (Xᘁ : C) ≫ legU j X :=
  (existsUnique_act hj E.π E.dinatural).exists.choose_spec X

/-- The unit of the end acts as the identity. -/
theorem one_endAct : E.one ▷ F ≫ endAct hj E = (λ_ F).hom := by
  refine legU_hom_ext hj fun X => ?_
  rw [whisker_exchange_assoc, legU_endAct, ← comp_whiskerRight_assoc, E.one_π,
    reassoc_of% coevaluation_innerEval X (Xᘁ : C), leftUnitor_naturality]

/-- The product of the end acts as one action after the other. -/
theorem mul_endAct :
    E.mul ▷ F ≫ endAct hj E = (α_ _ _ F).hom ≫ E.obj ◁ endAct hj E ≫ endAct hj E := by
  refine legU_hom_ext hj fun X => ?_
  have e : (α_ X (Xᘁ : C) (X ⊗ (Xᘁ : C))).hom ≫ X ◁ (α_ (Xᘁ : C) X (Xᘁ : C)).inv ≫
      X ◁ (ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ≫ X ◁ (λ_ (Xᘁ : C)).hom = innerEval X X (Xᘁ : C) := rfl
  rw [whisker_exchange_assoc, legU_endAct, ← comp_whiskerRight_assoc, E.mul_π, e,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, legU_endAct,
    comp_whiskerRight_assoc, reassoc_of% innerEval_assoc X X X (Xᘁ : C)]
  simp only [whiskerLeft_comp, Category.assoc, legU_endAct, whisker_exchange_assoc]
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc]

/-- The action on a point of the coend. -/
def actOn (a : 𝟙_ C ⟶ F) : E.obj ⟶ F := (ρ_ E.obj).inv ≫ E.obj ◁ a ≫ endAct hj E

/-- The unit acts on a point to the point. -/
theorem one_actOn (a : 𝟙_ C ⟶ F) : E.one ≫ actOn hj E a = a := by
  rw [actOn, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, one_endAct,
    leftUnitor_naturality, ← unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- A product acts on a point by the factors one after the other. -/
theorem mul_actOn (a : 𝟙_ C ⟶ F) :
    E.mul ≫ actOn hj E a = E.obj ◁ actOn hj E a ≫ endAct hj E := by
  rw [actOn, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, mul_endAct,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  simp

/-- The ribbon morphism acts as the twist of the upward strand. -/
theorem ribbon_endAct (n : 𝟭 C ⟶ 𝟭 C)
    (hn : ∀ X : C, n.app X = (BalancedCategory.twist X).hom) :
    E.ribbon.hom ▷ F ≫ endAct hj E = endAct hj E ≫ strandMap hj n := by
  refine legU_hom_ext hj fun X => ?_
  rw [whisker_exchange_assoc, legU_endAct, ← comp_whiskerRight_assoc, E.ribbon_π,
    comp_whiskerRight_assoc, ← hn, reassoc_of% innerEval_naturality_left (n.app X) X (Xᘁ : C),
    ← legU_strandMap, reassoc_of% legU_endAct hj E X]

/-- The ribbon morphism acts on a point as the twist after the action. -/
theorem ribbon_actOn (a : 𝟙_ C ⟶ F) (n : 𝟭 C ⟶ 𝟭 C)
    (hn : ∀ X : C, n.app X = (BalancedCategory.twist X).hom) :
    E.ribbon.hom ≫ actOn hj E a = actOn hj E a ≫ strandMap hj n := by
  rw [actOn, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ribbon_endAct hj E n hn]
  simp only [Category.assoc]

/-- A point of the end given by a natural endomorphism of the identity acts as that endomorphism
on the upward strand. -/
theorem comp_actOn (L : 𝟙_ C ⟶ E.obj) (a : 𝟙_ C ⟶ F) (n : 𝟭 C ⟶ 𝟭 C)
    (hL : ∀ X : C, L ≫ E.π X = η_ X (Xᘁ : C) ≫ n.app X ▷ (Xᘁ : C)) :
    L ≫ actOn hj E a = a ≫ strandMap hj n := by
  have e : L ▷ F ≫ endAct hj E = (λ_ F).hom ≫ strandMap hj n := by
    refine legU_hom_ext hj fun X => ?_
    rw [whisker_exchange_assoc, legU_endAct, ← comp_whiskerRight_assoc, hL,
      comp_whiskerRight_assoc, reassoc_of% innerEval_naturality_left (n.app X) X (Xᘁ : C),
      reassoc_of% coevaluation_innerEval X (Xᘁ : C), leftUnitor_naturality_assoc, legU_strandMap]
  rw [actOn, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, e,
    leftUnitor_naturality_assoc, ← unitors_inv_equal, Iso.inv_hom_id_assoc]

end Kirby.KL
