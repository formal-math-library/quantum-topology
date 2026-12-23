/-
Readings of fillings with turned feet of loops.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.ClosingForms
import Canon.DGGPR.StateSpace.Proofs.Model.Coupons

/-!
# Turned readings

A coupon of a filling may be followed by endomorphisms of the feet of its loops.  An endomorphism
which passes the legs is read after the coupon.  So the twist of the two inner feet of adjacent
loops becomes `J` in two factors of the reading.

## Main definitions

* `FieldTheoryResults.DGGPR.innerTwist`: the twist of the inner strands of two loops.
* `FieldTheoryResults.DGGPR.turnCoupon`: a coupon followed by an endomorphism of the feet.

## Main results

* `FieldTheoryResults.DGGPR.couponReading_turn`, `FieldTheoryResults.DGGPR.couponReading_turn_join`.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR.Spanning DGGPR.StateSpace

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Feet

variable [RightRigidCategory C]

/-- The twist of the two inner strands of adjacent loops of colours `X` and `Y`. -/
def innerTwist (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    ((Xᘁ : C) ⊗ X) ⊗ ((Yᘁ : C) ⊗ Y) ≅ ((Xᘁ : C) ⊗ X) ⊗ ((Yᘁ : C) ⊗ Y) :=
  α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y) ≪≫
    whiskerLeftIso (Xᘁ : C) ((α_ X (Yᘁ : C) Y).symm ≪≫
      whiskerRightIso (θ.app (X ⊗ (Yᘁ : C))) Y ≪≫ α_ X (Yᘁ : C) Y) ≪≫
    (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).symm

/-- A coupon followed by an endomorphism of the feet of the loops. -/
def turnCoupon {g : ℕ} {r : List (C × Bool)} {X : Fin (g + 1) → C}
    (a : RibbonDiagramB.obj (loopRow (g + 1) X) ⟶ RibbonDiagramB.obj (loopRow (g + 1) X))
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X)) :=
  φ ≫ (rowSplit g r X).hom ≫ rowObj r ◁ a ≫ (rowSplit g r X).inv

end Feet

variable [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

section Readings

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {g : ℕ} {r : List (C × Bool)} {X : Fin (g + 1) → C}

/-- An endomorphism of the feet passing the legs is read after the coupon. -/
theorem couponReading_turn
    {a : RibbonDiagramB.obj (loopRow (g + 1) X) ⟶ RibbonDiagramB.obj (loopRow (g + 1) X)}
    {A : BraidRep.tensorPow F (g + 1) ⟶ BraidRep.tensorPow F (g + 1)}
    (h : loopLegs i (g + 1) X ≫ A = a ≫ loopLegs i (g + 1) X)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    couponReading k i g r X (turnCoupon a φ) = couponReading k i g r X φ ≫ A := by
  simp only [couponReading_eq_bend_comp, turnCoupon, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, h]
  rw [← Category.assoc φ, bend_comp, Category.assoc]

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- **The twist of inner feet reads as `J` in those factors.** -/
theorem couponReading_turn_join {J : F ⊗ F ≅ F ⊗ F}
    (hJ : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J.hom = (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
      (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
        (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y)) (j : Fin g)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    couponReading k i g r X
        (turnCoupon (atLoopPair g X j (innerTwist θ (X j.castSucc) (X j.succ)).hom) φ) =
      couponReading k i g r X φ ≫ (BraidRep.atPair J g j).hom :=
  couponReading_turn (loopLegs_comp_atPair J _ X j _ (by
    simpa [innerTwist] using toRightCoendLeg_pair_comp_join θ hJ (X j.castSucc) (X j.succ))) φ

end Readings

end General

end FieldTheoryResults.DGGPR

end
