/-
The morphisms that coupons on a row and on the feet of loops read as.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDiagram
import Canon.DGGPR.StateSpace.Proofs.LoopLegs
import Canon.DGGPR.StateSpace.Proofs.Model.RowSites
import Canon.DGGPR.StateSpace.Proofs.Presentation.Bend
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.DefectTQFT.Proofs.RT.Handlebody.RowTurns
import Canon.Lemmas.RibbonGraph.Eval.TensorList

/-!
# Readings of coupons on loops

A coupon of a filling of a handlebody has the ends of a row and the feet of the loops.  Followed
by the legs of the coend on the feet and bent on the row, it reads as a morphism from the dual of
the object of the row to a power of the coend.  With epimorphic legs and a projective dual, all
such morphisms are readings.  When the row has two parts, the reading starts from the product of
their duals in the opposite order, and a cap on a part puts the vector of the cap into its factor.

## Main definitions

* `FieldTheoryResults.DGGPR.rowSplit`.
* `FieldTheoryResults.DGGPR.couponReading`, `FieldTheoryResults.DGGPR.pairReading`.
* `FieldTheoryResults.DGGPR.capLeftCoupon`, `FieldTheoryResults.DGGPR.capRightCoupon`.
* `FieldTheoryResults.DGGPR.fingerCap`: the cap of the two points of a finger.

## Main results

* `FieldTheoryResults.DGGPR.surjective_couponReading`, `FieldTheoryResults.DGGPR.surjective_pairReading`.
* `FieldTheoryResults.DGGPR.couponReading_capLeft`, `FieldTheoryResults.DGGPR.couponReading_capRight`.
* `FieldTheoryResults.DGGPR.capVector_fingerCap_ne_zero`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Spanning DGGPR.StateSpace
open TensorCat
open DefectTQFT.HandlebodyModel (rowAppendIso)

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Rows

variable [RightRigidCategory C]

/-- The object of the pairs of feet of loops, one pair after another. -/
def loopRowSplit : (n : ℕ) → (X : Fin n → C) →
    (rowObj (List.ofFn fun j => [(X j, false), (X j, true)]).flatten ≅
      RibbonDiagramB.obj (loopRow n X))
  | 0, _ => eqToIso (by rw [List.ofFn_zero]; rfl)
  | n + 1, X =>
    eqToIso (by rw [List.ofFn_succ, List.flatten_cons]; rfl) ≪≫
      whiskerLeftIso (((X 0)ᘁ : C)) (tensorListCons (X 0)
        ((List.ofFn fun j : Fin n => [(X j.succ, false), (X j.succ, true)]).flatten.map
          endColour)) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerLeftIso (((X 0)ᘁ : C) ⊗ X 0) (loopRowSplit n fun j => X j.succ)

/-- The ends on the coupon of a filling: the row beside the feet of the loops. -/
def rowSplit (g : ℕ) (r : List (C × Bool)) (X : Fin (g + 1) → C) :
    rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X)) ≅
      rowObj r ⊗ RibbonDiagramB.obj (loopRow (g + 1) X) :=
  (rowAppendIso r _).symm ≪≫ whiskerLeftIso (rowObj r) (loopRowSplit (g + 1) X)

variable {g : ℕ} {r r' : List (C × Bool)} {X : Fin (g + 1) → C}

/-- A coupon on two parts with the left part capped. -/
def capLeftCoupon (c : rowObj r ⟶ 𝟙_ C)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g (r ++ r')
      (DefectTQFT.HandlebodyModel.loopColours g X))) :
    𝟙_ C ⟶ rowObj (Handlebody.handleRow g r' (DefectTQFT.HandlebodyModel.loopColours g X)) :=
  φ ≫ (rowSplit g (r ++ r') X).hom ≫
    ((rowAppendIso r r').inv ≫ c ▷ rowObj r' ≫ (λ_ (rowObj r')).hom) ▷ _ ≫
      (rowSplit g r' X).inv

/-- A coupon on two parts with the right part capped. -/
def capRightCoupon (c : rowObj r' ⟶ 𝟙_ C)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g (r ++ r')
      (DefectTQFT.HandlebodyModel.loopColours g X))) :
    𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X)) :=
  φ ≫ (rowSplit g (r ++ r') X).hom ≫
    ((rowAppendIso r r').inv ≫ rowObj r ◁ c ≫ (ρ_ (rowObj r)).hom) ▷ _ ≫
      (rowSplit g r X).inv

variable [BraidedCategory C]

/-- The cap of the two points of a finger: the evaluation on the side that the twist gives. -/
def fingerCap (θ : 𝟭 C ≅ 𝟭 C) (A : C) : rowObj (fingerRow A) ⟶ 𝟙_ C :=
  ModifiedTrace.twistedEvaluation θ A

end Rows

section Readings

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

variable (k) in
/-- The morphism that a coupon on a row and the feet of the loops reads as. -/
def couponReading (g : ℕ) (r : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    ((rowObj r)ᘁ : C) ⟶ BraidRep.tensorPow F (g + 1) :=
  bend (k := k) (rowObj r) _ (φ ≫ (rowSplit g r X).hom ≫ rowObj r ◁ loopLegs i (g + 1) X)

variable (k) in
/-- The morphism that a coupon on two parts of a row and the feet of the loops reads as. -/
def pairReading (g : ℕ) (r r' : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g (r ++ r')
      (DefectTQFT.HandlebodyModel.loopColours g X))) :
    ((rowObj r')ᘁ : C) ⊗ ((rowObj r)ᘁ : C) ⟶ BraidRep.tensorPow F (g + 1) :=
  bendPair (k := k) (rowObj r) (rowObj r') _
    (φ ≫ (rowSplit g (r ++ r') X).hom ≫ rowObj (r ++ r') ◁ loopLegs i (g + 1) X ≫
      (rowAppendIso r r').inv ▷ _)

variable {g : ℕ} {r r' : List (C × Bool)} {X : Fin (g + 1) → C}

/-- A reading is the bent coupon followed by the legs. -/
theorem couponReading_eq_bend_comp
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g r (DefectTQFT.HandlebodyModel.loopColours g X))) :
    couponReading k i g r X φ =
      bend (k := k) (rowObj r) _ (φ ≫ (rowSplit g r X).hom) ≫ loopLegs i (g + 1) X := by
  rw [couponReading, ← bend_comp, Category.assoc]

/-- A reading of two parts is the bent coupon followed by the legs. -/
theorem pairReading_eq_bendPair_comp
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g (r ++ r')
      (DefectTQFT.HandlebodyModel.loopColours g X))) :
    pairReading k i g r r' X φ =
      bendPair (k := k) (rowObj r) (rowObj r') _
        (φ ≫ (rowSplit g (r ++ r') X).hom ≫ (rowAppendIso r r').inv ▷ _) ≫
          loopLegs i (g + 1) X := by
  rw [pairReading, ← bendPair_comp]
  simp only [Category.assoc]
  rw [whisker_exchange]

/-- A capped left part puts the vector of the cap on the right. -/
theorem couponReading_capLeft (c : rowObj r ⟶ 𝟙_ C)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g (r ++ r')
      (DefectTQFT.HandlebodyModel.loopColours g X))) :
    couponReading k i g r' X (capLeftCoupon c φ) =
      (ρ_ ((rowObj r')ᘁ : C)).inv ≫ ((rowObj r')ᘁ : C) ◁ capVector c ≫
        pairReading k i g r r' X φ := by
  rw [couponReading, pairReading, ← bend_capLeft]
  simp only [capLeftCoupon, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight, whisker_exchange]

/-- A capped right part puts the vector of the cap on the left. -/
theorem couponReading_capRight (c : rowObj r' ⟶ 𝟙_ C)
    (φ : 𝟙_ C ⟶ rowObj (Handlebody.handleRow g (r ++ r')
      (DefectTQFT.HandlebodyModel.loopColours g X))) :
    couponReading k i g r X (capRightCoupon c φ) =
      (λ_ ((rowObj r)ᘁ : C)).inv ≫ capVector c ▷ ((rowObj r)ᘁ : C) ≫
        pairReading k i g r r' X φ := by
  rw [couponReading, pairReading, ← bend_capRight]
  simp only [capRightCoupon, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight, whisker_exchange]

variable [BraidedCategory C]

/-- **All morphisms are readings.** With epimorphic legs every morphism from the projective dual
of a row to the power of the coend is a reading. -/
theorem surjective_couponReading (hX : ∀ j, Epi (toRightCoendLeg i (X j)))
    (hr : Projective ((rowObj r)ᘁ : C)) :
    Function.Surjective (couponReading k i g r X) := fun f => by
  obtain ⟨s, hs⟩ := exists_linear_section_loopLegs (k := k) (g + 1) X hX ((rowObj r)ᘁ : C)
  refine ⟨(bend (k := k) (rowObj r) _).symm (s f) ≫ (rowSplit g r X).inv, ?_⟩
  rw [couponReading_eq_bend_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    LinearEquiv.apply_symm_apply, hs]

/-- With epimorphic legs every morphism from the projective product of the duals of two parts is
a reading. -/
theorem surjective_pairReading (hX : ∀ j, Epi (toRightCoendLeg i (X j)))
    (hr : Projective (((rowObj r')ᘁ : C) ⊗ ((rowObj r)ᘁ : C))) :
    Function.Surjective (pairReading k i g r r' X) := fun f => by
  obtain ⟨s, hs⟩ := exists_linear_section_loopLegs (k := k) (g + 1) X hX
    (((rowObj r')ᘁ : C) ⊗ ((rowObj r)ᘁ : C))
  refine ⟨(bendPair (k := k) (rowObj r) (rowObj r') _).symm (s f) ≫
    (rowAppendIso r r').hom ▷ _ ≫ (rowSplit g (r ++ r') X).inv, ?_⟩
  rw [pairReading_eq_bendPair_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight, Category.comp_id]
  rw [LinearEquiv.apply_symm_apply, hs]

end Readings

section Pairs

variable [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- The evaluation of an object that is not zero is not zero. -/
theorem evaluation_ne_zero {A : C} (hA : 𝟙 A ≠ 0) : ε_ A (Aᘁ : C) ≠ 0 := fun h => hA <| by
  have e := ExactPairing.evaluation_coevaluation A (Aᘁ : C)
  rw [h, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at e
  calc 𝟙 A = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by simp
    _ = 0 := by rw [← e]; simp

/-- The vector of a capped finger is not zero. -/
theorem capVector_fingerCap_ne_zero (θ : 𝟭 C ≅ 𝟭 C) {A : C} (hA : 𝟙 A ≠ 0) :
    capVector (Q' := ((rowObj (fingerRow A))ᘁ : C)) (fingerCap θ A) ≠ 0 := by
  refine capVector_ne_zero fun h => evaluation_ne_zero hA ?_
  have e : θ.hom.app A ▷ (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom ≫ ε_ A (Aᘁ : C) = 0 := h
  rw [← cancel_epi (θ.hom.app A ▷ (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom), Category.assoc, e,
    Limits.comp_zero]

end Pairs

end FieldTheoryResults.DGGPR

end
