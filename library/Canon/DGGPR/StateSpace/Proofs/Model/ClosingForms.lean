/-
The morphisms that closings of fillings read as.
-/
import Canon.DGGPR.Proofs.StateSpace.Pairing
import Canon.DGGPR.StateSpace.Proofs.LoopLegs
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace

/-!
# Forms of closings

A closing of a filling links the loops of the filling with the loops of a second coupon
`𝟙 ⟶ (loops) ⊗ P`.  Through the legs and the pairing of the coend in each slot this coupon gives
a morphism from the power of the coend to `P`.  For a non-degenerate pairing, epimorphic legs and
a projective `P` every morphism arises.

## Main definitions

* `FieldTheoryResults.DGGPR.closingForm`.

## Main results

* `FieldTheoryResults.DGGPR.surjective_closingForm`.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR.StateSpace

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C)

/-- The morphism from the power of the coend that a closing with loops of colours `Y` and ends of
object `P` reads as. -/
def closingForm (n : ℕ) (Y : Fin n → C) {P : C}
    (q : 𝟙_ C ⟶ RibbonDiagramB.obj (loopRow n Y) ⊗ P) : BraidRep.tensorPow F n ⟶ P :=
  (ρ_ _).inv ≫ BraidRep.tensorPow F n ◁ (q ≫ loopLegs i n Y ▷ P) ≫ (α_ _ _ _).inv ≫
    pairPower w n ▷ P ≫ (λ_ P).hom

variable {i w} {n : ℕ} {Y : Fin n → C}

/-- **All morphisms are forms of closings.** For a non-degenerate pairing and epimorphic legs,
every morphism from the power of the coend to a projective object is the form of a closing. -/
theorem surjective_closingForm (hw : IsNondegeneratePairing w)
    (hY : ∀ j, Epi (toRightCoendLeg i (Y j))) {P : C} (hP : Projective P) :
    Function.Surjective (closingForm i w n Y (P := P)) := fun f => by
  obtain ⟨c, hc⟩ := exists_snake_pairPower hw n
  have := epi_loopLegs n Y hY
  have := DGGPR.epi_tensorHom_of_rigid (loopLegs i n Y) (𝟙 P)
  have hFP : Projective (BraidRep.tensorPow F n ⊗ P) :=
    (ModifiedTrace.isIdeal_isProjective.2 P _ hP).2
  obtain ⟨s, hs⟩ := hFP.factors (𝟙 _) (loopLegs i n Y ⊗ₘ 𝟙 P)
  rw [tensorHom_id] at hs
  refine ⟨c ≫ BraidRep.tensorPow F n ◁ f ≫ s, ?_⟩
  simp only [closingForm, Category.assoc, hs, Category.comp_id]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]
  exact (reassoc_of% hc) f

end FieldTheoryResults.DGGPR

end
