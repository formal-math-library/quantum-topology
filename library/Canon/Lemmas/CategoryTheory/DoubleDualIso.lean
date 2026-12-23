/-
The right dual of the left dual of an object is the object, naturally and compatibly with
tensor products.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal

/-!
# The right dual of the left dual

Let `X` be an object of a monoidal category with a left dual `ᘁX`, and let `(ᘁX)ᘁ` be a right
dual of `ᘁX`. Since `X` is a right dual of `ᘁX` too, there is an isomorphism
`(ᘁX)ᘁ ≅ X` (`CategoryTheory.doubleDualIso`). It is natural in `X`, and compatible with the
isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX`, `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and with the comparisons of the
duals of the unit object with the unit object: the functor `X ↦ (ᘁX)ᘁ` of a rigid monoidal
category is monoidally isomorphic to the identity.

The laws are proved by the calculus of mates of
`Canon.Lemmas.CategoryTheory.LeftDualMonoidal`: a morphism between the left partners of two
exact pairings has at most one mate (`CategoryTheory.ExactPairing.AreMates.ext_right`), the
right adjoint mate of a morphism is its mate, and the comparison of two right duals of one
object is the mate of the identity.

## Main definitions

* `CategoryTheory.doubleDualIso X`: the isomorphism `(ᘁX)ᘁ ≅ X`.

## Main statements

* `CategoryTheory.doubleDualIso_hom_naturality`: `(ᘁf)ᘁ ≫ (doubleDualIso Y).hom =
  (doubleDualIso X).hom ≫ f`.
* `CategoryTheory.doubleDualIso_hom_tensor`: the isomorphism of `X ⊗ Y` is the tensor product
  of those of `X` and `Y`, after the comparison `(ᘁ(X ⊗ Y))ᘁ ≅ (ᘁX)ᘁ ⊗ (ᘁY)ᘁ`.
* `CategoryTheory.doubleDualIso_hom_unit`: the isomorphism of the unit object is the
  comparison `(ᘁ𝟙)ᘁ ≅ 𝟙`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ExactPairing

/-- A morphism between the left partners of two exact pairings has at most one mate. -/
theorem AreMates.ext_right {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    {f f' : X₁ ⟶ X₂} {g g' : Y₂ ⟶ Y₁} (h : AreMates f g) (h' : AreMates f' g') (hf : f = f') :
    g = g' := by
  subst hf
  have e := congrArg (tensorRightHomEquiv Y₂ X₁ Y₁ (𝟙_ C)) (h.symm.trans h')
  have hg := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X₁ Y₂ ⟨Y₁⟩ g
  have hg' := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X₁ Y₂ ⟨Y₁⟩ g'
  exact (cancel_mono (λ_ Y₁).inv).1 (hg.symm.trans (e.trans hg'))

/-- The right adjoint mate of a morphism, for chosen right duals, is its mate. -/
theorem areMates_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    AreMates f (fᘁ) :=
  (rightAdjointMate_comp_evaluation f).symm

/-- The comparison of two right duals of an object is the mate of the identity. -/
theorem areMates_rightDualIso_hom {X Y Y' : C} (p : ExactPairing X Y) (p' : ExactPairing X Y') :
    AreMates (X₁ := X) (Y₁ := Y') (X₂ := X) (Y₂ := Y) (𝟙 X) (rightDualIso p p').hom :=
  (@rightAdjointMate_comp_evaluation C _ _ X X ⟨Y'⟩ ⟨Y⟩ (𝟙 X)).symm

end ExactPairing

open ExactPairing

section Iso

variable (X : C) [HasLeftDual X] [HasRightDual (ᘁX)]

/-- The right dual of the left dual of an object `X` is isomorphic to `X`: both are right
duals of `ᘁX`. -/
def doubleDualIso : (ᘁX)ᘁ ≅ X :=
  rightDualIso (HasRightDual.exact (X := ᘁX)) (HasLeftDual.exact (Y := X))

/-- The isomorphism `(ᘁX)ᘁ ≅ X` is the mate of the identity of `ᘁX`. -/
theorem areMates_doubleDualIso_hom :
    AreMates (X₁ := ᘁX) (Y₁ := X) (X₂ := ᘁX) (Y₂ := (ᘁX)ᘁ) (𝟙 (ᘁX)) (doubleDualIso X).hom :=
  areMates_rightDualIso_hom _ _

end Iso

/-- The isomorphism `(ᘁX)ᘁ ≅ X` is natural in `X`. -/
theorem doubleDualIso_hom_naturality {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    [HasRightDual (ᘁX)] [HasRightDual (ᘁY)] (f : X ⟶ Y) :
    (ᘁf)ᘁ ≫ (doubleDualIso Y).hom = (doubleDualIso X).hom ≫ f :=
  ((areMates_doubleDualIso_hom Y).comp (areMates_rightAdjointMate (ᘁf))).ext_right
    ((areMates_leftAdjointMate f).comp (areMates_doubleDualIso_hom X))
    (by rw [Category.id_comp, Category.comp_id])

/-- The isomorphism `(ᘁ(X ⊗ Y))ᘁ ≅ X ⊗ Y` is the tensor product of the isomorphisms
`(ᘁX)ᘁ ≅ X` and `(ᘁY)ᘁ ≅ Y`, after the right dual of the isomorphism
`ᘁY ⊗ ᘁX ≅ ᘁ(X ⊗ Y)` and the isomorphism `(ᘁY ⊗ ᘁX)ᘁ ≅ (ᘁX)ᘁ ⊗ (ᘁY)ᘁ`. -/
theorem doubleDualIso_hom_tensor (X Y : C) [HasLeftDual X] [HasLeftDual Y]
    [HasLeftDual (X ⊗ Y)] [HasRightDual (ᘁX)] [HasRightDual (ᘁY)] [HasRightDual (ᘁ(X ⊗ Y))]
    [HasRightDual ((ᘁY) ⊗ (ᘁX))] :
    ((leftDualTensorIso X Y).inv)ᘁ ≫ (rightDualTensorIso (ᘁY) (ᘁX)).hom ≫
        ((doubleDualIso X).hom ⊗ₘ (doubleDualIso Y).hom) =
      (doubleDualIso (X ⊗ Y)).hom := by
  have h₁ : AreMates (X₁ := (ᘁY) ⊗ (ᘁX)) (Y₁ := X ⊗ Y) (X₂ := (ᘁY) ⊗ (ᘁX))
      (Y₂ := (ᘁX)ᘁ ⊗ (ᘁY)ᘁ) (𝟙 (ᘁY) ▷ (ᘁX) ≫ (ᘁY) ◁ 𝟙 (ᘁX))
      ((doubleDualIso X).hom ▷ (ᘁY)ᘁ ≫ X ◁ (doubleDualIso Y).hom) :=
    (areMates_doubleDualIso_hom Y).whiskerRight.comp (areMates_doubleDualIso_hom X).whiskerLeft
  have h₂ : AreMates (X₁ := (ᘁY) ⊗ (ᘁX)) (Y₁ := (ᘁX)ᘁ ⊗ (ᘁY)ᘁ) (X₂ := (ᘁY) ⊗ (ᘁX))
      (Y₂ := ((ᘁY) ⊗ (ᘁX))ᘁ) (𝟙 _) (rightDualTensorIso (ᘁY) (ᘁX)).hom :=
    areMates_rightDualIso_hom _ _
  have h₃ := areMates_rightAdjointMate (leftDualTensorIso X Y).inv
  have h₄ : AreMates (X₁ := (ᘁY) ⊗ (ᘁX)) (Y₁ := X ⊗ Y) (X₂ := ᘁ(X ⊗ Y)) (Y₂ := X ⊗ Y)
      (leftDualTensorIso X Y).inv (𝟙 (X ⊗ Y)) :=
    areMates_leftDualIso_inv _ _
  have h := ((h₁.comp h₂).comp h₃).ext_right (h₄.comp (areMates_doubleDualIso_hom (X ⊗ Y)))
    (by simp)
  rw [tensorHom_def, h, Category.comp_id]

/-- The isomorphism `(ᘁ𝟙)ᘁ ≅ 𝟙` of the unit object is the right dual of the comparison
`𝟙 ≅ ᘁ𝟙` followed by the comparison `𝟙ᘁ ≅ 𝟙`, for any left dual `ᘁ𝟙` and right dual `𝟙ᘁ` of
the unit object and any right dual of `ᘁ𝟙`. -/
theorem doubleDualIso_hom_unit [hl : HasLeftDual (𝟙_ C)] [HasRightDual (ᘁ(𝟙_ C))]
    [hr : HasRightDual (𝟙_ C)] :
    ((leftDualIso hl.exact exactPairingUnit).inv)ᘁ ≫
        (rightDualIso hr.exact exactPairingUnit).hom =
      (doubleDualIso (𝟙_ C)).hom := by
  have h₁ : @AreMates C _ _ _ _ _ _ exactPairingUnit hr.exact (𝟙 (𝟙_ C))
      (rightDualIso hr.exact exactPairingUnit).hom :=
    areMates_rightDualIso_hom _ _
  have h₂ := areMates_rightAdjointMate (leftDualIso hl.exact exactPairingUnit).inv
  have h₃ : @AreMates C _ _ _ _ _ _ exactPairingUnit hl.exact
      (leftDualIso hl.exact exactPairingUnit).inv (𝟙 (𝟙_ C)) :=
    areMates_leftDualIso_inv _ _
  have h := (h₁.comp h₂).ext_right (h₃.comp (areMates_doubleDualIso_hom (𝟙_ C))) (by simp)
  rw [h, Category.comp_id]

end CategoryTheory
