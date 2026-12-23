import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.TensorCat.SingleObjAction
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

/-!
# The coend of the line

The one-object category of an infinite cyclic group, with the product as tensor product, is
braided and rigid.  Its only object with the evaluation is its coend, and a power of the
generator is a twist.

This file is a lemma library.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.SingleObjLine

/-- The one-object category of an infinite cyclic group. -/
abbrev Line : Type := SingleObj (Multiplicative ℤ)

attribute [local instance] SingleObj.commMonoidalCategory

/-- The braiding is the identity. -/
@[instance_reducible] def lineBraided : BraidedCategory Line where
  braiding _ _ := Iso.refl _

attribute [local instance] lineBraided

/-- The object is its own dual. -/
@[instance_reducible] def lineRightRigid : RightRigidCategory Line where
  rightDual X :=
    { rightDual := X
      exact :=
        { coevaluation' := (1 : Multiplicative ℤ)
          evaluation' := (1 : Multiplicative ℤ)
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

attribute [local instance] lineRightRigid

/-- Tensoring with an object is the identity, a left adjoint. -/
theorem lineTensorLeft (X : Line) : (tensorLeft X).IsLeftAdjoint :=
  ((Adjunction.id (C := Line)).ofNatIsoLeft
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f => mul_comm (1 : Multiplicative ℤ) (show Multiplicative ℤ from f) : 𝟭 Line ≅ tensorLeft X)).isLeftAdjoint

private theorem key {a b x g A B : Multiplicative ℤ} (h₁ : g * x = B * b) (h₂ : a * x = A * b) :
    B * A⁻¹ * a = g := by
  rw [eq_mul_inv_of_mul_eq h₁, eq_mul_inv_of_mul_eq h₂]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv]
  ring

/-- The coend of the line: its object, with the evaluations. -/
def lineCoend : BraidedCategory.CoendAlgebra Line where
  X := 𝟙_ Line
  ι V _ := ε_ V (Vᘁ : Line)
  universal M g hg := by
    let c : HasRightDual (𝟙_ Line) := inferInstance
    refine ⟨(show Multiplicative ℤ from g (𝟙_ Line)) *
      (show Multiplicative ℤ from ε_ (𝟙_ Line) ((𝟙_ Line)ᘁ : Line))⁻¹, fun V d => ?_, fun h h' => ?_⟩
    · have h₁ := hg V (𝟙_ Line) (1 : Multiplicative ℤ)
      have h₂ := rightAdjointMate_comp_evaluation (X := V) (Y := 𝟙_ Line) (1 : Multiplicative ℤ)
      exact key (g := show Multiplicative ℤ from g V) h₁ h₂
    · have h₁ := h' (𝟙_ Line)
      change (show Multiplicative ℤ from h) * (show Multiplicative ℤ from ε_ (𝟙_ Line) ((𝟙_ Line)ᘁ : Line)) = (show Multiplicative ℤ from g (𝟙_ Line)) at h₁
      exact eq_mul_inv_of_mul_eq h₁
  dinatural V W _ _ f := rightAdjointMate_comp_evaluation f
  mul := (1 : Multiplicative ℤ)
  tensor_ext {M f g} h := by
    have h₁ := h (𝟙_ Line) (𝟙_ Line)
    exact mul_right_cancel (G := Multiplicative ℤ) (a := f) (c := g) h₁
  mul_ι V W _ _ := by
    rw [BraidedCategory.coendBraid]
    erw [ExactPairing.tensor_evaluation]
    generalize ε_ V (Vᘁ : Line) = a, ε_ W (Wᘁ : Line) = b
    change (1 : Multiplicative ℤ) * ((show Multiplicative ℤ from a) * (show Multiplicative ℤ from b)) =
      (((((show Multiplicative ℤ from b) * (1 * 1)) * (show Multiplicative ℤ from a)) * ((1 * 1) * 1)) * 1) *
        ((((1 * 1) * 1) * 1) * 1)
    simp only [_root_.one_mul, _root_.mul_one]
    exact mul_comm _ _
  one := (1 : Multiplicative ℤ)
  one_eq := rfl
  one_mul := rfl
  mul_one := rfl
  mul_assoc := rfl

/-- The twist by the generator. -/
def lineTwist : 𝟭 Line ≅ 𝟭 Line :=
  NatIso.ofComponents
    (fun _ =>
      { hom := Multiplicative.ofAdd (1 : ℤ)
        inv := Multiplicative.ofAdd (-1 : ℤ)
        hom_inv_id := rfl
        inv_hom_id := rfl })
    fun f => mul_comm (show Multiplicative ℤ from Multiplicative.ofAdd 1) (show Multiplicative ℤ from f)

end CategoryTheory.SingleObjLine
