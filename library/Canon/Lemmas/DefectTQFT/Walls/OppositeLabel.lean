/-
The opposite of a Frobenius algebra over a pair.
-/
import Canon.Lemmas.DefectTQFT.AlgebraOver.Central
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bimodules
import Canon.Lemmas.DefectTQFT.Walls.OppositeFrobenius

/-!
# The opposite of a Frobenius algebra over a pair

If `F` lies over `(A, B)` for commutative `A`, `B`, its opposite Frobenius algebra lies over
`(B, A)`, acted on through the crossings with `F`.

* `DefectTQFT.Walls.overOfElements`: an algebra over a pair from two central algebra maps.
* `DefectTQFT.Walls.oppositeOver`: the opposite algebra over `(B, A)`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable {A B : C} [MonObj A] [MonObj B]

/-- A Frobenius algebra with two algebra maps into it, the first central over and the second under,
lies over their sources. -/
def overOfElements (X : C) [FrobeniusObj X] (a : A ⟶ X) (c : B ⟶ X) [IsMonHom a] [IsMonHom c]
    (ha : a ▷ X ≫ μ[X] = (β_ A X).hom ≫ X ◁ a ≫ μ[X])
    (hc : X ◁ c ≫ μ[X] = (β_ X B).hom ≫ c ▷ X ≫ μ[X]) : FrobeniusAlgebraOver A B where
  obj := X
  bimodule := centralBimodule a c
  actLeft_mul := centralLeft_mul a
  actLeft_mul_braiding := centralLeft_mul_braiding a ha.symm
  actRight_mul := centralRight_mul c
  actRight_mul_braiding := centralRight_mul_braiding c hc.symm

variable [IsCommMonObj A] [IsCommMonObj B] (F : FrobeniusAlgebraOver A B)

/-- The opposite algebra lies over `(B, A)`. -/
def oppositeOver : FrobeniusAlgebraOver B A :=
  @overOfElements C _ _ _ B A _ _ F.obj (oppositeFrobenius F.obj) (rightElement F) (leftElement F)
    (@IsMonHom.mk C _ _ B F.obj _ (oppositeFrobenius F.obj).toMonObj _ (one_rightElement F) (by
      change μ[B] ≫ rightElement F =
        (rightElement F ⊗ₘ rightElement F) ≫ (β_ F.obj F.obj).hom ≫ μ[F.obj]
      rw [braiding_naturality_assoc]
      conv_lhs => rw [← IsCommMonObj.mul_comm B, Category.assoc, mul_rightElement_eq]
      rw [MonoidalCategory.tensorHom_def, Category.assoc]))
    (@IsMonHom.mk C _ _ A F.obj _ (oppositeFrobenius F.obj).toMonObj _ (one_leftElement F) (by
      change μ[A] ≫ leftElement F =
        (leftElement F ⊗ₘ leftElement F) ≫ (β_ F.obj F.obj).hom ≫ μ[F.obj]
      rw [braiding_naturality_assoc]
      conv_lhs => rw [← IsCommMonObj.mul_comm A, Category.assoc, mul_leftElement]
      rw [tensorHom_def', Category.assoc]))
    (by
      change rightElement F ▷ F.obj ≫ (β_ F.obj F.obj).hom ≫ μ[F.obj] =
        (β_ B F.obj).hom ≫ F.obj ◁ rightElement F ≫ (β_ F.obj F.obj).hom ≫ μ[F.obj]
      rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc, mul_rightElement,
        braiding_rightElement_mul])
    (by
      change F.obj ◁ leftElement F ≫ (β_ F.obj F.obj).hom ≫ μ[F.obj] =
        (β_ F.obj A).hom ≫ leftElement F ▷ F.obj ≫ (β_ F.obj F.obj).hom ≫ μ[F.obj]
      rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc, leftElement_mul,
        braiding_leftElement_mul])

end DefectTQFT.Walls
