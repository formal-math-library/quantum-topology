import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.ActionDeloopFold
import Mathlib.Tactic.LinearCombination

/-!
# The right-over twist in the delooping of an action

In the semistrict monoidal 2-category `ActionDeloop.monoidal D` the right-over twist of a
1-morphism is a single element of `K`: the product of the elements of its six factors.

## Main results

* `ActionDeloop.elt_eq_of_isRightOverTwist`, `ActionDeloop.isRightOverTwist_of_elt_eq`: a
  2-morphism is the right-over twist exactly when it has this element.
* `ActionDeloop.exists_isRightOverTwist`: the twist exists when the mates have equal elements.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

open SemistrictMonoidal

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Monoid Q] (D : TensorData Q A K)
  (d : Obj Q A K → Obj Q A K)
  (i : ∀ x : Obj Q A K, (monoidal D).tensorUnit ⟶ (monoidal D).tensorObj (d x) x)
  (e : ∀ x : Obj Q A K, (monoidal D).tensorObj x (d x) ⟶ (monoidal D).tensorUnit)

/-- The element of the right-over twist of a 1-morphism `f` is the product of the elements of
the six 2-morphisms composing the twist. -/
theorem elt_eq_of_isRightOverTwist (dd : ∀ x, d (d x) = x) (P : (monoidal D).PlanarPivotal)
    (cC : ∀ x, snake (monoidal D) d i e x ≅ 𝟙 x)
    (cD : ∀ x, 𝟙 (d x) ≅ dualSnake (monoidal D) d i e x) {x y : Obj Q A K} (f : x ⟶ y)
    (θ : leftMate (monoidal D) d i e dd f ⟶ rightMate (monoidal D) d i e f)
    (h : IsRightOverTwist (monoidal D) d i e dd P cC cD f θ) :
    Hom₂.elt θ = Hom₂.elt (cD y).hom * D.twist (d y).as (Hom₂.elt (P.adj (P.dual f)).unit) *
      D.twist (d y).as (Hom₂.elt (cC x).inv) *
      ((D.c (Hom.elt (i y) + D.act (d y).as (Hom.elt (P.dual f))) (Hom.elt (i x)))⁻¹ : Kˣ) *
      D.c (Hom.elt (leftMate (monoidal D) d i e dd f)) (Hom.elt f + Hom.elt (e y)) *
      D.twist (x.as * (d y).as)
        (Hom₂.elt (P.adj (leftMate (monoidal D) d i e dd f)).counit) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := h
  simp [mul_assoc]

/-- A 2-morphism from the left mate to the right mate of a 1-morphism `f`, the right mate of
whose chosen adjoint is an adjoint of its left mate, is the right-over twist of `f` when its
element is the product of the elements of the six 2-morphisms composing the twist. -/
theorem isRightOverTwist_of_elt_eq (dd : ∀ x, d (d x) = x) (P : (monoidal D).PlanarPivotal)
    (cC : ∀ x, snake (monoidal D) d i e x ≅ 𝟙 x)
    (cD : ∀ x, 𝟙 (d x) ≅ dualSnake (monoidal D) d i e x) {x y : Obj Q A K} (f : x ⟶ y)
    (hm : Hom.elt (rightMate (monoidal D) d i e (P.dual f)) +
      Hom.elt (leftMate (monoidal D) d i e dd f) = 0)
    (θ : leftMate (monoidal D) d i e dd f ⟶ rightMate (monoidal D) d i e f)
    (h : Hom₂.elt θ = Hom₂.elt (cD y).hom * D.twist (d y).as (Hom₂.elt (P.adj (P.dual f)).unit) *
      D.twist (d y).as (Hom₂.elt (cC x).inv) *
      ((D.c (Hom.elt (i y) + D.act (d y).as (Hom.elt (P.dual f))) (Hom.elt (i x)))⁻¹ : Kˣ) *
      D.c (Hom.elt (leftMate (monoidal D) d i e dd f)) (Hom.elt f + Hom.elt (e y)) *
      D.twist (x.as * (d y).as)
        (Hom₂.elt (P.adj (leftMate (monoidal D) d i e dd f)).counit)) :
    IsRightOverTwist (monoidal D) d i e dd P cC cD f θ := by
  simp only [rightMate_elt, leftMate_elt, dual_elt, map_neg] at hm
  refine ⟨hom_ext ?_, hom_ext ?_, hom_ext ?_, hom_ext ?_, hom_ext ?_, hom_ext ?_, hom_ext ?_,
    elt_injective ?_⟩
  · simp
  · simp
  · simp [dual_elt]
  · simp only [comp_elt₁, rightMate_elt, leftMate_elt, dual_elt, snake_elt, eqToHom_elt₁,
      monoidal_tensorLeft_obj_elt, monoidal_tensorRight_obj_elt, monoidal_tensorObj_as, map_add,
      map_neg, D.act_mul]
    abel
  · simp only [comp_elt₁, rightMate_elt, leftMate_elt, dual_elt, eqToHom_elt₁,
      monoidal_tensorLeft_obj_elt, monoidal_tensorRight_obj_elt, monoidal_tensorUnit_as, map_add,
      map_neg, D.act_one]
    abel
  · simp only [comp_elt₁, rightMate_elt, leftMate_elt, dual_elt, eqToHom_elt₁,
      monoidal_tensorLeft_obj_elt, monoidal_tensorRight_obj_elt, map_add, map_neg]
    linear_combination (norm := abel) hm
  · simp
  · simp [h, mul_assoc]

/-- A 1-morphism `f` whose left and right mates have the same element, and the right mate of
whose chosen adjoint is an adjoint of its left mate, has a right-over twist. -/
theorem exists_isRightOverTwist (dd : ∀ x, d (d x) = x) (P : (monoidal D).PlanarPivotal)
    (cC : ∀ x, snake (monoidal D) d i e x ≅ 𝟙 x)
    (cD : ∀ x, 𝟙 (d x) ≅ dualSnake (monoidal D) d i e x) {x y : Obj Q A K} (f : x ⟶ y)
    (hm : Hom.elt (rightMate (monoidal D) d i e (P.dual f)) +
      Hom.elt (leftMate (monoidal D) d i e dd f) = 0)
    (hlr : Hom.elt (leftMate (monoidal D) d i e dd f) = Hom.elt (rightMate (monoidal D) d i e f)) :
    ∃ θ : leftMate (monoidal D) d i e dd f ⟶ rightMate (monoidal D) d i e f,
      IsRightOverTwist (monoidal D) d i e dd P cC cD f θ :=
  ⟨cell _ hlr, isRightOverTwist_of_elt_eq D d i e dd P cC cD f hm _ (cell_elt _ hlr)⟩

end ActionDeloop
