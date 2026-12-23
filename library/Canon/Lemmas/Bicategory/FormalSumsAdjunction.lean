/-
Adjunctions between formal direct sums with one summand.
-/
import Canon.Lemmas.Bicategory.FormalSums
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions between formal direct sums with one summand

An adjunction between two 1-morphisms of a locally preadditive bicategory `B` is an adjunction
between the formal direct sums with these single summands in `FormalSums B`: its unit and its
counit are the matrices of size one.

* `CategoryTheory.Bicategory.FormalSums.single`: the formal direct sum with one summand.
* `CategoryTheory.Bicategory.FormalSums.adjunctionSingle`: the adjunction.
-/

namespace CategoryTheory.Bicategory.FormalSums

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

attribute [local instance] bicategory

/-- The formal direct sum with the one summand `f`. -/
abbrev single {a b : B} (f : a ⟶ b) : of a ⟶ of b :=
  (⟨PUnit, fun _ => f⟩ : Mat_ (a ⟶ b))

/-- The one entry of the identity matrix of a formal direct sum with one summand. -/
theorem id_single {a b : B} (f : a ⟶ b) :
    (𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit = 𝟙 f :=
  Mat_.id_apply_self _ _

/-- An adjunction between `f` and `g` is one between the formal direct sums with the single
summands `f` and `g`. -/
noncomputable def adjunctionSingle {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Adjunction f g) :
    Adjunction (single f) (single g) where
  unit := fun _ _ => adj.unit
  counit := fun _ _ => adj.counit
  left_triangle := by
    have key := adj.left_triangle
    simp [leftZigzag, bicategoricalComp] at key ⊢
    refine funext fun ⟨⟨⟩, ⟨⟩⟩ => funext fun ⟨⟨⟩, ⟨⟩⟩ => ?_
    erw [Mat_.comp_apply, Mat_.comp_apply]
    erw [Fintype.sum_eq_single ((PUnit.unit, PUnit.unit), PUnit.unit)
      (fun ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ hb => absurd rfl hb)]
    erw [Mat_.comp_apply]
    erw [Fintype.sum_eq_single (PUnit.unit, (PUnit.unit, PUnit.unit))
      (fun ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ hb => absurd rfl hb)]
    erw [Fintype.sum_eq_single PUnit.unit (fun ⟨⟩ hb => absurd rfl hb)]
    show hcomp₂B adj.unit ((𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit) ≫
        (hcomp₂B (hcomp₂B ((𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit)
          ((𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit))
          ((𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit) ≫ (α_ f g f).hom) ≫
        hcomp₂B ((𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit) adj.counit =
      ((λ_ f).hom ≫ (𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit) ≫
        ((𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit ≫ (ρ_ f).inv)
    rw [id_single, id_single]
    simp only [hcomp₂B]
    repeat first | erw [whiskerLeft_id] | erw [id_whiskerRight]
    simp only [Category.id_comp, Category.comp_id]
    repeat first | erw [whiskerLeft_id] | erw [id_whiskerRight]
    erw [Category.id_comp]
    exact key
  right_triangle := by
    have key := adj.right_triangle
    simp [rightZigzag, bicategoricalComp] at key ⊢
    refine funext fun ⟨⟨⟩, ⟨⟩⟩ => funext fun ⟨⟨⟩, ⟨⟩⟩ => ?_
    erw [Mat_.comp_apply, Mat_.comp_apply]
    erw [Fintype.sum_eq_single (PUnit.unit, (PUnit.unit, PUnit.unit))
      (fun ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ hb => absurd rfl hb)]
    erw [Mat_.comp_apply]
    erw [Fintype.sum_eq_single ((PUnit.unit, PUnit.unit), PUnit.unit)
      (fun ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ hb => absurd rfl hb)]
    erw [Fintype.sum_eq_single PUnit.unit (fun ⟨⟩ hb => absurd rfl hb)]
    show hcomp₂B ((𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit) adj.unit ≫
        (hcomp₂B ((𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit)
          (hcomp₂B ((𝟙 (single f) : single f ⟶ single f) PUnit.unit PUnit.unit)
            ((𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit)) ≫ (α_ g f g).inv) ≫
        hcomp₂B adj.counit ((𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit) =
      ((ρ_ g).hom ≫ (𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit) ≫
        ((𝟙 (single g) : single g ⟶ single g) PUnit.unit PUnit.unit ≫ (λ_ g).inv)
    rw [id_single, id_single]
    simp only [hcomp₂B]
    repeat first | erw [whiskerLeft_id] | erw [id_whiskerRight]
    simp only [Category.id_comp, Category.comp_id]
    repeat first | erw [whiskerLeft_id] | erw [id_whiskerRight]
    erw [Category.id_comp]
    exact key

end CategoryTheory.Bicategory.FormalSums
