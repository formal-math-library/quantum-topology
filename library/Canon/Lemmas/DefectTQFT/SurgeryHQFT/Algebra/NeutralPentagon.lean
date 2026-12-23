/-
The two-to-three identity in the category of neutral objects.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Pentagon
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The two-to-three identity among neutral objects

When the neutral objects form a braided category by their half-braidings, the morphisms at
tetrahedra are morphisms of that category and satisfy the two-to-three identity there.

* `DefectTQFT.NeutralBraiding.tetraHom`: the morphism at a tetrahedron, among neutral objects.
* `DefectTQFT.NeutralBraiding.threeHom_eq_smul_twoHom`: the two-to-three identity.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {P : ObjectProperty C} [P.IsMonoidal] (hP : ∀ {X : C}, P X → N.mem X)

/-- The morphism at a tetrahedron, as a morphism between neutral objects. -/
def tetraHom {x02 x02' x13 x13' : C} {x03' x01 x12 x23 : C} (ev : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv : 𝟙_ C ⟶ x02 ⊗ x02') (h013 : P (triangle x03' x01 x13))
    (h123 : P (triangle x13' x12 x23)) (h023 : P (triangle x03' x02 x23))
    (h012 : P (triangle x02' x01 x12)) :
    ((⟨_, h013⟩ : P.FullSubcategory) ⊗ ⟨_, h123⟩) ⟶ (⟨_, h023⟩ : P.FullSubcategory) ⊗ ⟨_, h012⟩ :=
  ObjectProperty.homMk (N.tetra x03' x01 x12 x23 ev cv (hP h012))

variable [BraidedCategory P.FullSubcategory]

/-- **The two-to-three identity among neutral objects.**  If the loop of the edge `13` is `d`, the
three coupons around it have `d` times the value of the two about the face `024`. -/
theorem threeHom_eq_smul_twoHom {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    {x01 x02 x02' x03 x03' x04' x12 x13 x13' x14 x14' x23 x24 x24' x34 : C}
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (h014 : P (triangle x04' x01 x14)) (h124 : P (triangle x14' x12 x24))
    (h234 : P (triangle x24' x23 x34)) (h034 : P (triangle x04' x03 x34))
    (h023 : P (triangle x03' x02 x23)) (h012 : P (triangle x02' x01 x12))
    (h134 : P (triangle x14' x13 x34)) (h123 : P (triangle x13' x12 x23))
    (h013 : P (triangle x03' x01 x13)) (h024 : P (triangle x04' x02 x24))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    {d : k} (hd : cv13 ≫ ev13 = d • 𝟙 (𝟙_ C)) :
    (α_ (⟨_, h014⟩ : P.FullSubcategory) ⟨_, h124⟩ ⟨_, h234⟩).hom ≫
        (⟨_, h014⟩ : P.FullSubcategory) ◁ N.tetraHom hP ev24 cv13 h124 h234 h134 h123 ≫
        (α_ _ _ _).inv ≫
        N.tetraHom hP ev14 cv03 h014 h134 h034 h013 ▷ (⟨_, h123⟩ : P.FullSubcategory) ≫
        (α_ _ _ _).hom ≫
        (⟨_, h034⟩ : P.FullSubcategory) ◁ N.tetraHom hP ev13 cv02 h013 h123 h023 h012 =
      d • (N.tetraHom hP ev14 cv02 h014 h124 h024 h012 ▷ (⟨_, h234⟩ : P.FullSubcategory) ≫
        (α_ _ _ _).hom ≫
        (⟨_, h024⟩ : P.FullSubcategory) ◁ (β_ (⟨_, h012⟩ : P.FullSubcategory) ⟨_, h234⟩).hom ≫ (α_ _ _ _).inv ≫
        N.tetraHom hP ev24 cv03 h024 h234 h034 h023 ▷ (⟨_, h012⟩ : P.FullSubcategory) ≫
        (α_ _ _ _).hom) := by
  have h := N.three_eq_smul_two cv02 cv03 cv13 ev13 ev14 ev24 (hP h012) (hP h013) (hP h023)
    (hP h123) (x04' := x04') (x34 := x34) hU hU' hd
  apply ObjectProperty.hom_ext
  refine h.trans ?_
  rw [← hβ ⟨_, h012⟩ ⟨_, h234⟩]
  rfl

end DefectTQFT.NeutralBraiding

end
