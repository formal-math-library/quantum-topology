import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Mon


universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

noncomputable abbrev leftInternalHom (f : x ⟶ y) (w : B) [(precomp w f).IsLeftAdjoint] :
    (x ⟶ w) ⥤ (y ⟶ w) :=
  (precomp w f).rightAdjoint

noncomputable abbrev rightInternalHom (f : x ⟶ y) (z : B) [(postcomp z f).IsLeftAdjoint] :
    (z ⟶ y) ⥤ (z ⟶ x) :=
  (postcomp z f).rightAdjoint

section RightEnd

variable (f : x ⟶ y) [(postcomp x f).IsLeftAdjoint]

noncomputable def rightInternalEnd.ev : (postcomp x f).rightAdjoint.obj f ≫ f ⟶ f :=
  (CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)).counit.app f

noncomputable instance rightInternalEnd.monObj : MonObj ((postcomp x f).rightAdjoint.obj f) := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)
  let E := (postcomp x f).rightAdjoint.obj f
  let ev := rightInternalEnd.ev f
  have ext {a : x ⟶ x} {g₁ g₂ : a ⟶ E} (h : g₁ ▷ f ≫ ev = g₂ ▷ f ≫ ev) : g₁ = g₂ :=
    (adj.homEquiv a f).symm.injective (by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]; exact h)
  have tr {a : x ⟶ x} (φ : a ≫ f ⟶ f) : adj.homEquiv a f φ ▷ f ≫ ev = φ := by
    have := (adj.homEquiv a f).symm_apply_apply φ
    rwa [Adjunction.homEquiv_counit] at this
  let U : 𝟙 x ⟶ E := adj.homEquiv _ _ (λ_ f).hom
  let M : E ≫ E ⟶ E := adj.homEquiv _ _ ((α_ E E f).hom ≫ E ◁ ev ≫ ev)
  have T1 : U ▷ f ≫ ev = (λ_ f).hom := tr _
  have T2 : M ▷ f ≫ ev = (α_ E E f).hom ≫ E ◁ ev ≫ ev := tr _
  have one_mul : U ▷ E ≫ M = (λ_ E).hom := ext (by
    rw [comp_whiskerRight, Category.assoc, T2, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, T1, leftUnitor_whiskerRight_assoc, leftUnitor_naturality])
  have mul_one : E ◁ U ≫ M = (ρ_ E).hom := ext (by
    rw [comp_whiskerRight, Category.assoc, T2, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, T1, triangle_assoc])
  have mul_assoc : M ▷ E ≫ M = (α_ E E E).hom ≫ E ◁ M ≫ M := ext (by
    have L : (M ▷ E ≫ M) ▷ f ≫ ev =
        (α_ (E ≫ E) E f).hom ≫ (α_ E E (E ≫ f)).hom ≫ E ◁ E ◁ ev ≫ E ◁ ev ≫ ev := by
      rw [comp_whiskerRight, Category.assoc, T2, associator_naturality_left_assoc,
        ← whisker_exchange_assoc, T2, associator_naturality_right_assoc]
    refine L.trans ?_
    simp only [comp_whiskerRight, Category.assoc]
    rw [T2, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc E (M ▷ f) ev, T2]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [pentagon_assoc])
  exact { one := U, mul := M, one_mul := one_mul, mul_one := mul_one, mul_assoc := mul_assoc }

noncomputable def rightInternalEnd : Mon (x ⟶ x) :=
  Mon.mk ((postcomp x f).rightAdjoint.obj f)

end RightEnd

section LeftEnd

variable (f : x ⟶ y) [(precomp y f).IsLeftAdjoint]

noncomputable def leftInternalEnd.ev : f ≫ (precomp y f).rightAdjoint.obj f ⟶ f :=
  (CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)).counit.app f

noncomputable instance leftInternalEnd.monObj : MonObj ((precomp y f).rightAdjoint.obj f) := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)
  let E := (precomp y f).rightAdjoint.obj f
  let ev := leftInternalEnd.ev f
  have ext {a : y ⟶ y} {g₁ g₂ : a ⟶ E} (h : f ◁ g₁ ≫ ev = f ◁ g₂ ≫ ev) : g₁ = g₂ :=
    (adj.homEquiv a f).symm.injective (by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]; exact h)
  have tr {a : y ⟶ y} (φ : f ≫ a ⟶ f) : f ◁ adj.homEquiv a f φ ≫ ev = φ := by
    have := (adj.homEquiv a f).symm_apply_apply φ
    rwa [Adjunction.homEquiv_counit] at this
  let U : 𝟙 y ⟶ E := adj.homEquiv _ _ (ρ_ f).hom
  let M : E ≫ E ⟶ E := adj.homEquiv _ _ ((α_ f E E).inv ≫ ev ▷ E ≫ ev)
  have T1 : f ◁ U ≫ ev = (ρ_ f).hom := tr _
  have T2 : f ◁ M ≫ ev = (α_ f E E).inv ≫ ev ▷ E ≫ ev := tr _
  have one_mul : U ▷ E ≫ M = (λ_ E).hom := ext (by
    rw [whiskerLeft_comp, Category.assoc, T2, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, T1, triangle_assoc_comp_right_assoc])
  have mul_one : E ◁ U ≫ M = (ρ_ E).hom := ext (by
    rw [whiskerLeft_comp, Category.assoc, T2, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, T1, whiskerLeft_rightUnitor_assoc, rightUnitor_naturality])
  have mul_assoc : M ▷ E ≫ M = (α_ E E E).hom ≫ E ◁ M ≫ M := ext (by
    have L : f ◁ (M ▷ E ≫ M) ≫ ev =
        (α_ f (E ≫ E) E).inv ≫ (α_ f E E).inv ▷ E ≫ ev ▷ E ▷ E ≫ ev ▷ E ≫ ev := by
      rw [whiskerLeft_comp, Category.assoc, T2, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc (f ◁ M) ev E, T2]
      simp only [comp_whiskerRight, Category.assoc]
    refine L.trans ?_
    simp only [whiskerLeft_comp, Category.assoc]
    rw [T2, associator_inv_naturality_right_assoc, whisker_exchange_assoc, T2,
      associator_inv_naturality_left_assoc, ← pentagon_inv_assoc, whiskerLeft_hom_inv_assoc])
  exact { one := U, mul := M, one_mul := one_mul, mul_one := mul_one, mul_assoc := mul_assoc }

noncomputable def leftInternalEnd : Mon (y ⟶ y) :=
  Mon.mk ((precomp y f).rightAdjoint.obj f)

end LeftEnd

section AdjunctionMonad

variable {f : x ⟶ y}

@[instance_reducible]
def Adjunction.monObjCompRight {fR : y ⟶ x} (adj : f ⊣ fR) : MonObj (f ≫ fR) where
  one := adj.unit
  mul := (α_ f fR (f ≫ fR)).hom ≫ f ◁ (α_ fR f fR).inv ≫ f ◁ adj.counit ▷ fR ≫ f ◁ (λ_ fR).hom
  one_mul := by
    change adj.unit ▷ (f ≫ fR) ≫ _ = (λ_ (f ≫ fR)).hom
    calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ fR ⊗≫ 𝟙 _ := by
            simp only [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  mul_one := by
    change (f ≫ fR) ◁ adj.unit ≫ _ = (ρ_ (f ≫ fR)).hom
    calc _ = 𝟙 _ ⊗≫ f ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
            simp only [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  mul_assoc := by
    change _ ▷ (f ≫ fR) ≫ _ = (α_ (f ≫ fR) (f ≫ fR) (f ≫ fR)).hom ≫ (f ≫ fR) ◁ _ ≫ _
    calc _ = 𝟙 _ ⊗≫ f ◁ (adj.counit ▷ (fR ≫ f) ≫ 𝟙 y ◁ adj.counit) ▷ fR ⊗≫ 𝟙 _ := by
            bicategory
      _ = 𝟙 _ ⊗≫ f ◁ ((fR ≫ f) ◁ adj.counit ≫ adj.counit ▷ 𝟙 y) ▷ fR ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by bicategory

@[instance_reducible]
def Adjunction.monObjCompLeft {fL : y ⟶ x} (adj : fL ⊣ f) : MonObj (fL ≫ f) :=
  adj.monObjCompRight

end AdjunctionMonad

end CategoryTheory.Bicategory
