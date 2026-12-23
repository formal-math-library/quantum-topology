import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StemRing
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The category of representation spheres

Its objects are the spheres of the virtual representations `a + b σ` of the group of order two, and
its morphisms are the homotopy classes of stable maps. It is preadditive, and monoidal for the smash
product.
-/

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.EquivariantStems

/-- The sphere of the virtual representation `dim.1 + dim.2 σ`. -/
@[ext] structure Sphere (g : Bool) where
  /-- The dimensions of the trivial part and of the part with sign. -/
  dim : ℤ × ℤ

namespace Sphere

variable {g : Bool}

/-- Morphisms are homotopy classes of stable maps; with `g` true they commute with the
involution. -/
instance : Category (Sphere g) where
  Hom X Y := Stem g (X.dim - Y.dim)
  id X := Stem.one g (sub_self _)
  comp f k := Stem.comp (by abel) k f
  id_comp f := by simp
  comp_id f := by simp
  assoc f k l := (Stem.comp_assoc _ _ _ _ l k f).symm

lemma id_def (X : Sphere g) : 𝟙 X = Stem.one g (sub_self _) := rfl

lemma comp_def {X Y Z : Sphere g} (f : X ⟶ Y) (k : Y ⟶ Z) :
    f ≫ k = Stem.comp (d := Y.dim - Z.dim) (e := X.dim - Y.dim) (by abel) k f := rfl

noncomputable instance : Preadditive (Sphere g) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Stem g (X.dim - Y.dim)))
  add_comp _ _ _ _ _ _ := Stem.comp_add _ _ _ _
  comp_add _ _ _ _ _ _ := Stem.add_comp _ _ _ _

/-- The isomorphism between two spheres of the same dimension. -/
def isoOfEq {X Y : Sphere g} (h : X.dim = Y.dim) : X ≅ Y where
  hom := Stem.one g (sub_eq_zero.2 h)
  inv := Stem.one g (sub_eq_zero.2 h.symm)
  hom_inv_id := by simp [comp_def, id_def]
  inv_hom_id := by simp [comp_def, id_def]

instance : MonoidalCategoryStruct (Sphere g) where
  tensorObj X Y := ⟨X.dim + Y.dim⟩
  whiskerLeft X Y₁ Y₂ f := Stem.twist
    (X.dim.1 * (Y₁.dim - Y₂.dim).1, X.dim.2 * (Y₁.dim - Y₂.dim).2)
    (Stem.cast (add_sub_add_left_eq_sub _ _ _).symm f)
  whiskerRight f _ := Stem.cast (add_sub_add_right_eq_sub _ _ _).symm f
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfEq (add_assoc _ _ _)
  leftUnitor _ := isoOfEq (zero_add _)
  rightUnitor _ := isoOfEq (add_zero _)

lemma whiskerLeft_def (X : Sphere g) {Y₁ Y₂ : Sphere g} (f : Y₁ ⟶ Y₂) : X ◁ f = Stem.twist
    (X.dim.1 * (Y₁.dim - Y₂.dim).1, X.dim.2 * (Y₁.dim - Y₂.dim).2)
    (Stem.cast (add_sub_add_left_eq_sub _ _ _).symm f) := rfl

lemma whiskerRight_def {X₁ X₂ : Sphere g} (f : X₁ ⟶ X₂) (Y : Sphere g) :
    f ▷ Y = Stem.cast (add_sub_add_right_eq_sub _ _ _).symm f := rfl

lemma tensorObj_dim (X Y : Sphere g) : (X ⊗ Y).dim = X.dim + Y.dim := rfl

lemma tensorUnit_dim : (𝟙_ (Sphere g)).dim = 0 := rfl

lemma isoOfEq_hom {X Y : Sphere g} (h : X.dim = Y.dim) :
    (isoOfEq h).hom = Stem.one g (sub_eq_zero.2 h) := rfl

lemma associator_def (X Y Z : Sphere g) : α_ X Y Z = isoOfEq (add_assoc _ _ _) := rfl

lemma leftUnitor_def (X : Sphere g) : λ_ X = isoOfEq (zero_add _) := rfl

lemma rightUnitor_def (X : Sphere g) : ρ_ X = isoOfEq (add_zero _) := rfl

lemma whiskerLeft_comp' (X : Sphere g) {Y₁ Y₂ Y₃ : Sphere g} (f : Y₁ ⟶ Y₂) (k : Y₂ ⟶ Y₃) :
    X ◁ (f ≫ k) = X ◁ f ≫ X ◁ k := by
  simp only [whiskerLeft_def, comp_def, Stem.cast_comp, Stem.comp_twist_left,
    Stem.comp_twist_right, Stem.comp_cast_left, Stem.comp_cast_right, Stem.twist_twist]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp <;> ring

lemma comp_whiskerRight' {X₁ X₂ X₃ : Sphere g} (f : X₁ ⟶ X₂) (k : X₂ ⟶ X₃) (Y : Sphere g) :
    (f ≫ k) ▷ Y = f ▷ Y ≫ k ▷ Y := by
  simp only [whiskerRight_def, comp_def, Stem.cast_comp, Stem.comp_cast_left, Stem.comp_cast_right]

lemma whisker_exchange' {X₁ X₂ Y₁ Y₂ : Sphere g} (f : X₁ ⟶ X₂) (k : Y₁ ⟶ Y₂) :
    X₁ ◁ k ≫ f ▷ Y₂ = f ▷ Y₁ ≫ X₂ ◁ k := by
  simp only [whiskerLeft_def, whiskerRight_def, comp_def, Stem.comp_twist_left,
    Stem.comp_twist_right, Stem.comp_cast_left, Stem.comp_cast_right]
  rw [Stem.comp_comm _ f k, Stem.twist_twist]
  refine Stem.twist_congr ⟨X₁.dim.1 * (Y₁.dim - Y₂.dim).1, ?_⟩
    ⟨X₁.dim.2 * (Y₁.dim - Y₂.dim).2, ?_⟩ _
  · simp; ring
  · simp; ring

lemma whiskerLeft_id' (X Y : Sphere g) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  simp [whiskerLeft_def, id_def]

lemma id_whiskerRight' (X Y : Sphere g) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  simp [whiskerRight_def, id_def]

instance : MonoidalCategory (Sphere g) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change 𝟙 X ▷ Y ≫ X ◁ 𝟙 Y = _
    rw [whiskerLeft_id', id_whiskerRight', Category.comp_id]
  tensorHom_comp_tensorHom f₁ f₂ k₁ k₂ := by
    change (f₁ ▷ _ ≫ _ ◁ f₂) ≫ (k₁ ▷ _ ≫ _ ◁ k₂) = (f₁ ≫ k₁) ▷ _ ≫ _ ◁ (f₂ ≫ k₂)
    rw [whiskerLeft_comp', comp_whiskerRight', Category.assoc, Category.assoc,
      reassoc_of% whisker_exchange' k₁ f₂]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    change ((f₁ ▷ _ ≫ _ ◁ f₂) ▷ _ ≫ _ ◁ f₃) ≫ _ = _ ≫ (f₁ ▷ _ ≫ _ ◁ (f₂ ▷ _ ≫ _ ◁ f₃))
    simp only [associator_def, isoOfEq_hom, whiskerLeft_def, whiskerRight_def, comp_def,
      Stem.comp_twist_left, Stem.comp_twist_right, Stem.comp_cast_left, Stem.comp_cast_right,
      Stem.twist_twist, Stem.cast_comp, Stem.cast_twist, Stem.one_comp, Stem.comp_one]
    refine congrArg₂ Stem.twist ?_ (Stem.comp_assoc _ _ _ _ f₃ f₂ f₁).symm
    refine Prod.ext ?_ ?_ <;> simp [tensorObj_dim] <;> ring
  leftUnitor_naturality f := by
    simp [whiskerLeft_def, leftUnitor_def, comp_def, isoOfEq_hom, tensorUnit_dim]
  rightUnitor_naturality f := by simp [whiskerRight_def, rightUnitor_def, comp_def, isoOfEq_hom]
  pentagon := by
    simp [whiskerLeft_def, whiskerRight_def, associator_def, comp_def, isoOfEq_hom, tensorObj_dim,
      add_assoc]
  triangle := by
    simp [whiskerLeft_def, whiskerRight_def, associator_def, comp_def, isoOfEq_hom, leftUnitor_def,
      rightUnitor_def, tensorObj_dim, tensorUnit_dim]

end Sphere

end ComplementaryLemmas.EquivariantStems
