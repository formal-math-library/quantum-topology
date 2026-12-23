import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.SingleObj
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Complex.Basic

namespace MateWidening.StarBicategory

open CategoryTheory Bicategory

/-- The one object of the bicategory of scalars in `R`. -/
structure ScalarPt (R : Type) : Type where
  /-- The point. -/
  pt : Unit

variable (R : Type) [CommRing R] [StarRing R]

/-- One object, one 1-morphism, 2-morphisms the elements of `R` (composition the product),
whiskering the identity, identity structure cells. -/
instance bicategory : Bicategory.{0, 0} (ScalarPt R) where
  Hom _ _ := SingleObj R
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact ((mul_one _).trans (one_mul _)).symm
  comp_whiskerLeft := by intros; exact ((mul_one _).trans (one_mul _)).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact ((mul_one _).trans (one_mul _)).symm
  whiskerRight_comp := by intros; exact ((mul_one _).trans (one_mul _)).symm
  whisker_assoc := by intros; exact ((mul_one _).trans (one_mul _)).symm
  whisker_exchange := by intros; exact mul_comm _ _
  pentagon := by intros; exact mul_one _
  triangle := by intros; exact mul_one _

/-- The hom-categories are preadditive: the sum of 2-morphisms is the sum in `R`. -/
instance preadditive (a b : ScalarPt R) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup R)
  add_comp _ _ _ _ _ _ := mul_add _ _ _
  comp_add _ _ _ _ _ _ := add_mul _ _ _

/-- The hom-categories are `R`-linear: the scalar multiple is the product in `R`. -/
instance linear (a b : ScalarPt R) : Linear R (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module R R)
  smul_comp _ _ _ _ _ _ := mul_left_comm _ _ _
  comp_smul _ _ _ _ _ _ := mul_assoc _ _ _

/-- The dagger of a 2-morphism is its star in `R`. -/
instance dagger (a b : ScalarPt R) : DaggerCategory (a ⟶ b) where
  dagger f := (star (show R from f) : R)
  dagger_id _ := star_one R
  dagger_comp f g := star_mul (show R from g) (show R from f)
  dagger_dagger f := star_star (show R from f)

/-- The identity 2-morphism is unitary. -/
theorem isUnitary_id {a b : ScalarPt R} (f : a ⟶ b) : IsUnitary (𝟙 f) :=
  ⟨show (star (1 : R)) * 1 = 1 by simp, show 1 * (star (1 : R)) = 1 by simp⟩

/-- The bicategory of scalars in `R` is a `*`-bicategory over `R`. -/
theorem starBicategory_scalarPt : StarBicategory (ScalarPt R) R where
  whiskerLeft_add := by intros; rfl
  whiskerLeft_smul := by intros; rfl
  add_whiskerRight := by intros; rfl
  smul_whiskerRight := by intros; rfl
  dagger_add s t := star_add (show R from s) (show R from t)
  dagger_smul r s := star_mul' r (show R from s)
  dagger_whiskerLeft _ _ _ _ := rfl
  dagger_whiskerRight _ _ := rfl
  isUnitary_associator _ _ _ := isUnitary_id R _
  isUnitary_leftUnitor f := isUnitary_id R f
  isUnitary_rightUnitor f := isUnitary_id R f

/-- Fact one: the bicategory of scalars in the Gaussian integers `ℤ[i]` is a `*`-bicategory over
`ℤ[i]`.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem starBicategory_gaussian : StarBicategory (ScalarPt GaussianInt) GaussianInt :=
  starBicategory_scalarPt GaussianInt

/-- Fact two: the ring `ℤ[i]` of `starBicategory_gaussian` is not a field, so it is not the
source's `ℂ`: `2` has no inverse in `ℤ[i]`.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem gaussian_two_not_unit : ¬ ∃ x : GaussianInt, 2 * x = 1 := by
  rintro ⟨x, hx⟩
  have h := congrArg Zsqrtd.re hx
  simp at h
  omega

/-- Not degenerate: in `ScalarPt ℤ[i]` the dagger of the 2-endomorphism `i` of the 1-morphism is
`-i`, not `i`.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem dagger_ne_self :
    ∃ s : 𝟙 (⟨()⟩ : ScalarPt GaussianInt) ⟶ 𝟙 (⟨()⟩ : ScalarPt GaussianInt), s† ≠ s :=
  ⟨(⟨0, 1⟩ : GaussianInt), by show (star (⟨0, 1⟩ : GaussianInt) : GaussianInt) ≠ ⟨0, 1⟩; decide⟩

/-- The printed case back: the bicategory of complex scalars is a `*`-bicategory over `ℂ`.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem starBicategory_complex : StarBicategory (ScalarPt ℂ) ℂ :=
  starBicategory_scalarPt ℂ

end MateWidening.StarBicategory
