import Canon.Lemmas.ClassicalLanglands.DerivedAdjunction
import Canon.Lemmas.ClassicalLanglands.KProjectiveResolution
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Derived extension of scalars

For a homomorphism `φ : A ⟶ A'` of commutative rings, `- ⊗^L_A A'` is the functor from the
derived category of `A`-modules to that of `A'`-modules that is left adjoint to restriction of
scalars. On a K-projective complex it is `- ⊗_A A'` in each degree.

## Main definitions

* `ModuleCat.derivedExtendScalars φ`: the functor `- ⊗^L_A A'`.
* `ModuleCat.derivedExtendScalarsAdj φ`: its adjunction with restriction of scalars.
-/

universe w w' u

open CategoryTheory

namespace ModuleCat

variable {A A' : CommRingCat.{u}} (φ : A ⟶ A') [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A')]

/-- Restriction of scalars has a left adjoint on derived categories, as every complex of modules
has a K-projective resolution. -/
theorem isRightAdjoint_mapDerivedCategory_restrictScalars :
    (restrictScalars.{u} φ.hom).mapDerivedCategory.IsRightAdjoint :=
  have : (extendScalars.{u} φ.hom).Additive :=
    (extendRestrictScalarsAdj φ.hom).left_adjoint_additive
  (extendRestrictScalarsAdj φ.hom).isRightAdjoint_mapDerivedCategory
    fun K ↦ CochainComplex.exists_isKProjective_quasiIso K

/-- The derived tensor product `- ⊗^L_A A'` along `φ : A ⟶ A'`, on the unbounded derived
categories of modules: the left adjoint of restriction of scalars (unique up to a unique
isomorphism). It is computed by extending scalars termwise in a K-projective resolution.
See more: Grothendieck–Dieudonné, EGA III, 6.3 (standard) -/
noncomputable def derivedExtendScalars :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A') :=
  have := isRightAdjoint_mapDerivedCategory_restrictScalars φ
  (restrictScalars.{u} φ.hom).mapDerivedCategory.leftAdjoint

/-- The adjunction of `- ⊗^L_A A'` with restriction of scalars on derived categories. -/
noncomputable def derivedExtendScalarsAdj :
    derivedExtendScalars φ ⊣ (restrictScalars.{u} φ.hom).mapDerivedCategory :=
  have := isRightAdjoint_mapDerivedCategory_restrictScalars φ
  Adjunction.ofIsRightAdjoint _

end ModuleCat
