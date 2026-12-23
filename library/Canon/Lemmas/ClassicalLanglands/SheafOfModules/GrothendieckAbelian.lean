import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Topology.Sheaves.Abelian

/-!
# Sheaves of modules form a Grothendieck abelian category

For a sheaf of rings `R` on a small site, the sheaves of left `R`-modules satisfy AB5 and have a
separator, so they have enough injectives and their `Ext` groups are small.
-/

universe u

open CategoryTheory Limits

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sheafified free modules on representables separate sheaves of modules. -/
theorem isSeparating_sheafification_freeYoneda :
    ObjectProperty.IsSeparating (.ofObj fun X : C =>
      (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).obj
        ((PresheafOfModules.free R.obj).obj (yoneda.obj X))) := by
  intro M N f g hfg
  apply (SheafOfModules.forget.{u} R).map_injective
  apply PresheafOfModules.freeYoneda.isSeparating R.obj
  rintro _ ⟨X⟩ a
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm.injective
  have := hfg _ (ObjectProperty.ofObj_apply _ X)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm a)
  erw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm]
  exact this

/-- Sheaves of modules on a small site form a Grothendieck abelian category: filtered colimits
are exact, being so for presheaves, and sheafified free modules on representables separate. -/
theorem isGrothendieckAbelian : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where
  hasSeparator := ⟨_, (isSeparating_sheafification_freeYoneda R).isSeparator_coproduct⟩
  ab5OfSize := ⟨fun K _ _ => by
    have : HasExactColimitsOfShape K (PresheafOfModules.{u} R.obj) :=
      HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf.{u} R.obj)
    exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K⟩

/-- `Ext` groups of sheaves of modules are small. -/
theorem hasExt : HasExt.{u} (SheafOfModules.{u} R) :=
  have := isGrothendieckAbelian R
  inferInstance

end SheafOfModules
