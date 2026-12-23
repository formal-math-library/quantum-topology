import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Category.Grp.AB

/-!
# Sheaves of modules on a scheme form a Grothendieck abelian category

The category `X.Modules` satisfies AB5 and has a separator, so it has enough injectives.
Global sections over an affine base are an additive functor.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable (X : Scheme.{u})

/-- Filtered colimits of presheaves of modules on the opens of a scheme are exact, as they are
computed on the underlying presheaves of abelian groups. -/
theorem hasExactColimitsOfShape_presheafOfModules (K : Type u) [SmallCategory K] [IsFiltered K] :
    HasExactColimitsOfShape K (_root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :=
  HasExactColimitsOfShape.domain_of_functor K (_root_.PresheafOfModules.toPresheaf _)

/-- Sheaves of modules on a scheme satisfy AB5, since sheafification is left exact. -/
instance ab5OfSize : AB5OfSize.{u, u} X.Modules where
  ofShape K _ _ :=
    have := hasExactColimitsOfShape_presheafOfModules X K
    (_root_.PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).hasExactColimitsOfShape K

/-- The free sheaves of modules generated on the open sets form a separating family. -/
theorem isSeparating_free :
    ObjectProperty.IsSeparating (.ofObj fun U : X.Opens ↦
      (show X.Modules from (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((_root_.PresheafOfModules.free _).obj (yoneda.obj U)))) := by
  intro M N f g hfg
  apply (toPresheafOfModules X).map_injective
  refine _root_.PresheafOfModules.freeYoneda.isSeparating _ _ _ ?_
  rintro _ ⟨U⟩ a
  let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  obtain ⟨b, rfl⟩ := (adj.homEquiv _ _).surjective a
  have h := congr_arg (adj.homEquiv _ _) (hfg _ (ObjectProperty.ofObj_apply _ U) b)
  exact (adj.homEquiv_naturality_right b f).symm.trans
    (h.trans (adj.homEquiv_naturality_right b g))

/-- Sheaves of modules on a scheme have a separator. -/
instance hasSeparator : HasSeparator X.Modules :=
  ⟨_, (isSeparating_free X).isSeparator_coproduct⟩

/-- Sheaves of modules on a scheme form a Grothendieck abelian category; in particular they
have enough injectives. -/
instance isGrothendieckAbelian : IsGrothendieckAbelian.{u} X.Modules where

end Scheme.Modules

/-- Taking global sections of sheaves of modules on an affine scheme is additive. -/
instance moduleSpecΓFunctor_additive {R : CommRingCat.{u}} :
    (moduleSpecΓFunctor (R := R)).Additive where
  map_add {M N φ ψ} := by
    ext x
    rfl

end AlgebraicGeometry
