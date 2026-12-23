import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Generator.Basic

/-!
# Modules over a simplicial ring form a Grothendieck abelian category

Filtered colimits of modules over a simplicial ring are exact, being so at every level, and the
free modules on the standard simplices separate.

## Main results

* `SimplicialDifferential.isGrothendieckAbelian`.
-/

universe u

open CategoryTheory Opposite Limits

namespace SimplicialDifferential

variable (R : SimplexCategoryᵒᵖ ⥤ RingCat.{u})

/-- The free module on a standard simplex. -/
noncomputable abbrev freeSimplex (p : ULift.{u} SimplexCategory) : PresheafOfModules.{u} R :=
  (PresheafOfModules.free R).obj (uliftYoneda.{u}.obj p.down)

/-- The free modules on the standard simplices separate. -/
theorem isSeparating_freeSimplex : ObjectProperty.IsSeparating (.ofObj (freeSimplex R)) := by
  intro M N f g hfg
  refine PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h := hfg _ (ObjectProperty.ofObj_apply _ ⟨p.unop⟩)
    (PresheafOfModules.freeHomEquiv.symm (uliftYonedaEquiv.symm x))
  have h' := congrArg PresheafOfModules.freeHomEquiv h
  have key : ∀ φ : M ⟶ N, uliftYonedaEquiv (PresheafOfModules.freeHomEquiv
      (PresheafOfModules.freeHomEquiv.symm (uliftYonedaEquiv.symm x) ≫ φ)) = φ.app p x :=
    fun φ => congrArg (φ.app p) ((congrArg uliftYonedaEquiv
      (PresheafOfModules.freeHomEquiv.apply_symm_apply _)).trans
        ((uliftYonedaEquiv (F := M.presheaf ⋙ forget _) (X := p.unop)).apply_symm_apply x))
  exact (key f).symm.trans ((congrArg uliftYonedaEquiv h').trans (key g))

/-- **Modules over a simplicial ring form a Grothendieck abelian category.** -/
theorem isGrothendieckAbelian : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} R) where
  hasSeparator := ⟨_, (isSeparating_freeSimplex R).isSeparator_coproduct⟩
  ab5OfSize := ⟨fun K _ _ =>
    have : (PresheafOfModules.toPresheaf.{u} R).ReflectsIsomorphisms := inferInstance
    have : ReflectsFiniteLimits (PresheafOfModules.toPresheaf.{u} R) :=
      ⟨fun J _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
    HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf.{u} R)⟩

end SimplicialDifferential
