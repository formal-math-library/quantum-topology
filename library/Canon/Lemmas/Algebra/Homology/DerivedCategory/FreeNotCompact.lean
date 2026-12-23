import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Free modules of infinite rank are not compact

The inclusion of a compact object into an infinite sum of copies of an object factors through a
finite one, so an infinite sum of copies of the ring is not compact.

## Main results

* `DerivedCategory.not_factorsFiniteSums_single_of_basis`
-/

universe w u

open CategoryTheory Limits Triangulated CompactThick

noncomputable section

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **A free module of infinite rank is not compact** in the derived category. -/
theorem not_factorsFiniteSums_single_of_basis [Nontrivial R] {J : Type u} [Infinite J]
    {M : Type u} [AddCommGroup M] [Module R M] (b : Module.Basis J R M) :
    ¬ factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
      (Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R M))) := by
  classical
  intro h
  let F := HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0 ⋙ Q
  let Z : J → ModuleCat.{u} R := fun _ => ModuleCat.of R R
  have : PreservesColimitsOfShape (Discrete J) F := comp_preservesColimitsOfShape _ _
  have i : ModuleCat.of R M ≅ ∐ Z := (b.repr ≪≫ₗ finsuppLEquivDirectSum R R J).toModuleIso ≪≫
    (ModuleCat.coprodIsoDirectSum Z).symm
  have hc : IsColimit (Cofan.mk (F.obj (∐ Z)) fun j => F.map (Sigma.ι Z j)) :=
    isColimitMapCoconeCofanMkEquiv F _ _ (isColimitOfPreserves F (coproductIsCoproduct Z))
  have h' : factorsFiniteSums.{u} _ (F.obj (∐ Z)) :=
    (factorsFiniteSums.{u} _).prop_of_iso (F.mapIso i) h
  have hz : IsZero (F.obj (ModuleCat.of R R)) := FurtherTheory.isZero_of_factorsFiniteSums hc h'
  have h₁ : 𝟙 (ModuleCat.of R R) = 0 :=
    (singleFunctor (ModuleCat.{u} R) 0).map_injective (hz.eq_of_src _ _)
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) (1 : R))

end DerivedCategory

end
