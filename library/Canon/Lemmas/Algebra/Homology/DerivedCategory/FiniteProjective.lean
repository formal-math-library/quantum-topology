import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.FurtherTheory.InfinityCat.CompactGenerator
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Finite projective modules are compact

In the derived category of modules over a ring, finite projective modules are compact, and so are
the cokernels of injections between compact modules.

## Main results

* `DerivedCategory.factorsFiniteSums_single_of_projective`
* `DerivedCategory.factorsFiniteSums_single_of_shortExact`
-/

universe w u

open CategoryTheory Limits Triangulated CompactThick

noncomputable section

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **Finite projective modules are compact** in the derived category. -/
theorem factorsFiniteSums_single_of_projective (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
      ((singleFunctor _ 0).obj (ModuleCat.of R M)) := by
  let P := factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
  let F := singleFunctor (ModuleCat.{u} R) 0
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine FurtherTheory.factorsFiniteSums_of_retract (Retract.map
    ⟨ModuleCat.ofHom s, ModuleCat.ofHom (Y := M) f, ModuleCat.hom_ext hs⟩ F) ?_
  exact P.prop_of_iso (F.mapIso (ModuleCat.biproductIsoPi fun _ : Fin r => ModuleCat.of R R))
    (P.prop_of_iso (Functor.mapBiproduct F fun _ : Fin r => ModuleCat.of R R).symm
      (P.prop_of_iso (biproduct.isoProduct _).symm
        (P.prop_product fun _ => factorsFiniteSums_free)))

/-- The cokernel of an injection of compact modules is compact. -/
theorem factorsFiniteSums_single_of_shortExact {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (h₁ : factorsFiniteSums.{u} _ ((singleFunctor _ 0).obj S.X₁))
    (h₂ : factorsFiniteSums.{u} _ ((singleFunctor _ 0).obj S.X₂)) :
    factorsFiniteSums.{u} _ ((singleFunctor _ 0).obj S.X₃) :=
  (factorsFiniteSums.{u} _).ext_of_isTriangulatedClosed₃ _ hS.singleTriangle_distinguished h₁ h₂

end DerivedCategory

end
