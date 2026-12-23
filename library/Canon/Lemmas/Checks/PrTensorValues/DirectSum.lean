/-
Direct sums of simple objects in a category of modules are the semisimple modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Simple
import Canon.Lemmas.PrTensor.CompactProjective
import Mathlib.Algebra.Category.ModuleCat.Products
import Canon.PrTensor.Fusion

/-!
# Direct sums of simple modules

An object of a category is a direct sum of simple objects when it is a coproduct of a possibly
infinite family of simple objects. For modules over a ring these are the semisimple modules, that is
the modules in which every submodule has a complement.

## Main statements

* `Checks.PrFusion.isDirectSumOfSimples_iff_isSemisimpleModule`
-/

universe u

open CategoryTheory Limits PrTensor PrTensorLemmas

namespace Checks.PrFusion

/-- **A module is a direct sum of simple objects exactly when it is semisimple.** -/
theorem isDirectSumOfSimples_iff_isSemisimpleModule {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    IsDirectSumOfSimples M ↔ IsSemisimpleModule R M := by
  constructor
  · rintro ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩
    have : IsSemisimpleModule R c.pt := by
      refine isSemisimpleModule_of_isSemisimpleModule_submodule'
        (p := fun j : Discrete ι => LinearMap.range (c.ι.app j).hom) (fun j => ?_)
        (iSup_range_ι_eq_top c hc)
      have : IsSimpleModule R ((Discrete.functor S).obj j) :=
        simple_iff_isSimpleModule.1 (hS j.as)
      exact IsSemisimpleModule.range _
    exact IsSemisimpleModule.congr e.toLinearEquiv
  · intro _
    classical
    obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R M
    refine ⟨s, fun m => ModuleCat.of R m.1, ModuleCat.coproductCocone _, fun m => ?_,
      ⟨ModuleCat.coproductCoconeIsColimit _⟩, ⟨e.toModuleIso⟩⟩
    have := hs m
    exact simple_of_isSimpleModule

end Checks.PrFusion
