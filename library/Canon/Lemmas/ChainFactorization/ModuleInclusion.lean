import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation

/-!
# The inclusion at the module colour

## Main results

* `ChainFactorization.moduleInclusion_comp_smashProj`: the inclusion at the module colour lies
  over the identity of pointed finite sets.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-- The inclusion at the module colour lies over the identity of pointed finite sets. -/
theorem moduleInclusion_comp_smashProj {E : SSet.{u}} (p : E ⟶ NFin.{u}) :
    moduleInclusion E ≫ smashProj moduleEnvelope p = p := by
  ext Δ x
  change (CategoryTheory.Functor.prod'
      (((SSet.const (nerveEquiv.symm ModuleFamily.module.{u}) :
          E ⟶ nerve ModuleFamily.{u}).app Δ x :
        ComposableArrows ModuleFamily.{u} Δ.unop.len) ⋙ ModuleFamily.indexFunctor)
      (p.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len) ⋙ FinPtd.smash) = p.app Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := p.app Δ x
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
    fun i j h => ?_
  exact FinPtd.smash_map_one (α.map h)

end ChainFactorization
