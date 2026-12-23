import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.UnderlyingColimits
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.UnderlyingFibre
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer

/-!
# The underlying functor of left modules is linear and preserves small colimits

The value at `[0]` of a coCartesian edge of left modules is coCartesian and is joined to its image
under an underlying functor by coCartesian edges, so an underlying functor preserves coCartesian
edges; over the set without points it is the value at `[0]`, which preserves small colimits
(Lurie, *Higher algebra*, Corollaries 4.2.3.2 and 4.2.3.5).

## Main results

* `InfinityCat.leftModuleFamily.IsUnderlyingFunctor.isCoCartesianEdge_map`
* `InfinityCat.leftModuleFamily.IsUnderlyingFunctor.isCocontinuousModuleFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.leftModuleFamily.IsUnderlyingFunctor

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- **An underlying functor preserves coCartesian edges.** -/
theorem isCoCartesianEdge_map (h : IsCommutativeModule q s r) (hU : IsUnderlyingFunctor q s r A U)
    (e : (leftModuleFamily q s r A : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (toBase q s r A) e) : IsCoCartesianEdge s (U.app _ e) := by
  obtain ⟨H, -, -, h₀, hc, rfl⟩ := hU
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  refine isCoCartesianEdge_app_end h.isCoCartesianFibration.1 H e ?_ hc
  rw [h₀]
  refine (congrArg (IsCoCartesianEdge s) ?_).mp
    (isCoCartesianEdge_value A h e he (NDelta.pt fun _ => ⦋0⦌))
  exact congrArg (fun z => (value q s r A).app _ (z, e)) (const_app_one
    (A := (leftModuleFamily q s r A : SSet.{u})) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) e).symm

/-- **An underlying functor is a colimit-preserving linear functor.** -/
theorem isCocontinuousModuleFunctor (hM : IsPresentableCommutativeModule.{w} q s r)
    (hU : IsUnderlyingFunctor q s r A U) :
    IsCocontinuousModuleFunctor.{w} (toBase q s r A) (toAlgebra q s r A) s r U := by
  obtain ⟨h, -⟩ := id hM
  refine ⟨hU.comp_algebra, hU.comp_base, hU.isCoCartesianEdge_map h, ?_⟩
  have := h.isCoCartesianFibration.1
  have := (isCoCartesianFibration_toBase A h).1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hM.hasColimitsOfShape_fibre hK) (preservesSmallColimits_underlyingMap A hM)
    (hU.areNaturallyEquivalent_underlyingMap h)

end InfinityCat.leftModuleFamily.IsUnderlyingFunctor
