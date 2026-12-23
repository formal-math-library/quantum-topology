/-
Inert morphisms of grids give coCartesian edges of module families.
-/
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges

/-!
# The intervals of a grid send inert morphisms to coCartesian edges

A morphism of grids that puts exactly one interval into each interval of its target, discarding
the others, multiplies nothing: its image among the families of algebra colours is coCartesian.

## Main results

* `ChainFactorization.isCoCartesianEdge_gridModules_of_existsUnique`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

/-- **A morphism of grids with one interval in each interval of its target goes to a coCartesian
edge of module families.** -/
theorem isCoCartesianEdge_gridModules_of_existsUnique {g g' : CubeGrid.{u} 1} (f : g ⟶ g')
    (hf : ∀ a, ∃! i, Grid.cells.map f i = some a) :
    IsCoCartesianEdge moduleEnvelope
      (gridModules.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve (CubeGrid.{u} 1)) _⦋1⦌)) := by
  choose ι hι hu using hf
  rw [show gridModules.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve (CubeGrid.{u} 1)) _⦋1⦌) =
      (ComposableArrows.mk₁ (gridModulesFunctor.map f) : (nerve ModuleFamily.{u}) _⦋1⦌) from
    nerveMap_app_mk₁ (F := gridModulesFunctor) f]
  refine ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ ι fun a => ?_
  change cellsFibre f a = [ι a]
  exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
    ((pairwise_cellsFibre f a).imp fun h => ne_of_lt h) (List.nodup_singleton _)).2 fun i => by
      exact ⟨fun h => List.mem_singleton.2 (hu a i ((mem_cellsFibre f i a).1 h)),
        fun h => (mem_cellsFibre f i a).2 ((List.mem_singleton.1 h).symm ▸ hι a)⟩)

end ChainFactorization
