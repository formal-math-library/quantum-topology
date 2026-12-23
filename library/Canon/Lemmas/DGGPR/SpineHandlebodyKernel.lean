/-
The Lagrangian subspace of a standard handlebody is a kernel in homology.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# Standard handlebodies in homology

The surfaces of the library carry Lagrangian subspaces of their first cohomology. Poincaré duality
turns the one of a standard handlebody into a kernel in homology.

* `DGGPR.DecoratedCobordism.isSpineHandlebody_iff_kernel`
-/

open CategoryTheory MonoidalCategory AlgebraicTopology

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- `M` is a standard handlebody with its graph as a spine exactly if the graph is a spine, the
weight is `0` and the Lagrangian subspace of the surface is, by Poincaré duality `D`, the kernel of
the map from the first homology of the surface to that of the manifold. -/
theorem isSpineHandlebody_iff_kernel (M : DecoratedCobordism DecoratedSurface.empty S)
    {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne S.surface.carrier}
    (hD : Checks.IsDuality S.surface D) :
    M.IsSpineHandlebody ↔ M.graph.IsSpine ∧ M.weight = 0 ∧
      S.lagrangian.map D.toLinearMap =
        LinearMap.ker (Checks.HomologyOne.map M.toBordismB.outEnd) := by
  rw [← Checks.map_pushLagrangian_bot M.toBordismB hD,
    (Submodule.map_injective_of_injective D.injective).eq_iff, and_comm (a := M.weight = 0)]
  exact Iff.rfl

end DGGPR.DecoratedCobordism
