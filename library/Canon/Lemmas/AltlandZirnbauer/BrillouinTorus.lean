import Canon.AltlandZirnbauer.BandInsulator
import Mathlib.Topology.Algebra.PontryaginDual

/-!
# The Brillouin torus as a Pontryagin dual

The Brillouin torus of a group of translations is the Pontryagin dual of the discrete group.

## Main results

* `AltlandZirnbauer.BrillouinTorus.exists_homeomorph_pontryaginDual`
-/

namespace AltlandZirnbauer.BrillouinTorus

/-- The Brillouin torus of a discrete group of translations is homeomorphic to its Pontryagin dual,
by the map that keeps the values of a character. -/
theorem exists_homeomorph_pontryaginDual (N : Type) [Group N] [TopologicalSpace N]
    [DiscreteTopology N] :
    ∃ e : BrillouinTorus N ≃ₜ PontryaginDual N, ∀ (χ : BrillouinTorus N) (n : N), e χ n = χ n := by
  let f : BrillouinTorus N ≃ PontryaginDual N :=
    { toFun := fun χ => (⟨χ, continuous_of_discreteTopology⟩ : N →ₜ* Circle)
      invFun := fun χ => (χ : N →ₜ* Circle).toMonoidHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨f.toHomeomorphOfIsInducing ?_, fun _ _ => rfl⟩
  refine (Topology.IsInducing.of_comp_iff (g := fun (χ : PontryaginDual N) (n : N) => χ n)
    ?_).1 ⟨rfl⟩
  exact ContinuousMap.isHomeomorph_coe.isInducing.comp
    (ContinuousMonoidHom.isInducing_toContinuousMap N Circle)

end AltlandZirnbauer.BrillouinTorus
