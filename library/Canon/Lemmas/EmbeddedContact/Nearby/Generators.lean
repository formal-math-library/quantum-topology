/-
Generators of embedded contact homology of bounded action.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action

/-!
# Generators of bounded action

A non-degenerate contact form has finitely many generators of bounded action.

## Main result

* `EmbeddedContact.finite_generatorBelow`
-/

universe u

open Manifold3 Set
open scoped ContDiff Manifold

namespace EmbeddedContact

/-- **Finitely many generators** have action less than `L`. -/
theorem finite_generatorBelow {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
    {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {L : ℝ} (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) : Finite (GeneratorBelow α Γ L) :=
  finite_univ_iff.1 <| ((finite_setOf_action_le hα hn L).preimage
    (f := fun m : GeneratorBelow α Γ L => m.1.1) fun _ _ _ _ h => Subtype.ext (Subtype.ext h)).subset
      fun m _ => ⟨m.1.2.1.1, m.2.le⟩

end EmbeddedContact
