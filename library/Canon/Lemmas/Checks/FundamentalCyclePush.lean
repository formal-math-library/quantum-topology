/-
The image of a fundamental cycle in a space of any universe.
-/
import Canon.Bordism.FundamentalCycle
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Images of fundamental cycles in large spaces

`BordismB.FundamentalCycle.push` sends a fundamental cycle of a manifold `Y` along a map from `Y` to
a space `X` in `Type`.  A space in a larger universe is no exception.  A map from `Y` to it is a map
onto a space in `Type` followed by an embedding, and the chain obtained in this way is the one of
`Y`, each of its simplices being composed with the given map.

## Main results

* `Checks.FundamentalCyclePush.exists_comp_eq`: the map onto a space in `Type`.
* `Checks.FundamentalCyclePush.mapDomain_push`: the chain in the large space.
-/

universe u

namespace Checks.FundamentalCyclePush

open BordismB AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The image of a space `Y` in `Type` under a continuous map is homeomorphic to a space in
`Type`. -/
theorem exists_comp_eq {Y : Type} [TopologicalSpace Y] (ι : C(Y, X)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (κ : C(Y, Z)) (j : C(Z, X)),
      Function.Surjective κ ∧ Topology.IsEmbedding j ∧ j.comp κ = ι := by
  let j : Quot (fun y y' => ι y = ι y') → X := Quot.lift ι fun _ _ => id
  let _ : TopologicalSpace (Quot fun y y' => ι y = ι y') := .induced j inferInstance
  have hj : Topology.IsEmbedding j := ⟨⟨rfl⟩, by
    rintro ⟨y⟩ ⟨y'⟩ h
    exact Quot.sound h⟩
  have hκ : Continuous (j ∘ Quot.mk _) := ι.continuous
  exact ⟨_, inferInstance, ⟨Quot.mk _, continuous_induced_rng.2 hκ⟩, ⟨j, hj.continuous⟩,
    Quot.mk_surjective, hj, rfl⟩

/-- The image of a fundamental cycle of `Y` in a space `Z` in `Type`, read in a space `X` to which
`Z` is mapped, consists of the simplices of the cycle composed with the map from `Y` to `X`. -/
theorem mapDomain_push {m : ℕ} {Y : ClosedOrientedManifold m} (y : FundamentalCycle Y) {Z : Type}
    [TopologicalSpace Z] (κ : C(Y.carrier, Z)) (j : C(Z, X)) :
    (y.push κ).mapDomain (fun σ => j.comp (SingularSimplex.toMap σ)) =
      y.chain.mapDomain fun σ => (j.comp κ).comp (SingularSimplex.toMap σ) :=
  Finsupp.mapDomain_comp.symm

end Checks.FundamentalCyclePush
