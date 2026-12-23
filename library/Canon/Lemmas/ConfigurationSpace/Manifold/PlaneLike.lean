import Canon.Lemmas.ConfigurationSpace.Asphericity
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.ConfigurationSpace.Manifold.Bundle

/-!
# Configurations on a space homeomorphic to the plane

* `ConfigurationSpace.subsingleton_homotopyGroup_of_planeLike`: the higher homotopy groups are
  trivial.
-/

namespace ConfigurationSpace

/-- The higher homotopy groups of the configurations on a space homeomorphic to the plane are
trivial. -/
theorem subsingleton_homotopyGroup_of_planeLike {M : Type*} [TopologicalSpace M] (e : ℂ ≃ₜ M)
    (N : Type*) [Fintype N] [DecidableEq N] [Nontrivial N] (n : ℕ)
    (x : TopCat.configurationSpace (Fin n) M) :
    Subsingleton (HomotopyGroup N (TopCat.configurationSpace (Fin n) M) x) := by
  let g : TopCat.configurationSpace (Fin n) ℂ ≃ₜ TopCat.configurationSpace (Fin n) M :=
    tupleHomeomorph e
  have h := HomotopyGroup.subsingleton_of_homeomorph g (x := g.symm x)
    (subsingleton_homotopyGroup N n (g.symm x))
  rwa [g.apply_symm_apply] at h

end ConfigurationSpace
