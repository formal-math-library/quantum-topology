import Canon.Braid.PlaneConfiguration
import Canon.Braid.Pure
import Canon.Topology.EilenbergMacLane

/-!
# Asphericity of the ordered configurations of the plane

The space `M_n` of `n` ordered distinct points of `ℂ` is an Eilenberg–MacLane space of type
`K(P_n, 1)` of the pure braid group `P_n`.
-/

open scoped Topology

namespace FurtherTheorems

/-- **Asphericity of the ordered configurations of the plane** (Fadell–Neuwirth). For `n ≥ 1` the
space `M_n` of the tuples `(z_1, …, z_n)` of distinct complex numbers is path-connected, and at
every base point its homotopy groups in the degrees `k ≥ 2` are trivial. So `M_n` is a `K(P_n, 1)`,
where `P_n` is its fundamental group at `(1, …, n)`; this is the pure braid group, that is, it is
isomorphic to the kernel of the homomorphism from the braid group to the permutations.

Catalogue: qt-thm-w-part-artin-braid-presentation-1 -/
theorem orderedConfigurationSpace_aspherical (n : ℕ) (hn : 1 ≤ n) :
    PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) ∧
      (∀ (x : TopCat.configurationSpace (Fin n) ℂ) (k : ℕ), 2 ≤ k →
        Subsingleton (π_ k (TopCat.configurationSpace (Fin n) ℂ) x)) ∧
      IsEilenbergMacLaneOneB (Braid.ConfigPureBraidGroup n)
        (TopCat.configurationSpace (Fin n) ℂ) ∧
      Nonempty (Braid.ConfigPureBraidGroup n ≃* Braid.PureBraidGroup n) := sorry

end FurtherTheorems
