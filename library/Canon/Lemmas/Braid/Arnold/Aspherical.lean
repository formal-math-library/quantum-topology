/-
The ordered configurations of the plane as an Eilenberg–MacLane space.
-/
import Canon.Lemmas.ConfigurationSpace.Asphericity
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Topology.EilenbergMacLane

/-!
# The ordered configurations of the plane are a `K(P_n, 1)`

Path connectedness, the fundamental group and the vanishing of the higher homotopy groups, put
together.
-/

namespace Braid

/-- The fundamental group of the ordered configurations at any base point is the pure braid
group. -/
theorem nonempty_fundamentalGroup_mulEquiv (n : ℕ)
    (x : TopCat.configurationSpace (Fin n) ℂ) :
    Nonempty (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x ≃* PureBraidGroup n) := by
  have : PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) :=
    ConfigurationSpace.pathConnectedSpace n
  obtain ⟨_, ψ, _, hψ, _⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x
    (ConfigurationSpace.natTuple n)).trans
      ((MulEquiv.inv' _).trans (MulEquiv.ofBijective ψ hψ).symm)⟩

/-- The ordered configurations of the plane are an Eilenberg–MacLane space of the pure braid
group. -/
theorem isEilenbergMacLaneOneB_configurationSpace (n : ℕ) :
    IsEilenbergMacLaneOneB (PureBraidGroup n) (TopCat.configurationSpace (Fin n) ℂ) := by
  refine ⟨ConfigurationSpace.pathConnectedSpace n,
    fun x => ⟨nonempty_fundamentalGroup_mulEquiv n x, fun m hm => ?_⟩⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  exact ConfigurationSpace.subsingleton_homotopyGroup (Fin m) n x

end Braid
