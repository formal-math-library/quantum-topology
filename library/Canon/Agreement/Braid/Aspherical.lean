import Canon.Topology.EilenbergMacLane

/-!
# Spaces that are Eilenberg–MacLane spaces of their own fundamental groups

## Main definitions

* `RefAgreement.Braid.IsKPiOne X`: the space `X` is a `K(π₁(X), 1)`.
-/

universe u

namespace RefAgreement.Braid

/-- The space `X` is a `K(π₁(X), 1)`: it is path-connected and, at each point `x`, an
Eilenberg–MacLane space of type `K(G, 1)` for its fundamental group `G` at `x`.

See more: paris-braid-groups-artin p.8
See more: afw-3-manifold-groups p.32
Convention: the unary property of Paris, with no group given: path-connected stands for connected; any space is allowed where the source has CW-complexes, the vanishing of higher homotopy groups being there its equivalent form; as in `IsEilenbergMacLaneOneB` the group is taken at each point. -/
def IsKPiOne (X : Type u) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∀ x : X, IsEilenbergMacLaneOneB (FundamentalGroup X x) X

end RefAgreement.Braid
