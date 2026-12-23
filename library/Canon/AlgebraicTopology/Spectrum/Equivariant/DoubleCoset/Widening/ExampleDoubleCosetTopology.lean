import Canon.AlgebraicTopology.Spectrum.Equivariant.DoubleCoset
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Int

namespace DoubleCosetProbe

/-- For a group `G` with a topology and subgroups `K`, `H`, the projection `G ⧸ H → K\G/H` is a
quotient map for the topology that `Subgroup.DoubleCosetSpace` carries by instance. -/
theorem doubleCosetSpace_isQuotientMap {G : Type} [Group G] [TopologicalSpace G]
    (K H : Subgroup G) :
    Topology.IsQuotientMap
      (Quotient.mk (MulAction.orbitRel K (G ⧸ H)) : G ⧸ H → K.DoubleCosetSpace H) :=
  isQuotientMap_quotient_mk'

/-- The composite `G → G ⧸ H → K\G/H` is a quotient map: `K\G/H` carries the quotient topology
of `G`. -/
theorem doubleCosetSpace_isQuotientMap_comp {G : Type} [Group G] [TopologicalSpace G]
    (K H : Subgroup G) :
    Topology.IsQuotientMap
      (fun g : G => (Quotient.mk (MulAction.orbitRel K (G ⧸ H)) (g : G ⧸ H) :
        K.DoubleCosetSpace H)) :=
  (doubleCosetSpace_isQuotientMap K H).comp (QuotientGroup.isQuotientMap_mk H)

end DoubleCosetProbe
