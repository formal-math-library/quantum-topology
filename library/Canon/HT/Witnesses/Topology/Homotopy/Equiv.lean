import Canon.Topology.Homotopy.Equiv
import Canon.Topology.Homotopy.Equiv.Sanity

namespace HT.Witnesses.Topology.Homotopy.Equiv

/-- The cylinder `S¹ × I` deformation retracts onto its bottom circle `S¹ × {0}` by
`f_t(z, s) = (z, (1 - t) s)`, fixed on `S¹ × {0}` at every stage (Hatcher, Ch. 0, p. 2). -/
def cylinder : ContinuousMap.DeformationRetraction HomotopyEquiv.Sanity.cylinderBase :=
  HomotopyEquiv.Sanity.cylinderDeformationRetraction

/-- The closed unit disk `D² ⊆ ℝ²` deformation retracts onto its centre by the straight-line
contraction `f_t(x) = (1 - t) x`. -/
def disk : ContinuousMap.DeformationRetraction HomotopyEquiv.Sanity.diskCentreSet :=
  HomotopyEquiv.Sanity.diskDeformationRetraction

end HT.Witnesses.Topology.Homotopy.Equiv

