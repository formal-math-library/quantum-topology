import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Connected.Clopen


open scoped Classical in
noncomputable def reducedBoundaryCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] : ℕ :=
  if Nonempty (F ≃ₜ Circle × unitInterval) then 1
  else Nat.card (ConnectedComponents (I.boundary F))

namespace Biangle

def Cylinder : Type :=
  Quot fun p q : unitInterval × ℝ => (p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 1 ∧ p.2 = q.2

instance : TopologicalSpace Cylinder := inferInstanceAs (TopologicalSpace (Quot _))

end Biangle
