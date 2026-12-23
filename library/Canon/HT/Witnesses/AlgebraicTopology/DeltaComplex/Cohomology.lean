import Canon.AlgebraicTopology.DeltaComplex.Cohomology
import Canon.AlgebraicTopology.DeltaComplex.Cohomology.Sanity

namespace HT.Witnesses.AlgebraicTopology.DeltaComplex.Cohomology

open Topology.DeltaComplexStructure

noncomputable example : TransverseCurveSystem Triangle.triangle Triangle.psi :=
  Triangle.curveSystem

example : Nonempty (TransverseCurveSystem Triangle.triangle Triangle.psi) :=
  Triangle.nonempty_transverseCurveSystem_triangle

example : Triangle.psi ≠ 0 := Triangle.psi_ne_zero

end HT.Witnesses.AlgebraicTopology.DeltaComplex.Cohomology
