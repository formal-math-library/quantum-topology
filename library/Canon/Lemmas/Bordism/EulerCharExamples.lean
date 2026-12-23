/-
The Euler characteristic of the point, the interval, the circle and the disc.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Bordism.Circle
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The Euler characteristic of some manifolds and bordisms

Values of the Euler characteristic `AlgebraicTopology.eulerCharacteristic` of singular homology
on the simplest objects and bordisms of the bordism category: the point and the interval have
Euler characteristic `1`, the circle has Euler characteristic `0` and the disc has Euler
characteristic `1`.
-/

open AlgebraicTopology

noncomputable section

namespace BordismB

/-- The positive point has Euler characteristic `1`. -/
theorem eulerCharacteristic_point : eulerCharacteristic point.carrier = 1 :=
  haveI : ContractibleSpace (EuclideanSpace ℝ (Fin 0)) := inferInstance
  eulerCharacteristic_eq_one_of_contractibleSpace (EuclideanSpace ℝ (Fin 0))

/-- The interval has Euler characteristic `1`. -/
theorem eulerCharacteristic_interval : eulerCharacteristic interval.carrier = 1 :=
  haveI : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  eulerCharacteristic_eq_one_of_contractibleSpace (Set.Icc (0 : ℝ) 1)

/-- The circle has Euler characteristic `0`: it is the unit circle of the Euclidean plane, and
`χ(X × S¹) = 0` for the one-point space `X`. -/
theorem eulerCharacteristic_circle : eulerCharacteristic circle.carrier = 0 := by
  have h := ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 1).2
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd _)] at h
  have hc : eulerCharacteristic circle.carrier =
      eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    eulerCharacteristic_eq_of_homeomorph Circle.homeomorphEuclideanSphere
  rw [hc, h]
  norm_num

/-- The disc has Euler characteristic `1`: it is homeomorphic to the closed unit disc of the
plane, which is contractible. -/
theorem eulerCharacteristic_disc : eulerCharacteristic disc.carrier = 1 := by
  obtain ⟨ι, h⟩ := disc_spec
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : ContractibleSpace disc.carrier :=
    (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)).contractibleSpace
  exact eulerCharacteristic_eq_one_of_contractibleSpace disc.carrier

end BordismB
