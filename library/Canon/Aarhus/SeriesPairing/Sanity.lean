/-
Tests for the pairing of two series of open diagrams.
-/
import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.SeriesPairingValues
import Canon.Lemmas.Jacobi.FullWheels

/-!
# Tests for the pairing of two series

* The pairing of a lens space is an instance of it.
* With the wheels, the exponential of `c` times a strut begins with `c/24` times theta.
-/

noncomputable section

namespace Aarhus

namespace SeriesPairingSanity

open Jacobi GradedCompletion

/-- The pairing of a lens space is the pairing of two series. -/
theorem lensPairing_eq_seriesPairing (p : ℕ) :
    lensPairing p = seriesPairing (FullOpenSpace.wheels ℂ)
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p) :=
  rfl

/-- A value: in degree one the wheels paired with the exponential of `c` times a strut give
`c/24` times the theta graph. -/
theorem component_one_seriesPairing_strut (c : ℂ) :
    component (Space.degreePart ℂ) 1 (seriesPairing (FullOpenSpace.wheels ℂ) (strutExponential c)) =
      (c / 24) • Diagram.theta.cls ℂ := by
  rw [component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ)
    (component_strutExponential_mem c), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, FullOpenSpace.component_zero_wheels,
    FullOpenSpace.component_one_wheels, FullOpenSpace.component_two_wheels, strutExponential,
    component_one_exp, component_ofHomogeneous_self]
  simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, zero_add, add_zero,
    innerProduct_one_strut, innerProduct_wheel_two_strut, smul_zero, smul_smul,
    Space.vertexProj_of_mem ℂ (2 * 1) (Space.cls_mem_trivalentPart ℂ Diagram.theta)]
  congr 1
  simp
  ring

end SeriesPairingSanity

end Aarhus

end
