/-
The special linear groups are connected.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.RingTheory.HopfAlgebra.SpecialLinearConnected

/-!
# Functions on the special linear groups

The functions on `SL_n` form a domain, and the group is connected.

## Main results

* `ComplexAlgebraicGroup.isDomain_functions_specialLinear`: the functions form a domain.
* `ComplexAlgebraicGroup.connectedSpace_specialLinear`: the group is connected.
-/

noncomputable section

open HopfAlgebra

namespace ComplexAlgebraicGroup

/-- The functions on `SL_n` form a domain. -/
theorem isDomain_functions_specialLinear (n : ℕ) : IsDomain (specialLinear (n + 1)).functions :=
  SpecialLinearFunctions.isDomain ℂ n

/-- The group `SL_n` is connected. -/
theorem connectedSpace_specialLinear (n : ℕ) :
    ConnectedSpace (PrimeSpectrum (specialLinear (n + 1)).functions) :=
  SpecialLinearFunctions.connectedSpace ℂ n

end ComplexAlgebraicGroup

end
