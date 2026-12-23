import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Weight lattice and dominant weights of a family of simple coroots

For a complex vector space `h`, in the source the Cartan subalgebra of a symmetrizable
Kac–Moody algebra or of a connected reductive group, and the family of its simple coroots, the
weights are the linear forms on `h` that take integer values on the simple coroots, and the
dominant weights are the weights whose values there are not negative.

## Main definitions

* `KacMoody.weightLattice coroot`: the weight lattice `P`.
* `KacMoody.dominantWeights coroot`: the set `P⁺⁺` of dominant weights.
-/

namespace KacMoody

variable {ι h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The weight lattice `P` of a family `coroot` of simple coroots in a complex vector space `h`:
the linear forms on `h` whose value on every simple coroot is an integer. -/
def weightLattice (coroot : ι → h) : Set (Module.Dual ℂ h) :=
  {lam | ∀ i, ∃ n : ℤ, lam (coroot i) = n}

/-- The dominant weights `P⁺⁺` of a family `coroot` of simple coroots `α_i^∨` in a complex
vector space `h`: the weights `λ`, that is the linear forms on `h` with integer values on all
simple coroots, for which each of these integers `⟨λ, α_i^∨⟩` is at least `0`.

See more: lusztig-asterisque-101-q-analog p.3
See more: berenstein-zelevinsky-quantum-cluster p.32
See more: lusztig-asterisque-101-q-analog p.3
See more: berenstein-zelevinsky-quantum-cluster p.32
Convention: the simple coroots may be any family of vectors of a complex vector space; for a weight the pairing with a simple coroot is an integer, and it is compared with `0` through its real part. -/
def dominantWeights (coroot : ι → h) : Set (Module.Dual ℂ h) :=
  {lam | lam ∈ weightLattice coroot ∧ ∀ i, 0 ≤ (lam (coroot i)).re}

end KacMoody
