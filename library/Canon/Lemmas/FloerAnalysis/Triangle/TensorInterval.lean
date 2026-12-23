/-
The interval complex, for tests of maps on tensor products of complexes.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic

/-!
# The interval complex

Two generators over the field with two elements, the first with the second as its boundary, and
levels on them.

## Main definitions

* `FloerAnalysis.TensorInterval.interval`, `gens`, `dropLevel`.
-/

noncomputable section

namespace FloerAnalysis

namespace TensorInterval

/-- The interval complex: the generator `0` has boundary `1`. -/
def interval : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun i => if i = 0 then Finsupp.single 1 1 else 0

/-- The basis of generators of the interval. -/
def gens : Module.Basis (Fin 2) (ZMod 2) (Fin 2 →₀ ZMod 2) := Finsupp.basisSingleOne

/-- The values of the interval differential. -/
theorem interval_apply : interval (gens 0) = gens 1 ∧ interval (gens 1) = 0 := by
  simp [interval, gens]

/-- The coefficient of `1` in a boundary is that of `0` in the chain. -/
theorem interval_apply_one (v : Fin 2 →₀ ZMod 2) : interval v 1 = v 0 := by
  simp [interval, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

/-- Levels on the interval that drop along its differential. -/
def dropLevel (i : Fin 2) : ℚ := if i = 0 then 1 else 0

/-- The projection to the generator `0`. -/
def projection : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun i => if i = 0 then gens 0 else 0

/-- The map that sends `1` back to `0`. -/
def contraction : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun i => if i = 1 then gens 0 else 0

end TensorInterval

end FloerAnalysis
