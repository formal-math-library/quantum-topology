/-
Inversion of continuous endomorphisms of a complete normed space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inversion of continuous endomorphisms

Inversion in the ring `V →L[𝕜] V` is smooth and continuous at every unit.  Here this is stated
with the norm of the space of continuous linear maps; the general lemmas for normed algebras find
that norm through the algebra, and comparing the two ways is dear for a concrete space `V`.

## Main results

* `Units.contDiffAt_ringInverse`: smoothness.
* `Units.continuousAt_ringInverse`: continuity.
-/

namespace Units

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [CompleteSpace V]

/-- Inversion is smooth at every invertible endomorphism. -/
theorem contDiffAt_ringInverse {n : WithTop ℕ∞} (u : (V →L[𝕜] V)ˣ) :
    ContDiffAt 𝕜 n Ring.inverse (u : V →L[𝕜] V) :=
  _root_.contDiffAt_ringInverse 𝕜 u

/-- Inversion is continuous at every invertible endomorphism. -/
theorem continuousAt_ringInverse (u : (V →L[𝕜] V)ˣ) :
    ContinuousAt Ring.inverse (u : V →L[𝕜] V) :=
  NormedRing.inverse_continuousAt u

end Units
