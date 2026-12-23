import Canon.RingTheory.FormalGroup.CovariantBialgebra
import Mathlib.Algebra.Polynomial.HasseDeriv

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.CovariantBialgebra

open Polynomial

/-- The Hasse derivatives `∂ₙ = (n!)⁻¹ dⁿ/dXⁿ` on `ℤ[X]`, a divided power sequence over `ℤ`:
`∂₀ = id` and the Leibniz rule `∂ₙ(fg) = Σ_{i+j=n} ∂ᵢf ∂ⱼg`.
See more: Hazewinkel, Formal Groups and Applications, (36.3.4), Divided power sequences. -/
def hasseDividedPowerSequence : DividedPowerSequence ℤ ℤ[X] where
  toFun := hasseDeriv
  toFun_zero := hasseDeriv_zero
  map_mul k f g := hasseDeriv_mul k f g

/-- Non-degeneracy: `∂₁ X = 1`, so the sequence is not concentrated in degree `0`. -/
theorem hasseDividedPowerSequence_one_X : hasseDividedPowerSequence.toFun 1 X = 1 := by
  simp [hasseDividedPowerSequence, hasseDeriv_one]

end HT.Witnesses.RingTheory.FormalGroup.CovariantBialgebra

