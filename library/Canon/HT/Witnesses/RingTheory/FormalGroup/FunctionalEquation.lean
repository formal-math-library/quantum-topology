import Canon.RingTheory.FormalGroup.FunctionalEquation
import Canon.RingTheory.FormalGroup.FunctionalEquation.Sanity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.FunctionalEquation

open SkewPowerSeries

/-- The Frobenius lift of the inert prime `3` on `ℤ[i]`: complex conjugation. -/
abbrev frob : GaussianInt →+* GaussianInt := starRingEnd GaussianInt

/-- Honda's `u(T) = 3 - T` in the twisted power series ring `ℤ[i]_σ[[T]]`, `σ` the Frobenius
lift (complex conjugation) for the inert prime `3`.
See more: Hazewinkel, Formal groups and applications, I.1.2. -/
def threeSubT : SkewPowerSeries frob :=
  ⟨fun n => if n = 0 then 3 else if n = 1 then -1 else 0⟩

/-- The twist is genuine: `T i = -i T` in `ℤ[i]_σ[[T]]`, and `T i ≠ i T`. -/
theorem T_mul_C_I : (T : SkewPowerSeries frob) * C ⟨0, 1⟩ = C ⟨0, -1⟩ * T ∧
    (T : SkewPowerSeries frob) * C ⟨0, 1⟩ ≠ C ⟨0, 1⟩ * T := by
  have h : (T : SkewPowerSeries frob) * C ⟨0, 1⟩ = C ⟨0, -1⟩ * T := by
    rw [FormalGroup.FunctionalEquationSanity.T_mul_C]; rfl
  refine ⟨h, fun h' => ?_⟩
  have := congrArg (fun f : SkewPowerSeries frob => f.coeff 1) (h.symm.trans h')
  simp [FormalGroup.FunctionalEquationSanity.coeff_mul, Finset.Nat.antidiagonal_succ, T, C,
    -RingHom.coe_pow] at this

end HT.Witnesses.RingTheory.FormalGroup.FunctionalEquation
