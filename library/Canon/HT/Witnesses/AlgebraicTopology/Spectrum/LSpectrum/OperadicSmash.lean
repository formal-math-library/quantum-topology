import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash

open CoordinateFree

/-- Over `U = ℝ` there is no linear isometry `ℝ² → ℝ`: `ℒ(2)` is empty. -/
theorem isEmpty_lineTwoAry :
    IsEmpty (LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => ℝ) ℝ) := by
  refine ⟨fun g => ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := g.toLinearIsometry.toLinearMap) g.toLinearIsometry.injective
  have h2 : Module.finrank ℝ (PiLp 2 fun _ : Fin 2 => ℝ) = 2 := finrank_euclideanSpace_fin
  rw [h2, Module.finrank_self] at h
  omega

/-- `ℝ^∞`: the span of the `eₙ` in `ℓ²(ℕ)`. -/
abbrev realInfty : Type :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ))

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash
