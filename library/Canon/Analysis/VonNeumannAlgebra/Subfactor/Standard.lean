import Canon.Analysis.VonNeumannAlgebra.Subfactor.PimsnerPopa
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Data.ENNReal.Inv


universe u

open scoped InnerProductSpace ComplexOrder ENNReal

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure StandardSubfactor (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  N : VonNeumannAlgebra H
  M : VonNeumannAlgebra H
  Ω : H
  le : N ≤ M
  isFactor_N : N.IsFactor
  isFactor_M : M.IsFactor
  isTraceVector : M.IsTraceVector Ω
  cyclic : (Submodule.span ℂ ((fun x : H →L[ℂ] H => x Ω) '' (M : Set _))).topologicalClosure = ⊤

namespace StandardSubfactor

variable (S : StandardSubfactor H)

noncomputable def jonesProjection : H →L[ℂ] H :=
  (Submodule.span ℂ ((fun x : H →L[ℂ] H => x S.Ω) '' (S.N : Set _))).topologicalClosure
    |>.starProjection

noncomputable def jonesIndex : ℝ≥0∞ :=
  ⨅ (τ : S.N.commutant.toStarSubalgebra →ₗ[ℂ] ℂ) (_ : S.N.commutant.IsTracialState τ)
    (e : S.N.commutant.toStarSubalgebra) (_ : (e : H →L[ℂ] H) = S.jonesProjection),
    (ENNReal.ofReal (τ e).re)⁻¹

end StandardSubfactor

end VonNeumannAlgebra
