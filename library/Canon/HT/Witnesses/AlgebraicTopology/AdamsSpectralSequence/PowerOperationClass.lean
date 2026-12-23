import Canon.AlgebraicTopology.AdamsSpectralSequence.PowerOperationClass
import Mathlib.Analysis.InnerProductSpace.l2Space

open CategoryTheory CoordinateFree
open scoped lp

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.AdamsSpectralSequence.PowerOperationClass

/-- `ℝ^∞`: the span of the Hilbert basis of `ℓ²(ℕ)` (finitely supported sequences). -/
abbrev rInf : Type :=
  Submodule.span ℝ (Set.range ((default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) : ℕ → ℓ²(ℕ, ℝ)))

/-- `ℝ^∞` is a universe: it has dimension `ℵ₀`. -/
instance isUniverse_rInf : IsUniverse rInf :=
  ⟨by
    have hli := (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).orthonormal.linearIndependent
    exact (rank_span hli).trans ((Cardinal.mk_range_eq _ hli.injective).trans Cardinal.mk_nat)⟩

end HT.Witnesses.AlgebraicTopology.AdamsSpectralSequence.PowerOperationClass
