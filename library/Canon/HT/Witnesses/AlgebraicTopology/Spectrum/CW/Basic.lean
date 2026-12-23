import Canon.AlgebraicTopology.Spectrum.CW.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.CW.Basic

/-- `ℝ^∞`: the span of the standard basis vectors of `ℓ²(ℕ)`, the universe of the attempt. -/
abbrev rInf : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

end HT.Witnesses.AlgebraicTopology.Spectrum.CW.Basic
