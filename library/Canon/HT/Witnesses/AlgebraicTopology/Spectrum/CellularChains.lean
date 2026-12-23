import Canon.AlgebraicTopology.Spectrum.CellularChains
import Mathlib.Analysis.InnerProductSpace.l2Space

open CoordinateFree

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.CellularChains

/-- `ℝ^∞`: the span of the standard basis vectors of `ℓ²(ℕ)`, the universe of the attempt. -/
abbrev rInf : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The line `ℝe₀ ⊆ ℝ^∞`, a member of `IndexingSet.univ`, at which `S⁻¹ = Σ^∞_{ℝe₀} S⁰` would
be desuspended. -/
def lineU : (IndexingSet.univ : IndexingSet rInf) :=
  ⟨Submodule.span ℝ {⟨lp.single 2 0 1, Submodule.subset_span ⟨0, rfl⟩⟩},
    FiniteDimensional.span_singleton ℝ _⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.CellularChains
