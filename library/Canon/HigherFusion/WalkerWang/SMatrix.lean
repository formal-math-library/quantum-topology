/-
The normalized S-matrix of a braided fusion theory.
-/
import Canon.FusionTheory.Braiding
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The normalized S-matrix

For a fusion theory with a braiding, quantum dimensions `d`, spins `θ` and fusion multiplicities
`N`, the normalized S-matrix has the entries `S a b = D⁻¹ ∑ c, N a b c d c θ c / (θ a θ b)`,
where `D` is the positive square root of the sum of the squared dimensions.

## Main definitions

* `HigherFusion.WalkerWang.normalizedSMatrix`: the normalized S-matrix.
-/

namespace HigherFusion.WalkerWang

/-- The normalized S-matrix `S a b = D⁻¹ ∑ c, N a b c d c θ c / (θ a θ b)` of the fusion theory
`T` with braiding `B`, where `D ^ 2 = ∑ s, (d s) ^ 2` and `D > 0`.

See more: egno-tensor-categories p.241 ; egno-tensor-categories p.242 ; kitaev-anyons p.84
Convention: indices as in EGNO (8.48), N a b c of a and b themselves, where Kitaev (223) has the dual of b, so his entry at (a, b) is this at (a, dual b); normalised as Kitaev's and as EGNO's normalised entries s_ab/√(dim C), by the positive root D of the squared dimensions. -/
noncomputable def normalizedSMatrix {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    (B : T.Braiding) (a b : M) : ℂ :=
  ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ)⁻¹ *
    ∑ c, (Fintype.card (T.V a b c) : ℂ) * (T.qdim c : ℂ) * T.topologicalSpin B c /
      (T.topologicalSpin B a * T.topologicalSpin B b)

end HigherFusion.WalkerWang
