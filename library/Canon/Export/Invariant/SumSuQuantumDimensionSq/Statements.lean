import Canon.RootSystem.QuantumDimension
import Canon.Verlinde.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Analysis.Real.Sqrt

/-!
# The global dimension of the modular category of `SU(N)` at level `k`
-/

noncomputable section

namespace Export

/-- Let `N ≥ 2`, let `C` be the Cartan datum of `sl_N` and `k` a level. The squares of the quantum
dimensions `d_λ` at `q = exp (π i / (k + N))`, over the dominant integral weights `λ` of level at
most `k`, sum to `S₀₀⁻²`: `S₀₀² = Verlinde.projectorTrace C k 0` is the square of the vacuum entry
of the S-matrix of Kac and Peterson. This is the global dimension of the modular category of
`SU(N)` at level `k`. For `N = 1` that category has the trivial object alone, of dimension `1`, and
the equation is `1 = S₀₀⁻²` with `S₀₀ = N ^ (-1/2)`.

Catalogue: qt-thm-w-export-sum-suquantumdimension-sq
Convention: the notions of root systems are used for `N ≥ 2`; `sl₁ = 0` is no simple Lie algebra, so for `N = 1` the equation is stated for the single weight and the empty product of sines. -/
theorem sum_suQuantumDimension_sq (N k : ℕ) (hN : 1 ≤ N) :
    (∀ C : QuantumGroup.CartanDatum (Fin (N - 1)), 2 ≤ N → C.cartan = CartanMatrix.A (N - 1) →
        (∀ i, C.d i = 1) →
          ∑ x ∈ Verlinde.levelWeights C k, RatFunc.eval (algebraMap ℚ ℂ)
              (Complex.exp (Real.pi * Complex.I / ((k : ℂ) + N))) (C.quantumDimension x) ^ 2 =
            ((Verlinde.projectorTrace C k 0 : ℝ) : ℂ)⁻¹) ∧
      (N = 1 → (1 : ℝ) = ((Real.sqrt N)⁻¹)⁻¹ ^ 2) := by
  sorry

end Export
