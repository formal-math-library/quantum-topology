import Canon.Hecke.MarkovTrace
import Mathlib.Analysis.Complex.Basic

/-!
# Markov traces on the tower of complex Hecke algebras

For a complex parameter `q`, `Hecke.IsComplexMarkovTrace q Tr` says that the linear
functional `Tr` on the inductive limit of the tower of complex Hecke algebras with quadratic
relation `g ^ 2 = (q - 1) g + q` is a Markov trace.  It is `HeckeAlgebraB.IsMarkovTrace` over the
complex numbers, the setting of a complex parameter with a chosen root.
-/

namespace Hecke

/-- A complex-linear functional `Tr` on the inductive limit `H∞` of the tower of complex Hecke
algebras with parameter `q` is a Markov trace when `Tr 1 = 1`, `Tr (x * y) = Tr (y * x)` for all
`x` and `y` of `H∞`, and some complex `η` has `Tr (x * e_n) = η * Tr x` for every `n ≥ 1` and
every `x` from the algebra `H_n` on `n` strands, where `e_n = (q - g_n) / (q + 1)` is the
idempotent of the last generator of `H_{n+1}`.

Convention: `q = 0` and `q = -1` are allowed, outside the source's domain; at `q = -1` division by `q + 1 = 0` makes every `e_i` zero, so every normalised trace is Markov with `η = 0`. `H_n` has generators `g_i = q^((N+1)/(2N)) σ_i`, numbered from 0, `g_i ^ 2 = (q - 1) g_i + q`; the tower starts at 0 strands.

See more: andersen-ueno-rt-from-cft p.15
See more: andersen-ueno-rt-from-cft p.15 -/
def IsComplexMarkovTrace (q : ℂ) (Tr : HeckeAlgebraB.Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) : Prop :=
  HeckeAlgebraB.IsMarkovTrace q Tr

end Hecke
