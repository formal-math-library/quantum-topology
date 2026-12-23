import Canon.Hecke.Tower
import Mathlib.Analysis.Complex.Basic

/-!
# Traces on the inductive limit of the tower of complex Hecke algebras

For a complex parameter `q`, the Hecke algebras with quadratic relation `g ^ 2 = (q - 1) g + q`
form a tower `H_0 → H_1 → H_2 → ⋯`, whose inductive limit is `HeckeAlgebraB.Limit ℂ (q - 1) q`.
`HeckeAlgebraB.IsLimitTrace q Tr` says that the linear functional `Tr` on this limit is a trace:
it is normalised and takes the same value on `x * y` and on `y * x`.
-/

namespace HeckeAlgebraB

/-- A complex-linear functional `Tr` on the inductive limit `H∞` of the tower
`H_1 ⊂ H_2 ⊂ H_3 ⊂ ⋯` of complex Hecke algebras with parameter `q` is a trace on `H∞` when
`Tr 1 = 1` and `Tr (x * y) = Tr (y * x)` for all `x` and `y` of `H∞`.  Here `H∞` is the direct
limit of the algebras `H_n` along the maps `H_m → H_n`, `m ≤ n`, that send each generator to the
generator with the same index; it is a unital complex algebra.

Convention: `H_n` is presented by the generators `g_i = v q^(1/2) σ_i`, for which the relation `v σ_i - v⁻¹ σ_i⁻¹ = q^(1/2) - q^(-1/2)` of the quotient of the group algebra of the braid group reads `g_i ^ 2 = (q - 1) g_i + q`; this does not involve `v` or the square root, so these are no arguments; generators are numbered from 0 and the tower starts at zero strands, where the algebra is the ground field, as on one strand; `q = 0` and `q = -1` are allowed.

See more: andersen-ueno-rt-from-cft p.15
See more: andersen-ueno-rt-from-cft p.15 -/
def IsLimitTrace (q : ℂ) (Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) : Prop :=
  Tr 1 = 1 ∧ ∀ x y : Limit ℂ (q - 1) q, Tr (x * y) = Tr (y * x)

end HeckeAlgebraB
