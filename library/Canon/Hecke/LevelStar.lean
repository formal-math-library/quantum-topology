import Canon.Hecke.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The star structure on the Hecke algebras at a root of unity

For integers `N` and `K` the Hecke algebras are taken at the root of unity `q = e^{2πi/(K+N)}`.
`HeckeAlgebraB.IsLevelStarStructure N K s` says that `s` is the star operation of the Hecke algebra
on `n` strands at this `q` that fixes the idempotent generators `e_i = (q - g_i) / (q + 1)`.
-/

namespace HeckeAlgebraB

/-- The root of unity `q = e^{2πi/(K+N)}`. For `K + N = 0` the value is `1`. -/
noncomputable def IsLevelStarStructure.levelRoot (N K : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (K + N))

/-- `IsLevelStarStructure N K s` says that the map `s` is the star operation on the complex Hecke
algebra `H_n` at the root of unity `q = e^{2πi/(K+N)}` determined by `e_i* = e_i`: it is a
conjugate-linear involutive anti-automorphism that fixes each idempotent generator
`e_i = (q - g_i) / (q + 1)`.  For `K + N ≤ 2`, outside the source's range, nothing is claimed:
there `q` is `1` or `-1`, and for `q = -1` the elements `e_i` are `0`.

Convention: for `K + N = 0`, outside the source's range `N ≥ 2`, `K ≥ 1`, `q` defaults to `1`; `H_n` is `HeckeAlgebraB ℂ (q - 1) q n`, whose `g_i` is the source's `q^((N+1)/(2N)) σ_i`; `e_i` is `HeckeAlgebraB.idem q i`; a predicate on the map, which exists and is unique for `K + N ≥ 3`.

See more: standard textbooks -/
def IsLevelStarStructure (N K : ℕ) {n : ℕ}
    (s : HeckeAlgebraB ℂ (IsLevelStarStructure.levelRoot N K - 1)
        (IsLevelStarStructure.levelRoot N K) n →
      HeckeAlgebraB ℂ (IsLevelStarStructure.levelRoot N K - 1)
        (IsLevelStarStructure.levelRoot N K) n) : Prop :=
  IsStarStructure (IsLevelStarStructure.levelRoot N K) s

end HeckeAlgebraB
