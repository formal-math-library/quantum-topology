/-
Differential forms that represent an integral cohomology class relative to the boundary.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# Differential forms representing a class relative to the boundary

Let `M` be a smooth manifold with boundary `∂M`.  By de Rham's theorem a differential form is
compared with a class in the singular cohomology `H^q(M, ∂M; ℤ)` by integration over the smooth
singular chains of `M` with boundary in `∂M`.

## Main definitions

* `ComparisonTheorems.FramingNumber.RepresentsClass I η c`: the form `η` represents the class `c` of
  `H^q(M, ∂M; ℤ)`.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

namespace ComparisonTheorems.FramingNumber

/-- The differential form `η` of degree `q` on the manifold `M` with boundary **represents** the
class `c` in `H^q(M, ∂M; ℤ)`: it is smooth, and its integral over every smooth singular chain of `M`
with boundary in `∂M` is the value of `c` on this relative cycle.

See more: standard textbooks
Convention: by periods, so that `η` fixes `c` up to torsion; that `η` is closed and vanishes on the vectors tangent to `∂M` follows. -/
def RepresentsClass {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {q : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (c : relativeCohomology ℤ M ℤ (I.boundary M) q) : Prop :=
  Manifold.IsSmoothForm I η ∧ ∀ (z : Manifold.SmoothSimplex I M q →₀ ℤ)
    (hz : singularChainBoundary M q (Manifold.toSingularChain q z) ∈
      singularChainsIn M (I.boundary M) (q - 1)),
    Manifold.chainIntegral I η z =
      relativeCohomology.evalChain ℤ ℤ (Manifold.toSingularChain q z) hz c

end ComparisonTheorems.FramingNumber
