/-
Connections on bundles over oriented Riemannian four-manifolds: anti-self-duality, the density of
the Yang–Mills energy and the second Chern number.
-/
import Canon.Gauge.MatrixBundle.TraceFormSq
import Canon.Manifold.Integral
import Canon.Manifold.SelfDual
import Canon.Riemannian.VolumeMeasure
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Connections over four-manifolds

For a connection on an `SU(N)`-bundle over an oriented Riemannian four-manifold the curvature in
two trivialisations differs by a conjugation, so `|F|² = -tr (F ∧ ⋆F)` and `tr (F ∧ F)` live on
the manifold.  For an anti-self-dual connection the second is the first times the volume form, so
its energy is `8π²` times the second Chern number.

## Main definitions

* `Gauge.MatrixBundle.Connection.IsAntiSelfDual`: `⋆F = -F`.
* `Gauge.MatrixBundle.Connection.curvatureDensity`: the function `|F|²`.
* `Gauge.MatrixBundle.HasSecondChernNumber`: `∫ tr (F ∧ F) = 8π² k`.
-/

open Set Module
open scoped Manifold ContDiff Bundle Matrix.Norms.L2Operator

noncomputable section

universe w

namespace Gauge.MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The connection `A` is **anti-self-dual**: in every trivialisation its curvature satisfies
`⋆F = -F` at each point of the member of the cover.

See more: standard textbooks
Convention: the Hodge star is `Manifold.hodgeStar`, so `dx₀ ∧ dx₁ - dx₂ ∧ dx₃` is anti-self-dual in oriented orthonormal coordinates. -/
def Connection.IsAntiSelfDual {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    {P : MatrixBundle.{w} (𝓡 4) M G}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) (A : P.Connection) : Prop :=
  ∀ i, ∀ x ∈ P.baseSet i, Manifold.hodgeStar g o 2 (A.curvature i) x = -(A.curvature i x)

variable {N : ℕ} {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}

/-- The squared norm `|F|²` of the curvature at a point, the density of the Yang–Mills energy:
over an orthonormal frame, each unordered pair once, the sum of the squared absolute values of
the entries of the curvature.

See more: standard textbooks
Convention: the norm `-tr X²` on skew-Hermitian matrices, with no factor one half or `1/8π²`; written as the supremum over the trivialisations at the point, which all agree, the changes being by unitary matrices. -/
def Connection.curvatureDensity
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (A : P.Connection) (x : M) : ℝ :=
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
  ⨆ i : {i // x ∈ P.baseSet i},
    2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖A.curvature i.1 x ![e a, e b] p q‖ ^ 2

variable (P) in
/-- The integer `k` is the **second Chern number** of the `SU(N)`-bundle `P` over a closed oriented
four-manifold, by Chern–Weil: `∫ tr (F ∧ F) = 8π² k` for the curvature `F` of a connection on
`P`.

See more: standard textbooks
Convention: `c₂ = tr (F ∧ F) / 8π²`, so an anti-self-dual connection has energy `8π² k` with `k ≥ 0`; the integral is the same for every connection of `P`, so asking for one connection is asking for all. -/
def HasSecondChernNumber [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 4) M)
    (k : ℤ) : Prop :=
  ∃ A : P.Connection, Manifold.integral (𝓡 4) o A.traceFormSq = 8 * Real.pi ^ 2 * k

end Gauge.MatrixBundle
