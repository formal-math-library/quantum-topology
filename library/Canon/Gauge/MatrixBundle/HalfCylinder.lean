/-
Connections on the pull-back of a bundle over a three-manifold to its half cylinder: gauge
equivalence, anti-self-duality, energy and exponential convergence at infinity.
-/
import Canon.Gauge.MatrixBundle
import Canon.Manifold.HodgeStar
import Canon.Riemannian.VolumeMeasure
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Connections on a half cylinder

Let `P` be a bundle over an oriented Riemannian three-manifold `Y`.  A connection on its pull-back
to `Y × [0, ∞)` is, in each local trivialisation, `a t + φ t dt`: a connection `a t` on `P` for
each time and a function `φ t` with values in the Lie algebra.  Its curvature has the electric
part `F(∂t, ·) = ∂a/∂t - d_a φ` and the magnetic part `F_{a t}`.

## Main definitions

* `Gauge.MatrixBundle.HalfCylinderConnection P`: connections on the pull-back to the half cylinder.
* `Gauge.MatrixBundle.HalfCylinderConnection.GaugeEquivalent`: gauge equivalence.
* `Gauge.MatrixBundle.HalfCylinderConnection.IsAntiSelfDual`: anti-self-duality.
* `Gauge.MatrixBundle.HalfCylinderConnection.energy`: the integral of `|F|²`.
* `Gauge.MatrixBundle.HalfCylinderConnection.ConvergesExponentially`: exponential convergence,
  with all derivatives, to a connection on `P`.
-/

open Set MeasureTheory Bundle Module
open scoped Manifold ContDiff ENNReal Matrix.Norms.L2Operator

noncomputable section

universe w

namespace Gauge.MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A connection on the pull-back of the bundle `P` over `Y` to `Y × [0, ∞)`: in the trivialisation
over the `i`-th member of the cover it is `a + φ dt`, where `a` is the local form of the connection
`spatial t` on `P` and `φ` is `temporal i t`, both smooth in time and space up to time `0`; on
overlaps `φ j = g j i * φ i * g i j`, the transition functions being independent of time.

See more: standard textbooks
Convention: time is a real number and only times `t ≥ 0` are used; smoothness up to `t = 0` is smoothness within the closed half line `t ≥ 0`. -/
structure HalfCylinderConnection (P : MatrixBundle.{w} (𝓡 3) M G) where
  /-- The connection on the slice at each time. -/
  spatial : ℝ → P.Connection
  /-- The coefficient of `dt` in each trivialisation. -/
  temporal : P.ι → ℝ → M → 𝔸
  /-- The connections on the slices depend smoothly on time and space together. -/
  smoothOn_spatial : ∀ i x₀, ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Manifold.formInChartB (𝓡 3) x₀ ((spatial p.1).form i) p.2)
    (Ici 0 ×ˢ P.chartDomain i x₀)
  /-- The coefficient of `dt` is smooth in time and space together. -/
  smoothOn_temporal : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, 𝔸) ∞
    (fun p : ℝ × M => temporal i p.1 p.2) (Ici 0 ×ˢ P.baseSet i)
  /-- The coefficient of `dt` takes its values in the Lie algebra. -/
  temporal_mem_lieAlgebra : ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i, temporal i t x ∈ lieAlgebra G
  /-- The rule of change of the coefficient of `dt` on overlaps. -/
  temporal_compatible : ∀ i j, ∀ t ≥ 0, ∀ x ∈ P.baseSet i ∩ P.baseSet j,
    temporal j t x = P.transition j i x * temporal i t x * P.transition i j x

namespace HalfCylinderConnection

variable {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The electric part `F(∂t, v) = ∂a/∂t v - (dφ v + [a v, φ])` of the curvature in the `i`-th
trivialisation. -/
def electricField (A : HalfCylinderConnection P) (i : P.ι) (t : ℝ) (x : M)
    (v : TangentSpace (𝓡 3) x) : 𝔸 :=
  derivWithin (fun s => (A.spatial s).form i x ![v]) (Ici 0) t -
    (NormedSpace.fromTangentSpace (A.temporal i t x)
        (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal i t) x v) +
      ((A.spatial t).form i x ![v] * A.temporal i t x -
        A.temporal i t x * (A.spatial t).form i x ![v]))

/-- The connection is anti-self-dual, `⋆F = -F` for the product metric on `Y × [0, ∞)`: at every
time `F(∂t, ·) = -⋆F_a` as one-forms on the slice, with the Hodge star of `Y`.

See more: standard textbooks
Convention: the half cylinder is oriented by `dt` followed by the orientation of `Y`; with it `⋆F = -F` is exactly `F(∂t, ·) = -⋆F_a`, so that in temporal gauge `∂a/∂t = -⋆F_a`. -/
def IsAntiSelfDual
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) (A : HalfCylinderConnection P) : Prop :=
  ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i, ∀ v : TangentSpace (𝓡 3) x,
    A.electricField i t x v = -Manifold.hodgeStar g o 1 ((A.spatial t).curvature i) x ![v]

/-- A gauge transformation of the pull-back of `P` to the half cylinder: for each member of the
cover a smooth map `u i` with invertible values in `G`, inverse in `G`, and
`u j = g j i * u i * g i j` on overlaps.

See more: standard textbooks
Convention: only times `t ≥ 0` are used; inverses are `Ring.inverse`, taken only at invertible values. -/
structure GaugeTransformation (P : MatrixBundle.{w} (𝓡 3) M G) where
  /-- The local maps. -/
  toFun : P.ι → ℝ → M → 𝔸
  /-- The local maps are smooth in time and space together. -/
  smoothOn : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, 𝔸) ∞
    (fun p : ℝ × M => toFun i p.1 p.2) (Ici 0 ×ˢ P.baseSet i)
  /-- The values lie in the group. -/
  mem : ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i, toFun i t x ∈ G
  /-- The values are invertible in the algebra. -/
  isUnit : ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i, IsUnit (toFun i t x)
  /-- The inverses of the values lie in the group. -/
  inverse_mem : ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i, Ring.inverse (toFun i t x) ∈ G
  /-- The rule of change on overlaps. -/
  compatible : ∀ i j, ∀ t ≥ 0, ∀ x ∈ P.baseSet i ∩ P.baseSet j,
    toFun j t x = P.transition j i x * toFun i t x * P.transition i j x

/-- The gauge transformation `u` carries `A` to `A'`: `A' = u⁻¹ A u + u⁻¹ du` on the half
cylinder, in every trivialisation. -/
def GaugeTransformation.Carries (u : GaugeTransformation P) (A A' : HalfCylinderConnection P) :
    Prop :=
  ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i,
    (∀ v : TangentSpace (𝓡 3) x,
      (A'.spatial t).form i x ![v] =
        Ring.inverse (u.toFun i t x) * (A.spatial t).form i x ![v] * u.toFun i t x +
          Ring.inverse (u.toFun i t x) * NormedSpace.fromTangentSpace (u.toFun i t x)
            (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (u.toFun i t) x v)) ∧
    A'.temporal i t x = Ring.inverse (u.toFun i t x) * A.temporal i t x * u.toFun i t x +
      Ring.inverse (u.toFun i t x) * derivWithin (fun s => u.toFun i s x) (Ici 0) t

/-- Two connections on the half cylinder are gauge equivalent: a gauge transformation of the
pull-back of `P` carries one to the other.

See more: standard textbooks
Convention: gauge transformations are smooth bundle automorphisms covering the identity of the half cylinder `Y × {t ≥ 0}`, with no condition at infinity; inverses are `Ring.inverse`, taken only at invertible values. -/
def GaugeEquivalent (A A' : HalfCylinderConnection P) : Prop :=
  ∃ u : GaugeTransformation P, u.Carries A A'

/-- The connection `A` on the half cylinder converges exponentially fast, with all derivatives,
to the connection `ρ` on `P` as `t → ∞`: for one `δ > 0`, on every compact piece of every chart
in every trivialisation, each derivative in time and space of `a - ρ` and of `φ` is at most a
constant times `exp (-δ t)`.

See more: standard textbooks
Convention: one rate for all orders of derivatives, constants depending on order and piece; the limit is the pull-back of `ρ`, with zero coefficient of `dt`; norms are those of coordinates, equivalent to any others on a compact piece. -/
def ConvergesExponentially (A : HalfCylinderConnection P) (ρ : P.Connection) : Prop :=
  ∃ δ > (0 : ℝ), ∀ i x₀ (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))),
    IsCompact K → K ⊆ P.chartDomain i x₀ → ∃ C : ℝ, ∀ t ≥ (0 : ℝ), ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          Manifold.formInChartB (𝓡 3) x₀ ((A.spatial p.1).form i) p.2 -
            Manifold.formInChartB (𝓡 3) x₀ (ρ.form i) p.2)
          (Ici 0 ×ˢ P.chartDomain i x₀) (t, z)‖ ≤ C * Real.exp (-δ * t) ∧
      ‖iteratedFDerivWithin ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          A.temporal i p.1 ((extChartAt (𝓡 3) x₀).symm p.2))
          (Ici 0 ×ˢ P.chartDomain i x₀) (t, z)‖ ≤ C * Real.exp (-δ * t)

section Energy

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]
  {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The squared norm `|F|²` of the curvature at a point in the `i`-th trivialisation: the sum of
the squares of the entries of `F(u, v)` over the pairs `u`, `v` of an orthonormal frame
`∂t, e 0, e 1, e 2`, each unordered pair once. -/
def curvatureNormSq
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (A : HalfCylinderConnection P) (i : P.ι) (t : ℝ) (x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)
  (∑ a, ∑ p, ∑ q, ‖A.electricField i t x (e a) p q‖ ^ 2) +
    2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖(A.spatial t).curvature i x ![e a, e b] p q‖ ^ 2

/-- The special unitary and special orthogonal groups consist of unitary matrices. -/
instance : Fact (Matrix.specialUnitaryGroup (Fin N) 𝕜 ≤ Matrix.unitaryGroup (Fin N) 𝕜) :=
  ⟨Matrix.specialUnitaryGroup_le_unitaryGroup⟩

variable [Fact (G ≤ Matrix.unitaryGroup (Fin N) 𝕜)]

/-- The Yang–Mills energy `∫∫ |F|² dvol dt` of a connection on the half cylinder, for a group `G` of
unitary matrices, the product metric and the invariant norm `tr (Xᴴ X)` of matrices, the sum of the
squared absolute values of the entries, which for skew-Hermitian `X` is `-tr X²`.

See more: standard textbooks
Convention: a non-negative real or `∞`, with no factor `1/2` or `1/8π²`; `|X|²` is the sum of the `|Xpq|²` of the entries; the density at a point is the supremum over the trivialisations there, which all agree as `G` consists of unitary matrices. -/
def energy [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (A : HalfCylinderConnection P) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ∫⁻ x, (⨆ i, ⨆ _ : x ∈ P.baseSet i,
    ENNReal.ofReal (A.curvatureNormSq g i t x)) ∂Riemannian.volumeMeasure g

end Energy

end HalfCylinderConnection

end Gauge.MatrixBundle
