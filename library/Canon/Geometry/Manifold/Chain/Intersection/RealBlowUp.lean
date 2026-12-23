import Canon.Geometry.Manifold.NormalSphereBundle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Orientation

open Set Filter
open scoped Manifold ContDiff Topology Bundle

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

section BlowUp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G] (K : ModelWithCorners ℝ F G)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]

/-- A *real blow-up* `Bℓ(X, Σ)` of a manifold `X` along a submanifold `Σ`, which is given by its
inclusion `ι : Y → X`: the manifold in which `Σ` is replaced by its normal sphere bundle. It is a
manifold `B` with a smooth map `π : B → X` such that:

* `π` restricts to a diffeomorphism of `π⁻¹(X − Σ)` onto `X − Σ`;
* the boundary of `B` consists of `π⁻¹(Σ)` and, if `X` has a boundary, of its preimage;
* `π⁻¹(Σ)` is identified, over `Σ`, with the normal sphere bundle of `Σ`, the rays of the spaces
  `T_{ι p}X / dι_p(T_p Y)`; at `b` with ray `r` the derivative of `π` takes the inward vectors,
  modulo `TΣ`, into `r ∪ {0}`, and not all of them to `0`;
* the identification is smooth: around every point of `π⁻¹(Σ)` there are coordinates `(y, t, u)`
  of `B`, with `y` in `Σ`, `t ≥ 0` and `u` in a unit sphere, in which `π` is the map
  `(y, t, u) ↦ Φ (y, t u)` of polar coordinates, for coordinates `Φ` of `X` around `Σ` in which
  `Σ` is the zero section. So `π⁻¹(Σ)` is given by `t = 0`, and `(y, u)` are coordinates of the
  normal sphere bundle.

The last condition makes the blow-up unique up to diffeomorphism over `X`. `X`, `Σ` and `B` may
have boundary and corners; then `Φ` says that `Σ` meets the boundary of `X` transversally, in its
own boundary.

See more: standard textbooks
See more: watanabe-smale-conjecture-disproof p.6 -/
structure RealBlowUp [IsManifold K ∞ Y] (ι : Y → X) where
  /-- The blown-up manifold `B`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H' carrier]
  [isManifold : IsManifold I' ∞ carrier]
  /-- The blow-down map `π : B → X`. -/
  blowDown : carrier → X
  contMDiff_blowDown : ContMDiff I' I ∞ blowDown
  bijOn_blowDown : BijOn blowDown (blowDown ⁻¹' (range ι)ᶜ) (range ι)ᶜ
  isLocalDiffeomorphAt : ∀ b, blowDown b ∉ range ι → IsLocalDiffeomorphAt I' I ∞ blowDown b
  /-- `Σ` is a submanifold of `X`. -/
  isSmoothEmbedding : IsSmoothEmbedding K I ∞ ι
  boundary_eq : I'.boundary carrier = blowDown ⁻¹' (range ι ∪ I.boundary X)
  /-- The identification of `π⁻¹(Σ)` with the normal sphere bundle. -/
  sphereEquiv : blowDown ⁻¹' range ι ≃ₜ ComplementaryLemmas.NormalSphereBundle I K ι
  blowDown_eq : ∀ b : blowDown ⁻¹' range ι, blowDown b.1 = ι (sphereEquiv b).1
  mfderiv_inward : ∀ b : blowDown ⁻¹' range ι,
    let q := ((quotientNormalBundle K I ι).1 (sphereEquiv b).1).mkQ
    let inward := fun v : E' ↦ ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I' b.1 b.1 + t • v ∈ range I'
    (∀ v, inward v → SameRay ℝ (q (mfderiv I' I blowDown b.1 v : E)) (sphereEquiv b).2.someVector)
      ∧ ∃ v, inward v ∧ q (mfderiv I' I blowDown b.1 v : E) ≠ 0
  /-- Around each point over `Σ`, the blow-down map is given by polar coordinates around `Σ`: the
  coordinates `θ` of `B` and `Φ` of `X` turn it into `(y, t, u) ↦ (y, t u)`. -/
  exists_polarCoordinates : ∀ b : blowDown ⁻¹' range ι, ∃ (n : ℕ)
    (Φ : Y × EuclideanSpace ℝ (Fin (n + 1)) → X)
    (θ : carrier → Y × EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
    IsLocalDiffeomorphAt (K.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) I ∞ Φ
      ((sphereEquiv b).1, 0) ∧
    (∀ᶠ y in 𝓝 (sphereEquiv b).1, Φ (y, 0) = ι y) ∧
    IsLocalDiffeomorphAt I' (K.prod ((𝓡∂ 1).prod (𝓡 n))) ∞ θ b.1 ∧
    (θ b.1).1 = (sphereEquiv b).1 ∧ (θ b.1).2.1 = 0 ∧
    ∀ᶠ c in 𝓝 b.1, blowDown c = Φ ((θ c).1, (θ c).2.1.1 0 • (θ c).2.2.1)

variable {I I' K} [IsManifold K ∞ Y] {ι : Y → X}

instance (B : RealBlowUp I I' K ι) : TopologicalSpace B.carrier := B.topologicalSpace

instance (B : RealBlowUp I I' K ι) : ChartedSpace H' B.carrier := B.chartedSpace

instance (B : RealBlowUp I I' K ι) : IsManifold I' ∞ B.carrier := B.isManifold

end BlowUp

end Manifold
