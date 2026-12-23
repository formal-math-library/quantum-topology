/-
The L² product of smooth sections of Hermitian bundles, and formal adjoints.
-/
import Canon.Geometry.Manifold.DifferentialOperator
import Canon.Riemannian.VolumeMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Formal adjoints

* `Manifold.IsSmoothHermitianBundle I 𝕜 F V`: the inner products of the fibres of `V` depend
  smoothly on the point.
* `Manifold.sectionInner g s t`: the `L²` product `∫ ⟪s, t⟫` for the Riemannian measure of `g`.
* `Manifold.IsFormalAdjoint g D D'`: `⟪D s, t⟫ = ⟪s, D' t⟫` for all smooth sections.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

section Hermitian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (𝕜 : Type*) [RCLike 𝕜]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The inner products of the fibres of `V` form a smooth metric, Hermitian for `𝕜 = ℂ` and
Euclidean for `𝕜 = ℝ`: the inner product of two smooth sections is a smooth function.

See more: standard textbooks
Convention: a condition on the metric alone, as Mathlib's `IsContMDiffRiemannianBundle` is; the smoothness of the bundle itself is a separate hypothesis, `ContMDiffVectorBundle`. -/
class IsSmoothHermitianBundle : Prop where
  /-- The inner product of two smooth sections is smooth. -/
  contMDiff_inner : ∀ s t : contMDiffSections I 𝕜 F V,
    ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun x => ⟪s.1 x, t.1 x⟫_𝕜

end Hermitian

section L2

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The `L²` product of two smooth sections of `V` on the closed Riemannian manifold `(M, g)`:
the integral of their pointwise inner product, which is conjugate linear in the first section,
against the volume measure of `g`.

See more: bohn-intro-sw-3-manifolds p.121
See more: standard textbooks
Convention: conjugate linear in the first argument. -/
def sectionInner [CompactSpace M] [T2Space M] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
    (s t : contMDiffSections (𝓡 n) 𝕜 F V) : 𝕜 :=
  ∫ x, ⟪s.1 x, t.1 x⟫_𝕜 ∂(Riemannian.volumeMeasure g)

variable [CompactSpace M] [T2Space M] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]

/-- `D'` is a formal adjoint of `D` on the closed Riemannian manifold `(M, g)`: the `L²` product
of `D s` with `t` is that of `s` with `D' t`, for all smooth sections `s` of `V` and `t` of `W`.

See more: bohn-intro-sw-3-manifolds p.121
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Nicolaescu, Lectures on the geometry of manifolds, Definition 10.1.24; Schnell, Complex
Manifolds, Definition 12.7; Wikipedia, Differential operator -/
def IsFormalAdjoint (D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W)
    (D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V) : Prop :=
  ∀ s t, sectionInner g (D s) t = sectionInner g s (D' t)

end L2

end Manifold
