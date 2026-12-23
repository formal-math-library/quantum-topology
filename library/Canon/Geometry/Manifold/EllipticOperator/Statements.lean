/-
Elliptic operators on closed manifolds: Fredholm property, regularity and the index.
-/
import Canon.Geometry.Manifold.DifferentialOperator.SobolevSection
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.UnitInterval

/-!
# Elliptic operators on closed manifolds
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]

/-- **Elliptic operators on closed manifolds.** An elliptic differential operator `D` of order
`m ≥ 1` with smooth coefficients between smooth Hermitian (or, over the reals, Euclidean) vector
bundles over a closed Riemannian manifold has a formal adjoint `D'`, a differential operator of
order `m`, and for every `k` it extends to a Fredholm operator `Hᵏ⁺ᵐ → Hᵏ`. The kernel of the
extension is the image of the smooth sections killed by `D`, which inject into `Hᵏ⁺ᵐ`, so that
it does not depend on `k`; its image is the set of elements of `Hᵏ` that are `L²`-orthogonal to
the kernel of `D'`; and its index equals that of the extension `Hˡ⁺ᵐ → Hˡ`, for every `l`, of
every operator whose symbol is joined to that of `D` by a continuous family of elliptic symbols
of degree `m`.

Catalogue: qt-thm-w-step-elliptic-operators-on-closed-manifolds -/
theorem exists_isFredholm_extension_of_isEllipticOperator
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {m : ℕ} (hm : 1 ≤ m)
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsEllipticOperator m D) :
    ∃ D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V,
      IsDifferentialOperator m D' ∧ IsFormalAdjoint g D D' ∧
      ∀ k : ℕ, ∃ Dk : sobolevSections g 𝕜 F V (k + m) →L[𝕜] sobolevSections g 𝕜 F' W k,
        (∀ s, Dk (toSobolevSections g (k + m) s) = toSobolevSections g k (D s)) ∧
        Dk.IsFredholm ∧
        Function.Injective (toSobolevSections (V := V) (F := F) (𝕜 := 𝕜) g (k + m)) ∧
        LinearMap.ker Dk.toLinearMap = (LinearMap.ker D).map (toSobolevSections g (k + m)) ∧
        Set.range Dk = {u | ∀ t ∈ LinearMap.ker D', sobolevPairing g k t u = 0} ∧
        ∀ (D₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W)
          (σ : unitInterval → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)),
          IsDifferentialOperator m D₁ →
          IsContinuousSymbolFamily (F := F) (F' := F') m σ →
          (∀ t, IsEllipticSymbol (σ t)) → IsPrincipalSymbol m D (σ 0) →
          IsPrincipalSymbol m D₁ (σ 1) →
          ∀ (l : ℕ) (D₁l : sobolevSections g 𝕜 F V (l + m) →L[𝕜] sobolevSections g 𝕜 F' W l),
            (∀ s, D₁l (toSobolevSections g (l + m) s) = toSobolevSections g l (D₁ s)) →
            Dk.toLinearMap.index = D₁l.toLinearMap.index := sorry

end Manifold
