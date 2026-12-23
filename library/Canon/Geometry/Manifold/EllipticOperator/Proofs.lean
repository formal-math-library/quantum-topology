/-
Elliptic operators on closed manifolds: the proof.
-/
import Canon.Geometry.Manifold.EllipticOperator.Statements
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.EllipticGlobal.ExtensionIndex

/-!
# Elliptic operators on closed manifolds: proof

In a finite atlas adapted to the operator and to its formal adjoint, estimates on the torus give
the elliptic estimate and regularity, and compactness of the inclusions of Sobolev spaces gives a
finite-dimensional kernel and a closed range. The index of the extensions is the difference of
the dimensions of two spaces of smooth sections, so it is the same in every order, and in order
zero it is constant along continuous families of elliptic symbols.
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

/-- Elliptic operators on closed manifolds, proved.

Route: Lawson–Michelsohn III.5. The formal adjoint is glued from the adjoints in charts and has
the adjoint symbol (`Manifold.IsEllipticOperator.exists_isFormalAdjoint`). The elliptic estimate
is `EllipticPatch.Atlas.IsAdapted.exists_estimate`, regularity is
`EllipticPatch.Atlas.IsAdapted.exists_seq_of_weak`, and Rellich compactness enters through
`EllipticPatch.Atlas.IsAdapted.exists_cauchy_preimage` and
`EllipticPatch.Atlas.IsAdapted.finiteDimensional_ker`; they give
`Manifold.IsEllipticOperator.sobolevExtension_properties`. Invariance of the index is
`Manifold.index_sobolevExtension_eq_of_symbolFamily`, carried to all orders by
`Manifold.IsEllipticOperator.index_sobolevExtension_eq`. Departures: no parametrix or calculus of
pseudodifferential operators is used, coefficients being frozen in small patches carried to the
torus, where the norms are sums over Fourier coefficients; and a family of symbols is not lifted
to a continuous family of pseudodifferential operators: symbols with smooth coefficients are
dense in an atlas, and the index is constant on segments of elliptic differential operators. -/
theorem exists_isFredholm_extension_of_isEllipticOperator_proved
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
            Dk.toLinearMap.index = D₁l.toLinearMap.index := by
  refine Exists.elim (hD.exists_isFormalAdjoint (g := g)) fun D' hD' =>
    ⟨D', hD'.1.1, hD'.2, fun k => ?_⟩
  have hP := hD.sobolevExtension_properties hm hD'.2 k
  refine ⟨sobolevExtension g k hD.1, sobolevExtension_toSobolevSections g k hD.1, hP.1,
    toSobolevSections_injective g (k + m), hP.2.1, ?_,
    fun D₁ σ hD₁ hσ hell hσ₀ hσ₁ l D₁l hl => ?_⟩
  · ext u
    exact (SetLike.ext_iff.1 hP.2.2.1 u).trans (mem_sobolevAnnihilator g)
  rw [eq_sobolevExtension g hD₁ hl]
  exact hD.index_sobolevExtension_eq g hm hD₁ hσ hell hσ₀ hσ₁ k l

end Manifold
