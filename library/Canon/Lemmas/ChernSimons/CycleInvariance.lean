/-
The cochain of universal data on a closed three-manifold.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Gauge.CylinderValue
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.FundamentalCycleGenerates
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# The cochain on a closed three-manifold

Pulled back by a classifying map of a connection over a closed oriented three-manifold, the
cochain of universal data has, modulo the integers, one value on all fundamental cycles and for
all classifying maps: two such maps are joined by a family that kills the form, and two cycles
differ by a boundary.

## Main results

* `ChernSimons.UniversalData.coe_cochain_pushChain_eq`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 3) I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The value of the cochain on a closed three-manifold with a connection depends neither on the
classifying map nor on the fundamental cycle, modulo the integers. -/
theorem coe_cochain_pushChain_eq (hA : P.IsConnection I IP hP A)
    {o : Orientation (𝓡 3) X} {F₀ F₁ : P.E → D.bundle.E}
    (hF₀ : F₀ ∈ PrincipalBundle.connectionMaps D.connection A)
    (hF₁ : F₁ ∈ PrincipalBundle.connectionMaps D.connection A) {f₀ f₁ : X → D.B}
    (hf₀ : ContMDiff (𝓡 3) D.IB ∞ f₀) (hf₁ : ContMDiff (𝓡 3) D.IB ∞ f₁)
    (h₀ : ∀ p, f₀ (P.proj p) = D.bundle.proj (F₀ p))
    (h₁ : ∀ p, f₁ (P.proj p) = D.bundle.proj (F₁ p))
    (x₀ x₁ : SmoothFundamentalCycle o 3) :
    (D.cochain (pushChain hf₀ 3 x₀.chain) : AddCircle (1 : ℝ)) =
      D.cochain (pushChain hf₁ 3 x₁.chain) := by
  cases isEmpty_or_nonempty X with
  | inl => simp [smoothChain_eq_zero x₀.chain, smoothChain_eq_zero x₁.chain]
  | inr =>
    have : SecondCountableTopology X :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
    obtain ⟨K, hK, hK0, hK1⟩ := D.exists_homotopy (𝓡 3) (show Module.finrank ℝ _ ≤ 3 by simp) IP P
      hP A hA F₀ hF₀ F₁ hF₁
    obtain ⟨k, hk, hkK, hΩk⟩ := PrincipalBundle.PullsBackToProd.exists_base
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) < 4 by simp) D.isSmooth hP D.isConnection
      D.pullback_chernWeilForm hK
    have e0 : ∀ p, k (0, p) = f₀ p := fun p => by
      obtain ⟨q, rfl⟩ := P.surjective_proj p
      rw [hkK, hK0, h₀]
    have e1 : ∀ p, k (1, p) = f₁ p := fun p => by
      obtain ⟨q, rfl⟩ := P.surjective_proj p
      rw [hkK, hK1, h₁]
    have hint : ∀ C : SmoothSimplex D.IB D.B 4 →₀ ℤ,
        (D.cochain (chainBoundary 3 C) : AddCircle (1 : ℝ)) =
          chainIntegral D.IB D.chernWeilForm C := fun C => by
      rw [D.cochain_boundary, AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨D.cocycle.1 C, by simp⟩
    have hcyl : (D.cochain (pushChain hf₀ 3 x₀.chain) : AddCircle (1 : ℝ)) =
        D.cochain (pushChain hf₁ 3 x₀.chain) := by
      have h := congrArg (fun C => (D.cochain C : AddCircle (1 : ℝ)))
        (chainBoundary_pushChain_crossOne_three hk x₀.chain)
      rw [x₀.chainBoundary_eq_zero] at h
      simp only [map_zero, add_zero, map_sub, AddCircle.coe_sub] at h
      rw [hint, chainIntegral_pushChain, hΩk, chainIntegral_zero, AddCircle.coe_zero,
        pushChain_congr _ hf₁ e1 3, pushChain_congr _ hf₀ e0 3, eq_comm, sub_eq_zero] at h
      exact h.symm
    rw [hcyl]
    have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 3) (M := X)
    obtain ⟨w, hw⟩ := x₁.isFundamentalCycle.exists_boundary_eq_sub x₀.isFundamentalCycle
    obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
      (hw.trans (map_sub (toSingularChain 3) _ _).symm)
    have hzero : (D.cochain (pushChain hf₁ 3 (chainBoundary 3 v)) : AddCircle (1 : ℝ)) = 0 := by
      rw [← chainBoundary_pushChain hf₁ 3 v, hint,
        chainIntegral_pushChain_eq_zero hf₁ (show Module.finrank ℝ _ < 4 by simp),
        AddCircle.coe_zero]
    rw [hv, map_sub, map_sub, AddCircle.coe_sub, sub_eq_zero] at hzero
    exact hzero

end ChernSimons.UniversalData
