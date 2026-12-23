/-
Gromov compactness for pseudoholomorphic discs: the statement.
-/
import Canon.Geometry.Manifold.Symplectic.StableDisc

/-!
# Gromov compactness for discs
-/

open Set Metric Filter JHolomorphic
open scoped Manifold ContDiff Topology

noncomputable section

universe u v

/-- Gromov compactness for discs on a compact Lagrangian: a sequence of discs of bounded energy,
holomorphic for tame structures that converge smoothly, has a subsequence with a Gromov limit
which is stable, or collapsed at a point to which the boundaries shrink; classes and energies
add up, and a limit with at most one non-constant component, that one a disc, is reached in
`C^∞` on the whole disc.

Catalogue: qt-thm-w-step-gromov-compactness-for-discs -/
theorem exists_gromovLimit_disc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y]
    (σ : SymplecticForm 𝓘(ℝ, E) M) (i : Y → M)
    (hi : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i)
    (J : ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : ∀ n, IsAlmostComplexStructure (J n)) (hJt : ∀ n, σ.IsTamed (J n))
    (hJ' : IsAlmostComplexStructure J') (hJt' : σ.IsTamed J')
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop)
    (u : ℕ → ℂ → M) (hu : ∀ n, IsDisc (J n) (range i) (u n))
    (C : ℝ) (hC : ∀ n, σ.area (u n) (closedBall 0 1) ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ T : NodalDisc M,
      T.IsHolomorphic J' (range i) ∧ IsGromovLimit σ (fun n => u (k n)) T ∧
      (T.IsStable ∨ ∃ p ∈ range i, T.IsCollapsed p ∧
        ∀ U ∈ 𝓝 p, ∀ᶠ n in atTop, MapsTo (u (k n)) (sphere 0 1) U) ∧
      (∀ᶠ n in atTop, discClass (range i) (u (k n)) = T.homologyClass (range i)) ∧
      Tendsto (fun n => σ.area (u (k n)) (closedBall 0 1)) atTop (𝓝 (T.energy σ)) ∧
      (∀ a, (∀ α, ¬ T.IsConstant α ↔ α = Sum.inl a) →
        ∃ ψ : ℕ → GL (Fin 2) ℂ, (∀ n, IsDiscAutomorphism (ψ n)) ∧
          Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
            (fun n (z : ℂ) => u (k n) ((ψ n • (z : OnePoint ℂ)).elim 0 id)) (T.disc a) atTop
            (closedBall 0 1)) ∧
      ((∀ α, T.IsConstant α) → ∃ p : M, Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
        (fun n => u (k n)) (fun _ => p) atTop (closedBall 0 1)) := sorry
