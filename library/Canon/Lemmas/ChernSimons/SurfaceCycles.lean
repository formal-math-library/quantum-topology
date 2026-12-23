/-
Smooth fundamental cycles of closed oriented surfaces.
-/
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# Smooth fundamental cycles of surfaces

A closed oriented surface has smooth fundamental cycles, two of them differ by a smooth boundary,
smooth three-cycles bound, and orientation-preserving diffeomorphisms carry smooth fundamental
cycles to smooth fundamental cycles.

## Main results

* `Manifold.SmoothFundamentalCycle.nonempty_surface`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_sub`
* `Manifold.exists_chainBoundary_eq_surface`
* `Manifold.SmoothFundamentalCycle.exists_push`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N]

/-- Different smooth chains are different singular chains. -/
theorem toSingularChain_injective (k : ℕ) :
    Function.Injective (toSingularChain (I := I) (M := M) k) :=
  Finsupp.mapDomain_injective fun σ τ h => Subtype.ext (funext fun x => by
    rw [← σ.toSingular_apply, ← τ.toSingular_apply, h])

/-- Images of smooth chains are images of the underlying singular chains. -/
theorem toSingularChain_pushChain {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type} [TopologicalSpace P]
    [ChartedSpace H' P] {f : M → P} (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothSimplex I M k →₀ ℤ) :
    toSingularChain k (pushChain hf k c) =
      singularChainPush k ⟨f, hf.continuous⟩ (toSingularChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n =>
    rw [pushChain_single, toSingularChain_single, toSingularChain_single,
      singularChainPush_single]
    refine congrArg (Finsupp.single · n) ?_
    apply (TopCat.toSSetObjEquiv (TopCat.of P) _).injective
    refine ContinuousMap.ext fun x => ?_
    rw [SmoothSimplex.toSingular_apply]
    exact (congrArg f (σ.toSingular_apply x)).symm

/-- A smooth fundamental cycle of a closed manifold of positive dimension is a cycle. -/
theorem SmoothFundamentalCycle.chainBoundary_eq_zero [IsManifold I ∞ M] [BoundarylessManifold I M]
    {o : Orientation I M} {n : ℕ} (y : SmoothFundamentalCycle o (n + 1)) :
    chainBoundary n y.chain = 0 := by
  apply toSingularChain_injective n
  rw [← singularChainBoundary_toSingularChain, map_zero]
  exact y.isFundamentalCycle.boundary_eq_zero

/-- An orientation-preserving diffeomorphism carries a smooth fundamental cycle to one. -/
theorem SmoothFundamentalCycle.exists_push [IsManifold I ∞ M] [IsManifold I ∞ N]
    {o : Orientation I M} {o' : Orientation I N} {n : ℕ} (y : SmoothFundamentalCycle o n)
    (φ : M ≃ₘ⟮I, I⟯ N) (hφ : o.Preserves o' φ) :
    ∃ y' : SmoothFundamentalCycle o' n, y'.chain = pushChain φ.contMDiff n y.chain :=
  ⟨⟨_, by
    rw [toSingularChain_pushChain]
    exact y.isFundamentalCycle.push_diffeomorph φ hφ⟩, rfl⟩

/-- Smooth chains of an empty manifold vanish. -/
theorem smoothChain_eq_zero [IsEmpty M] {k : ℕ} (c : SmoothSimplex I M k →₀ ℤ) : c = 0 :=
  Finsupp.ext fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- Smooth three-cycles of a closed surface bound. -/
theorem exists_chainBoundary_eq_surface (z : SmoothSimplex (𝓡 2) Y 3 →₀ ℤ)
    (hz : chainBoundary 2 z = 0) : ∃ v, chainBoundary 3 v = z := by
  cases isEmpty_or_nonempty Y with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero z]⟩
  | inr =>
    obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 2) (M := Y)
    exact exists_chainBoundary_eq_of_finrank_lt hι hU hr hmem hrι (by simp) hz

/-- A closed oriented surface has a smooth fundamental cycle. -/
theorem SmoothFundamentalCycle.nonempty_surface (o : Orientation (𝓡 2) Y) :
    Nonempty (SmoothFundamentalCycle o 2) := by
  cases isEmpty_or_nonempty Y with
  | inl =>
    refine ⟨⟨0, by simp, ?_, fun x => isEmptyElim x⟩⟩
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | inr =>
    have : IsManifold (𝓡 2) 1 Y := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 2) (M := Y)
    obtain ⟨c, -, hc⟩ :=
      exists_isFundamentalCycle_toSingularChain hι hU hr hmem hrι o (n := 1) (by simp)
    exact ⟨⟨c, hc⟩⟩

/-- Two smooth fundamental cycles of a closed surface differ by a smooth boundary. -/
theorem SmoothFundamentalCycle.exists_chainBoundary_eq_sub {o : Orientation (𝓡 2) Y}
    (y y' : SmoothFundamentalCycle o 2) :
    ∃ w, chainBoundary 2 w = y'.chain - y.chain := by
  cases isEmpty_or_nonempty Y with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero (_ - _)]⟩
  | inr =>
    have : IsManifold (𝓡 2) 1 Y := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 2) (M := Y)
    obtain ⟨w, hw⟩ := y.isFundamentalCycle.exists_boundary_eq_sub y'.isFundamentalCycle
    exact exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
      (hw.trans (map_sub (toSingularChain 2) _ _).symm)

end Manifold
