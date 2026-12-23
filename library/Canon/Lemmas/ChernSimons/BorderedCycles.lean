/-
Smooth relative fundamental cycles of surfaces with boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.SmoothHomologyBoundary

/-!
# Relative fundamental cycles of surfaces with boundary

A closed oriented curve has smooth fundamental cycles, two of which differ by a smooth boundary.
A compact oriented surface with oriented boundary has, over each of them, a smooth fundamental
cycle with that boundary; two of these with a change of the cycle of the boundary differ by a
smooth boundary, and smooth three-cycles of the surface bound.

## Main results

* `Manifold.SmoothFundamentalCycle.nonempty_curve`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_sub_curve`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_push_curve`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_relative_curve`
* `Manifold.exists_chainBoundary_eq_bordered_three`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Manifold

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S]

/-- Smooth two-cycles of a closed curve bound. -/
theorem exists_chainBoundary_eq_curve (z : SmoothSimplex (𝓡 1) S 2 →₀ ℤ)
    (hz : chainBoundary 1 z = 0) : ∃ v, chainBoundary 2 v = z := by
  cases isEmpty_or_nonempty S with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero z]⟩
  | inr =>
    obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 1) (M := S)
    exact exists_chainBoundary_eq_of_finrank_lt hι hU hr hmem hrι (by simp) hz

/-- A closed oriented curve has a smooth fundamental cycle. -/
theorem SmoothFundamentalCycle.nonempty_curve (o : Orientation (𝓡 1) S) :
    Nonempty (SmoothFundamentalCycle o 1) := by
  cases isEmpty_or_nonempty S with
  | inl =>
    refine ⟨⟨0, by simp, ?_, fun x => isEmptyElim x⟩⟩
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | inr =>
    have : IsManifold (𝓡 1) 1 S := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 1) (M := S)
    obtain ⟨c, -, hc⟩ :=
      exists_isFundamentalCycle_toSingularChain hι hU hr hmem hrι o (n := 0) (by simp)
    exact ⟨⟨c, hc⟩⟩

/-- Two smooth fundamental cycles of a closed curve differ by a smooth boundary. -/
theorem SmoothFundamentalCycle.exists_chainBoundary_eq_sub_curve {o : Orientation (𝓡 1) S}
    (z z' : SmoothFundamentalCycle o 1) : ∃ v, chainBoundary 1 v = z'.chain - z.chain := by
  cases isEmpty_or_nonempty S with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero (_ - _)]⟩
  | inr =>
    have : IsManifold (𝓡 1) 1 S := IsManifold.of_le (n := ∞) (by decide)
    obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ := exists_smooth_retraction (n := 1) (M := S)
    obtain ⟨w, hw⟩ := z.isFundamentalCycle.exists_boundary_eq_sub z'.isFundamentalCycle
    exact exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
      (hw.trans (map_sub (toSingularChain 1) _ _).symm)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
  {o : Orientation (𝓡∂ 2) Y} {oS : Orientation (𝓡 1) S} {j : S → Y}

omit [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
  [IsManifold (𝓡 1) ∞ S] in
/-- A smooth one-cycle of a compact surface with boundary that bounds a singular chain bounds a
smooth chain. -/
theorem exists_chainBoundary_eq_one_of_boundary {c : SmoothSimplex (𝓡∂ 2) Y 1 →₀ ℤ}
    (hc : chainBoundary 0 c = 0) {w : singularChain Y 2}
    (hw : singularChainBoundary Y 2 w = toSingularChain 1 c) : ∃ v, chainBoundary 1 v = c := by
  cases isEmpty_or_nonempty Y with
  | inl => exact ⟨0, by rw [map_zero, smoothChain_eq_zero c]⟩
  | inr =>
    obtain ⟨G, φ, hG, hφ, h0, h1⟩ := exists_homotopy_interior (n := 2) (X := Y)
    obtain ⟨v, hv⟩ := exists_chainBoundary_eq_pushChain hφ hw
    refine ⟨v - pushChain hG 2 (crossOne 1 (Finsupp.single SmoothSimplex.unitPath 1) c), ?_⟩
    have h := chainBoundary_pushChain_crossOne_one hG c
    rw [hc, map_zero, map_zero, add_zero] at h
    rw [map_sub, hv, h, pushChain_congr _ (contMDiff_subtype_val.comp hφ) h1,
      pushChain_congr _ contMDiff_id h0, pushChain_eq_self contMDiff_id (fun _ => rfl)]
    exact sub_sub_cancel _ _

/-- Every smooth fundamental cycle of the boundary curve is the boundary of one of the surface. -/
theorem SmoothFundamentalCycle.exists_chainBoundary_eq_push_curve
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hbd : oS.IsBoundary j o) (z : SmoothFundamentalCycle oS 1) :
    ∃ y : SmoothFundamentalCycle o 2, chainBoundary 1 y.chain = pushChain hj 1 z.chain := by
  obtain ⟨w, hw, hbw⟩ := (hbd.exists_bordism_fundamentalCycle hj).1 _ z.isFundamentalCycle
  rw [← toSingularChain_pushChain hj 1] at hbw
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_one_of_boundary
    (by rw [chainBoundary_pushChain hj, z.chainBoundary_eq_zero, map_zero]) hbw
  obtain ⟨e, he, b, hb⟩ := exists_toSingularChain_homologous_of_boundary
    (z := w - toSingularChain 2 v) (k := 1) (n := 2)
    (by rw [map_sub, hbw, singularChainBoundary_toSingularChain, hv, sub_self])
  refine ⟨⟨v + e, ?_⟩, by rw [map_add, hv, he, add_zero]⟩
  have h : toSingularChain 2 (v + e) = w + singularChainBoundary Y 3 b := by
    rw [map_add, hb]
    abel
  rw [h]
  exact hw.add_singularChainBoundary b rfl

/-- Fundamental cycles of the surface over homologous cycles of the boundary differ, up to the
image of the homology, by a smooth boundary. -/
theorem SmoothFundamentalCycle.exists_chainBoundary_eq_relative_curve
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hbd : oS.IsBoundary j o) {y y' : SmoothFundamentalCycle o 2}
    {z z' : SmoothFundamentalCycle oS 1} {v : SmoothSimplex (𝓡 1) S 2 →₀ ℤ}
    (hv : chainBoundary 1 v = z'.chain - z.chain)
    (hy : chainBoundary 1 y.chain = pushChain hj 1 z.chain)
    (hy' : chainBoundary 1 y'.chain = pushChain hj 1 z'.chain) :
    ∃ w, chainBoundary 2 w = y'.chain - (y.chain + pushChain hj 2 v) := by
  have hfund : IsFundamentalCycle o (toSingularChain 2 (y.chain + pushChain hj 2 v)) := by
    rw [map_add, toSingularChain_pushChain]
    refine y.isFundamentalCycle.add_of_mem_boundary ?_
    exact singularChainPush_mem_singularChainsIn_of_forall 2 _
      (fun p => hbd.2.2.1 ▸ Set.mem_range_self p) _
  obtain ⟨b, hb⟩ := (hbd.exists_bordism_fundamentalCycle hj).2 _ _ hfund y'.isFundamentalCycle (by
    rw [singularChainBoundary_toSingularChain, singularChainBoundary_toSingularChain, map_add, hy,
      chainBoundary_pushChain, hv, hy', map_sub, add_sub_cancel])
  rw [← map_sub] at hb
  exact exists_chainBoundary_eq_two_of_boundary hb

/-- Smooth three-cycles of a compact oriented surface with boundary bound. -/
theorem exists_chainBoundary_eq_bordered_three (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j)
    (hbd : oS.IsBoundary j o) (u : SmoothSimplex (𝓡∂ 2) Y 3 →₀ ℤ) (hu : chainBoundary 2 u = 0) :
    ∃ v, chainBoundary 3 v = u := by
  obtain ⟨b, hb⟩ := hbd.exists_boundary_eq_of_top hj (z := toSingularChain 3 u)
    (by rw [singularChainBoundary_toSingularChain, hu, map_zero])
  exact exists_chainBoundary_eq_three_of_boundary hb

end Manifold
