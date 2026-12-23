/-
The edge cochain on images and cylinders, and smooth fundamental cycles of the two-sphere.
-/
import Canon.Lemmas.ChernSimons.TrivialGroupData
import Canon.Lemmas.Geometry.Manifold.ChainCross
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The edge cochain and fundamental cycles of the sphere

For the trivial group the edge cochain is the coboundary of the sum over first vertices. On the
two-sphere a fundamental cycle stays one after adding a boundary.

## Main results

* `ChernSimons.TrivialGroup.edgeCochain_cylinder`: the value on a cylinder is the difference of
  the vertex sums of its ends.
* `Manifold.exists_smooth_fundamentalCycle_sphere_two`: the sphere has a smooth fundamental cycle.
* `Manifold.isFundamentalCycle_add_chainBoundary`: adding a boundary gives a fundamental cycle.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace ChernSimons.TrivialGroup

/-- The sum of the values of a function at the first vertices of a two-chain. -/
abbrev vertexSum {EM HM M : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] (g : M → ℝ) :
    (Manifold.SmoothSimplex IM M 2 →₀ ℤ) →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun τ => g (τ.1 (stdSimplex.vertex 0))

section Chains

variable {EM HM M : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN N : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- The vertex sum of an image. -/
theorem vertexSum_pushChain {j : M → N} (hj : ContMDiff IM IN ∞ j) (g : N → ℝ)
    (c : Manifold.SmoothSimplex IM M 2 →₀ ℤ) :
    vertexSum g (Manifold.pushChain hj 2 c) = vertexSum (g ∘ j) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single τ n => simp [Manifold.pushChain_single, Manifold.SmoothSimplex.map_apply]

/-- The edge cochain is the coboundary of the vertex sum. -/
theorem edgeCochain_eq (a : ℝ) (C : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 →₀ ℤ) :
    edgeCochain a C = a * vertexSum id (Manifold.chainBoundary 2 C) := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd, mul_add]
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul (edgeCochain a), map_smul, map_smul,
      Manifold.chainBoundary_single]
    have hv : ∀ i : Fin 4, (σ.comap i.succAbove).1 (stdSimplex.vertex 0) =
        σ.1 (stdSimplex.vertex (i.succAbove 0)) := fun i =>
      congrArg σ.1 (stdSimplex.map_vertex _ _)
    simp only [edgeCochain, map_sum, map_zsmul, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, one_smul, hv, id]
    simp [Fin.succAbove, Fin.sum_univ_succ]
    ring

/-- The edge cochain on a cylinder is the difference of the vertex sums of its ends. -/
theorem edgeCochain_cylinder (a : ℝ) {k : ℝ × M → ℝ}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, ℝ) ∞ k) (y : Manifold.SmoothSimplex IM M 2 →₀ ℤ) :
    edgeCochain a (Manifold.pushChain hk 3 (Manifold.crossOne 2
      (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y)) =
      a * (vertexSum (fun q => k (1, q)) y - vertexSum (fun q => k (0, q)) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    ring
  | single τ n =>
    have hv : ∀ (j : Fin 3) (v : Fin 4),
        (((Manifold.SmoothSimplex.unitPath.comap (Manifold.edgeMap j)).prod
          (τ.comap j.predAbove)).map hk).1 (stdSimplex.vertex v) =
          k (if v ≤ j.castSucc then 0 else 1, τ.1 (stdSimplex.vertex (j.predAbove v))) := by
      intro j v
      show k (Manifold.SmoothSimplex.unitPath.1 (stdSimplex.map (Manifold.edgeMap j)
        (stdSimplex.vertex v)), τ.1 (stdSimplex.map j.predAbove (stdSimplex.vertex v))) = _
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex, Manifold.edgeMap]
      split_ifs <;>
        simp [Manifold.SmoothSimplex.unitPath_vertex_zero,
          Manifold.SmoothSimplex.unitPath_vertex_one]
    simp only [edgeCochain, LinearMap.toAddMonoidHom_coe, Manifold.crossOne_single, map_sum,
      map_smul, Manifold.pushChain_single, Finsupp.linearCombination_single, one_smul,
      one_mul, hv]
    simp [Fin.sum_univ_three, Fin.predAbove]
    ring

end Chains

end ChernSimons.TrivialGroup

namespace Manifold

/-- The two-sphere has a smooth fundamental cycle. -/
theorem exists_smooth_fundamentalCycle_sphere_two :
    ∃ c : SmoothSimplex (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 →₀ ℤ,
      IsFundamentalCycle (sphereOrientation 2) (toSingularChain 2 c) := by
  have : IsManifold (𝓡 2) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.of_le (n := ∞) (by decide)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    exists_smooth_retraction (n := 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨c, -, hc⟩ := exists_isFundamentalCycle_toSingularChain hι hU hr hmem hrι
    (sphereOrientation 2) (n := 1) (by simp)
  exact ⟨c, hc⟩

/-- A smooth fundamental cycle plus a boundary is a smooth fundamental cycle. -/
theorem isFundamentalCycle_add_chainBoundary {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] {o : Orientation I M} {n : ℕ}
    {c : SmoothSimplex I M (n + 1) →₀ ℤ} (hc : IsFundamentalCycle o (toSingularChain (n + 1) c))
    (w : SmoothSimplex I M (n + 2) →₀ ℤ) :
    IsFundamentalCycle o (toSingularChain (n + 1) (c + chainBoundary (n + 1) w)) := by
  obtain ⟨hn, hb, hloc⟩ := isFundamentalCycle_iff.1 hc
  rw [map_add, ← singularChainBoundary_toSingularChain]
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x hx => (hloc x hx).of_homologousRel ?_⟩
  · rw [map_add, singularChainBoundary_singularChainBoundary, add_zero]
    exact hb
  · exact ⟨toSingularChain (n + 2) w, 0, Submodule.zero_mem _, by simp⟩

/-- The two-sphere has a smooth three-simplex whose first two vertices are antipodal points on
the first axis. -/
theorem exists_smoothSimplex_antipodal :
    ∃ τ : SmoothSimplex (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
      (τ.1 (stdSimplex.vertex 0)).1 0 = 1 ∧ (τ.1 (stdSimplex.vertex 1)).1 0 = -1 := by
  let γ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x =>
    Real.cos (Real.pi * x 1) • EuclideanSpace.single 0 1 +
      Real.sin (Real.pi * x 1) • EuclideanSpace.single 1 1
  have hγ : ∀ x, γ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [γ, Fin.sum_univ_three]
  have hs : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ γ := by
    refine ContDiff.contMDiff ?_
    exact ((ContDiff.comp (g := Real.cos) Real.contDiff_cos (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).smul
      contDiff_const).add ((ContDiff.comp (g := Real.sin) Real.contDiff_sin (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).smul
      contDiff_const)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨⟨fun x => ⟨γ x.1, hγ _⟩, Set.univ, fun x => ⟨γ x, hγ x⟩, isOpen_univ, Set.subset_univ _,
    (ContMDiff.codRestrict_sphere (n := 2) hs hγ).contMDiffOn, fun _ => rfl⟩, ?_, ?_⟩
  · simp [γ]
  · simp [γ]

end Manifold
