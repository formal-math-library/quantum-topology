/-
The topology of a smooth quotient of representations.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientTangent
import Mathlib.Analysis.Calculus.Implicit

/-!
# The topology of a smooth quotient of representations

The projection of an open set of representations onto its smooth quotient is continuous and open,
so the quotient carries the quotient topology.

## Main results

* `Checks.SmoothQuotient.isOpenQuotientMap`: the projection is an open quotient map.
-/

open Filter Function TopologicalSpace Goldman
open scoped Manifold ContDiff Topology

namespace Checks.SmoothQuotient

section Submersion

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K} [J.Boundaryless]
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M] [ChartedSpace K M]

/-- A smooth map with surjective differential at a point is open there. -/
theorem map_nhds_eq {f : N → M} {x : N} (hf : ContMDiffAt I J ∞ f x)
    (hs : Surjective (mfderiv I J f x)) : map f (𝓝 x) = 𝓝 (f x) := by
  let g := writtenInExtChartAt I J x f
  have hg : ContDiffAt 𝕜 ∞ g (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hf).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ] at h
  have hd : fderiv 𝕜 g (extChartAt I x x) = mfderiv I J f x := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, I.range_eq_univ, fderivWithin_univ]
  have hm : map g (𝓝 (extChartAt I x x)) = 𝓝 (g (extChartAt I x x)) := by
    refine (hg.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj ?_
    rw [hd]
    exact LinearMap.range_eq_top.2 hs
  have hgx : g (extChartAt I x x) = extChartAt J (f x) (f x) := by
    simp [g, writtenInExtChartAt]
  have hev : f =ᶠ[𝓝 x] (extChartAt J (f x)).symm ∘ g ∘ extChartAt I x := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f x))] with y hy hy'
    simp only [g, writtenInExtChartAt, comp_apply]
    rw [(extChartAt I x).left_inv hy, (extChartAt J (f x)).left_inv hy']
  rw [map_congr hev, ← map_map, ← map_map, map_extChartAt_nhds_of_boundaryless, hm, hgx,
    ← map_extChartAt_nhds_of_boundaryless, map_map]
  refine (map_congr ?_).trans map_id
  filter_upwards [extChartAt_source_mem_nhds (I := J) (f x)] with y hy
  exact (extChartAt J (f x)).left_inv hy

end Submersion

universe u

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type} [Group π] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
  [T2Space M] {U : Set (π →* G)} {p : U → M}

/-- **A smooth quotient carries the quotient topology**: the projection from the set of
representations, with the topology of pointwise convergence, is onto, continuous and open. -/
theorem isOpenQuotientMap (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p) :
    letI := homTopology π G
    IsOpenQuotientMap p := by
  let _ := homTopology π G
  have hloc : ∀ φ : U, ContinuousAt p φ ∧ 𝓝 (p φ) ≤ map p (𝓝 φ) := by
    intro φ
    obtain ⟨n, V, ψ, hψ, x, hx, -⟩ := hp.isSmoothPoint φ.1 φ.2
    obtain ⟨V', ψ', x', hψ', hx'⟩ := hψ.exists_restrict hp.isOpen x (hx.symm ▸ φ.2)
    have hφ : ψ' x' = φ := Subtype.ext (hx'.trans hx)
    have hemb : Topology.IsOpenEmbedding ψ' :=
      Topology.IsOpenEmbedding.of_comp ψ' hp.isOpen.isOpenEmbedding_subtypeVal
        ⟨hψ'.isEmbedding, hψ'.isOpen_range⟩
    obtain ⟨hsm, hsu⟩ := hp.submersion n V' ψ' hψ'
    rw [← hφ]
    refine ⟨hemb.continuousAt_iff.1 hsm.continuous.continuousAt, ?_⟩
    rw [← hemb.map_nhds_eq, map_map, map_nhds_eq (hsm x') (hsu x')]
    rfl
  exact ⟨hp.surjective, continuous_iff_continuousAt.2 fun φ => (hloc φ).1,
    IsOpenMap.of_nhds_le fun φ => (hloc φ).2⟩

end Checks.SmoothQuotient
