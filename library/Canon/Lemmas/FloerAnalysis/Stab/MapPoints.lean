/-
A biholomorphism between open pieces of two surfaces on unordered tuples.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Biholomorphisms of surfaces on symmetric products

A biholomorphism `e` of an open subset of one surface onto an open subset of another acts on the
unordered tuples of points of the subset.  With a chart `ψ` at the images and `e ≫ ψ` at the
points, this action is the identity in coordinates, so it is a biholomorphism and a smooth
diffeomorphism onto an open set.

## Main results

* `FloerAnalysis.Stab.mapPoints e`: the action on tuples as a partial homeomorphism.
* `FloerAnalysis.Stab.contMDiffOn_mapPoints`, `FloerAnalysis.Stab.contMDiffOn_mapPoints_symm` and
  their forms over the reals: it is holomorphic and smooth, both ways.
-/

open Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

universe u v

variable {S : Type u} [TopologicalSpace S] {S' : Type v} [TopologicalSpace S'] {d : ℕ}

/-- The action of a partial homeomorphism of surfaces on the unordered tuples of points of its
domain. -/
noncomputable def mapPoints (d : ℕ) (e : OpenPartialHomeomorph S S') :
    OpenPartialHomeomorph (SymmetricProductSpace S d) (SymmetricProductSpace S' d) where
  toFun := SymmetricProductSpace.map e
  invFun := SymmetricProductSpace.map e.symm
  source := {s | ∀ x ∈ points s, x ∈ e.source}
  target := {s | ∀ x ∈ points s, x ∈ e.target}
  map_source' s hs x hx := by
    rw [points_map, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact e.map_source (hs y hy)
  map_target' s hs x hx := by
    rw [points_map, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact e.map_target (hs y hy)
  left_inv' s hs := by
    rw [SymmetricProductSpace.map_map]
    exact (map_congr fun x hx => e.left_inv (hs x hx)).trans (map_id' s)
  right_inv' s hs := by
    rw [SymmetricProductSpace.map_map]
    exact (map_congr fun x hx => e.right_inv (hs x hx)).trans (map_id' s)
  open_source := isOpen_setOf_forall_mem e.open_source
  open_target := isOpen_setOf_forall_mem e.open_target
  continuousOn_toFun := continuousOn_map e.open_source e.continuousOn
  continuousOn_invFun := continuousOn_map e.open_target e.continuousOn_symm

variable [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S']
  {e : OpenPartialHomeomorph S S'}

omit [RiemannSurface S'] in
/-- A chart of the target pulled back by a biholomorphism is a chart of the source. -/
theorem trans_mem_maximalAtlas (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {ψ : OpenPartialHomeomorph S' ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') :
    e ≫ₕ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hψ).comp (he.mono inter_subset_left) fun x hx => hx.2
  · exact hes.comp ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono inter_subset_left)
      fun x hx => hx.2

variable [Nonempty S] [Nonempty S']

/-- Near a tuple of points of the domain the action is, in the charts given by one chart `ψ` of
the target and its pull back, the identity. -/
theorem exists_chart_mapPoints (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {s : SymmetricProductSpace S d}
    (hs : s ∈ (mapPoints d e).source) :
    ∃ c : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ),
    ∃ c' : OpenPartialHomeomorph (SymmetricProductSpace S' d) (Fin d → ℂ),
      c ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d) ∧
      c' ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S' d) ∧ s ∈ c.source ∧ c s ∈ c'.target ∧
      mapPoints d e =ᶠ[𝓝 s] c'.symm ∘ c := by
  obtain ⟨ψ, hψ, hsrc⟩ := exists_mem_maximalAtlas_forall_mem_source (mapPoints d e s)
  have hmem : s ∈ (chart (d := d) (e ≫ₕ ψ)).source := fun x hx =>
    ⟨hs x hx, hsrc _ (Multiset.mem_map_of_mem _ hx)⟩
  have hcomp : ∀ t : SymmetricProductSpace S d,
      chart (e ≫ₕ ψ) t = chart ψ (mapPoints d e t) := fun t => (coefficients_map ψ e t).symm
  refine ⟨chart (e ≫ₕ ψ), chart ψ, ⟨_, trans_mem_maximalAtlas he hes hψ, rfl⟩,
    ⟨ψ, hψ, rfl⟩, hmem, ?_, ?_⟩
  · rw [hcomp]
    exact (chart ψ).map_source hsrc
  · filter_upwards [(chart (d := d) (e ≫ₕ ψ)).open_source.mem_nhds hmem] with t ht
    rw [Function.comp_apply, hcomp, (chart ψ).left_inv]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact (ht y hy).2

/-- The action on tuples is holomorphic. -/
theorem contMDiffOn_mapPoints (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (mapPoints d e) (mapPoints d e).source := by
  intro s hs
  obtain ⟨c, c', hc, hc', hsc, htgt, heq⟩ := exists_chart_mapPoints he hes hs
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ heq).contMDiffWithinAt
  exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
    (c'.open_target.mem_nhds htgt)).comp s ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc)).contMDiffAt (c.open_source.mem_nhds hsc))

/-- The inverse action on tuples is holomorphic. -/
theorem contMDiffOn_mapPoints_symm (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (mapPoints d e).symm
      (mapPoints d e).target :=
  contMDiffOn_mapPoints (e := e.symm) hes (by rw [OpenPartialHomeomorph.symm_symm]; exact he)

/-- The action on tuples is smooth over the reals. -/
theorem contMDiffOn_mapPoints_real (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (mapPoints d e) (mapPoints d e).source := by
  intro s hs
  obtain ⟨c, c', hc, hc', hsc, htgt, heq⟩ := exists_chart_mapPoints he hes hs
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ heq).contMDiffWithinAt
  exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
    (c'.open_target.mem_nhds htgt)).comp s ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc)).contMDiffAt (c.open_source.mem_nhds hsc))

/-- The inverse action on tuples is smooth over the reals. -/
theorem contMDiffOn_mapPoints_symm_real (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (mapPoints d e).symm
      (mapPoints d e).target :=
  contMDiffOn_mapPoints_real (e := e.symm) hes (by rw [OpenPartialHomeomorph.symm_symm]; exact he)

end FloerAnalysis.Stab
