/-
Orientation-preserving involutions of closed surfaces have finitely many fixed points.
-/
import Canon.Lemmas.Checks.SurfaceInvolution.Isolated
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign

/-!
# Fixed points of orientation-preserving involutions of surfaces

A homeomorphism of an oriented surface which preserves orientation and is its own inverse is the
identity near a fixed point or has no other fixed point near it. So on a connected surface it is
the identity or its fixed points are isolated, and on a closed one they are finite in number.

## Main result

* `Checks.SurfaceInvolution.finite_fixedPoints`
-/

open Set Filter Topology Function Module
open scoped Manifold

noncomputable section

namespace Checks.SurfaceInvolution

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {τ : S ≃ₜ S}

/-- The local alternative on a surface. -/
theorem eventually_fixed_or_isolated_surface (hτ : o.HomeomorphPreserves o τ)
    (hinv : Involutive τ) {x : S} (hx : τ x = x) :
    (∀ᶠ y in 𝓝 x, τ y = y) ∨ ∀ᶠ y in 𝓝 x, τ y = y → y = x := by
  set c := Manifold.planarChart (𝓡 2) x with hc
  have hxc : x ∈ c.source := Manifold.mem_planarChart_source.2
    ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩
  set f : ℂ → ℂ := c ∘ τ ∘ c.symm with hf
  have hpres : IsOrientationPreservingAt f (c x) := by
    have ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := o.toFun x
    have h := Manifold.Orientation.localSign_planarChart_eq hτ ω x
    rw [hx, ← hc, mul_self_eq_one_iff.2 (o.sign_eq_one_or ω x), Complex.localSign] at h
    by_contra hno
    rw [if_neg hno] at h
    norm_num at h
  have hnhds : c.source ∩ τ ⁻¹' c.source ∈ 𝓝 x := by
    refine inter_mem (c.open_source.mem_nhds hxc) (τ.continuous.continuousAt ?_)
    rw [hx]
    exact c.open_source.mem_nhds hxc
  have hfc : ∀ y ∈ c.source, f (c y) = c (τ y) := fun y hy => by
    rw [hf, comp_apply, comp_apply, c.left_inv hy]
  have hfix : ∀ᶠ y in 𝓝 x, (f (c y) = c y ↔ τ y = y) ∧ (c y = c x ↔ y = x) := by
    filter_upwards [hnhds] with y hy
    rw [hfc y hy.1]
    exact ⟨⟨fun h => c.injOn hy.2 hy.1 h, fun h => by rw [h]⟩,
      fun h => c.injOn hy.1 hxc h, fun h => by rw [h]⟩
  have hU : c '' (c.source ∩ τ ⁻¹' c.source) ∈ 𝓝 (c x) := by
    rw [← c.map_nhds_eq hxc]
    exact image_mem_map hnhds
  have hcont : ContinuousOn f (c '' (c.source ∩ τ ⁻¹' c.source)) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_
      (ContinuousAt.comp τ.continuous.continuousAt (c.continuousAt_symm (c.map_source hy.1))))
    rw [comp_apply, c.left_inv hy.1]
    exact c.continuousAt hy.2
  have hff : ∀ z ∈ c '' (c.source ∩ τ ⁻¹' c.source), f (f z) = z := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hfc y hy.1, hfc _ hy.2, hinv]
  rcases eventually_fixed_or_isolated (by rw [hfc x hxc, hx]) hpres hU hcont hff with h | h
  · left
    filter_upwards [(c.continuousAt hxc).eventually h, hfix] with y h1 h2 using h2.1.1 h1
  · right
    filter_upwards [(c.continuousAt hxc).eventually h, hfix] with y h1 h2 h3
    exact h2.2.1 (h1 (h2.1.2 h3))

/-- **An orientation-preserving involution of a closed surface has finitely many fixed points**,
if it is not the identity. -/
theorem finite_fixedPoints [T2Space S] [CompactSpace S] [PreconnectedSpace S]
    (hτ : o.HomeomorphPreserves o τ) (hinv : Involutive τ) (hne : ∃ x, τ x ≠ x) :
    (fixedPoints τ).Finite := by
  have hclosed : IsClosed (fixedPoints τ) := isClosed_fixedPoints τ.continuous
  -- no fixed point is an inner one
  have hA : interior (fixedPoints τ) = ∅ := by
    refine (isClopen_iff.1 ⟨?_, isOpen_interior⟩).resolve_right fun h => ?_
    · refine isClosed_of_closure_subset fun x hx => ?_
      have hxf : τ x = x := closure_minimal interior_subset hclosed hx
      rcases eventually_fixed_or_isolated_surface hτ hinv hxf with h | h
      · exact mem_interior_iff_mem_nhds.2 h
      · obtain ⟨a, ha, haint⟩ := mem_closure_iff_nhds.1 hx _ h
        have haf : τ a = a := interior_subset (s := fixedPoints τ) haint
        rwa [← ha haf]
    · obtain ⟨x, hx⟩ := hne
      exact hx (interior_subset (s := fixedPoints τ) (h.symm ▸ mem_univ x))
  by_contra hinf
  obtain ⟨x, hx⟩ := Set.Infinite.exists_accPt_principal hinf
  have hxf : τ x = x :=
    hclosed.closure_subset_iff.2 subset_rfl (mem_closure_iff_clusterPt.2 hx.clusterPt)
  rcases eventually_fixed_or_isolated_surface hτ hinv hxf with h | h
  · exact (hA ▸ mem_interior_iff_mem_nhds.2 h : x ∈ (∅ : Set S))
  · obtain ⟨y, hy, h1⟩ := (accPt_iff_frequently.1 hx).and_eventually h |>.exists
    exact hy.1 (h1 hy.2)

end Checks.SurfaceInvolution
