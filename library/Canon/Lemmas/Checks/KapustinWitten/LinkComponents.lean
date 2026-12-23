import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Topology.OpenArcFinite
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The components of a link in the boundary

On a compact four-manifold the components of a link in the boundary are circles.

## Main results

* `Checks.BoundaryLink.exists_openArc`: near each of its points a component is an open arc.
* `Checks.BoundaryLink.nonempty_homeomorph_circle`
-/

open Set KapustinWitten Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.BoundaryLink

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The points of the axis. -/
def axisPoint (t : ℝ) : Coord := Pi.single 0 t

/-- Where a chart straightens a set, the set is an open arc. -/
theorem exists_openArc {K : Set W} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hK : IsStraightAlong φ K) {x : W}
    (hx : x ∈ φ.source) (hxK : x ∈ K) :
    ∃ χ : ℝ → K, IsOpenEmbedding χ ∧ ⟨x, hxK⟩ ∈ range χ := by
  obtain ⟨V, hV, hVe⟩ := exists_isOpen_domain_eq φ
  have haxis : Continuous axisPoint := continuous_single (A := fun _ : Fin 4 => ℝ) 0
  have hdom : ∀ t, axisPoint t ∈ domain φ ↔ axisPoint t ∈ V := fun t => by
    simp [hVe, axisPoint]
  have hx0 : axisPoint (coords φ x 0) = coords φ x := by
    obtain ⟨h1, h2, h3⟩ := (hK x hx).1 hxK
    funext i
    fin_cases i <;> simp [axisPoint, h1, h2, h3]
  have hxV : coords φ x 0 ∈ axisPoint ⁻¹' V := by
    rw [mem_preimage, ← hdom, hx0]
    exact coords_mem_domain hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage haxis) _ hxV
  set g := OpenPartialHomeomorph.univBall (coords φ x 0) δ with hg
  have hgm : ∀ s, axisPoint (g s) ∈ domain φ := fun s => (hdom _).2 <| hball <| by
    rw [← OpenPartialHomeomorph.univBall_target _ hδ]
    exact g.map_source (by simp [hg])
  have hmem : ∀ s, param φ (axisPoint (g s)) ∈ K := fun s =>
    (hK _ (param_mem_source (hgm s))).2 (by rw [coords_param (hgm s)]; simp [axisPoint])
  have hgo : IsOpenEmbedding g := g.isOpenEmbedding (by simp [hg])
  refine ⟨fun s => ⟨param φ (axisPoint (g s)), hmem s⟩,
    .of_continuous_injective_isOpenMap ?_ ?_ ?_, mem_range.2 ⟨0, ?_⟩⟩
  · exact ((contMDiffOn_param hφ).continuousOn.comp_continuous
      (haxis.comp hgo.continuous) hgm).subtype_mk _
  · intro s s' h
    have := congrArg (coords φ) (congrArg Subtype.val h)
    simp only [coords_param (hgm _)] at this
    exact hgo.injective (by simpa [axisPoint] using congrFun this 0)
  · intro A hA
    have hset : (fun s => (⟨param φ (axisPoint (g s)), hmem s⟩ : K)) '' A =
        Subtype.val ⁻¹' (φ.source ∩ (fun q => coords φ q 0) ⁻¹' (g '' A)) := by
      ext ⟨q, hq⟩
      constructor
      · rintro ⟨s, hs, h⟩
        obtain rfl := congrArg Subtype.val h
        have h0 : coords φ (param φ (axisPoint (g s))) 0 = g s := by
          rw [coords_param (hgm s), axisPoint, Pi.single_eq_same]
        exact ⟨param_mem_source (hgm s), mem_preimage.2 (h0 ▸ mem_image_of_mem g hs)⟩
      · rintro ⟨hqs, s, hs, h⟩
        refine ⟨s, hs, Subtype.ext ?_⟩
        obtain ⟨h1, h2, h3⟩ := (hK q hqs).1 hq
        have : axisPoint (g s) = coords φ q := by
          funext i
          fin_cases i <;> simp [axisPoint, h1, h2, h3, h]
        simp [this, param_coords hqs]
    rw [hset]
    exact (((continuous_apply 0).comp_continuousOn (contMDiffOn_coords hφ).continuousOn
      ).isOpen_inter_preimage φ.open_source (hgo.isOpenMap A hA)).preimage continuous_subtype_val
  · simp [hg, hx0, param_coords hx]

/-- **The components of a link in the boundary of a compact four-manifold are circles.** -/
theorem nonempty_homeomorph_circle [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] {k : ℕ}
    {K : Fin k → Set W} (h : IsBoundaryLink K) (j : Fin k) : Nonempty (K j ≃ₜ Circle) := by
  obtain ⟨hc, hconn, -, hstr⟩ := h.2 j
  have : CompactSpace (K j) := isCompact_iff_compactSpace.1 hc.isCompact
  have : ConnectedSpace (K j) := isConnected_iff_connectedSpace.1 hconn
  choose φ hφ hxφ hK using hstr
  choose χ hχ hxχ using fun q : K j => exists_openArc (hφ q q.2) (hK q q.2) (hxφ q q.2) q.2
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun q => range (χ q))
    (fun q => (hχ q).isOpen_range) fun q _ => mem_iUnion.2 ⟨q, hxχ q⟩
  rcases OpenArc.exists_isOpenEmbedding_or_circle_of_finite_cover (F := χ '' s)
    (s.finite_toSet.image χ) (by rintro _ ⟨q, -, rfl⟩; exact hχ q)
    (by rw [biUnion_image]; exact eq_univ_of_univ_subset hs) with ⟨ψ, hψ, hu⟩ | ⟨γ, hγ, hu⟩
  · have e := hψ.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hu)
    exact absurd e.symm.compactSpace (not_compactSpace_iff.2 inferInstance)
  · exact ⟨(hγ.toHomeomorphOfSurjective (range_eq_univ.1 hu)).symm⟩

end Checks.BoundaryLink

end
