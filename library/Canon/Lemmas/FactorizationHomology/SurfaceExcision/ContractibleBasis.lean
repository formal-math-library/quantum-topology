/-
Manifolds with corners are regular and curves have intervals as small neighbourhoods.
-/
import Canon.FactorizationHomology.SurfaceExcision
import Canon.Lemmas.Topology.OpenIntervals
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Compactness.Paracompact

/-!
# Interval neighbourhoods in curves

A manifold with corners of dimension one has charts in the line and in the half-line, so each of
its points has arbitrarily small open neighbourhoods that are copies of intervals.

## Main results

* `FactorizationHomology.IsManifoldWithCorners.regularSpace`
* `FactorizationHomology.IsManifoldWithCorners.exists_isIntervalLike`
-/

open Set
open scoped NNReal

namespace FactorizationHomology

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- A manifold with corners is regular. -/
theorem IsManifoldWithCorners.regularSpace (h : IsManifoldWithCorners n X) : RegularSpace X := by
  have := h.1
  have := h.2.1
  infer_instance

/-- Every point of a curve with end points has arbitrarily small open neighbourhoods that are
copies of intervals. -/
theorem IsManifoldWithCorners.exists_isIntervalLike (h : IsManifoldWithCorners 1 X) (x : X)
    {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ a : Set X, IsOpen a ∧ x ∈ a ∧ a ⊆ U ∧ Topology.IsIntervalLike a := by
  obtain ⟨k, l, e, hkl, hxe⟩ := h.2.2 x
  obtain ⟨φ, hφ, hφc⟩ : ∃ φ : (Fin k → ℝ≥0) × (Fin l → ℝ) → ℝ,
      Topology.IsEmbedding φ ∧ (range φ).OrdConnected := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : k = 1 ∧ l = 0 ∨ k = 0 ∧ l = 1 := by omega
    · let E : (Fin 1 → ℝ≥0) × (Fin 0 → ℝ) ≃ₜ ℝ≥0 :=
        (Homeomorph.prodUnique _ _).trans (Homeomorph.funUnique _ _)
      refine ⟨(↑) ∘ E, Topology.IsEmbedding.subtypeVal.comp E.isEmbedding, ?_⟩
      rw [E.surjective.range_comp]
      exact NNReal.range_coe ▸ ordConnected_Ici
    · let E : (Fin 0 → ℝ≥0) × (Fin 1 → ℝ) ≃ₜ ℝ :=
        (Homeomorph.uniqueProd _ _).trans (Homeomorph.funUnique _ _)
      exact ⟨E, E.isEmbedding, E.surjective.range_eq ▸ ordConnected_univ⟩
  obtain ⟨O, hO, hOV⟩ := hφ.isInducing.isOpen_iff.1
    (e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left)
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO (φ (e x))
    (hOV.ge (mem_image_of_mem e ⟨hxe, hx⟩))
  have hB : φ ⁻¹' Metric.ball (φ (e x)) ε ⊆ e '' (e.source ∩ U) :=
    (preimage_mono hεO).trans hOV.le
  have ha : ∀ y ∈ e.source ∩ e ⁻¹' (φ ⁻¹' Metric.ball (φ (e x)) ε), y ∈ U := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hB hy.2
    exact e.injOn hz.1 hy.1 hzy ▸ hz.2
  refine ⟨e.source ∩ e ⁻¹' (φ ⁻¹' Metric.ball (φ (e x)) ε),
    e.isOpen_inter_preimage (Metric.isOpen_ball.preimage hφ.continuous),
    ⟨hxe, Metric.mem_ball_self hε⟩, ha, ⟨x, hxe, Metric.mem_ball_self hε⟩, φ ∘ e, ?_, ?_⟩
  · exact hφ.comp (e.isOpenEmbedding_restrict.isEmbedding.comp
      (Topology.IsEmbedding.inclusion inter_subset_left))
  · have himg : e '' (e.source ∩ e ⁻¹' (φ ⁻¹' Metric.ball (φ (e x)) ε)) =
        φ ⁻¹' Metric.ball (φ (e x)) ε := by
      refine Subset.antisymm (image_subset_iff.2 fun y hy => hy.2) fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := hB hz
      exact ⟨w, ⟨hw.1, hz⟩, rfl⟩
    rw [image_comp, himg, image_preimage_eq_inter_range]
    exact (convex_ball _ _).ordConnected.inter hφc

end FactorizationHomology
