/-
Connected sets and circles on a surface.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Connected sets and circles on a surface

An open connected subset of a surface stays connected without a point, and a circle lies in the
closure of its complement.

## Main results

* `FloerAnalysis.MOV.isPreconnected_sdiff_singleton`: the set without a point.
* `FloerAnalysis.MOV.sdiff_subset_closure_compl`: the circle.
* `FloerAnalysis.MOV.norm_le_of_inverse`: maps of levels that are the identity far out.

-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

attribute [local instance] finrank_real_complex_fact'

/-- An open connected subset of a surface stays connected without a point. -/
theorem isPreconnected_sdiff_singleton {S : Type*} [TopologicalSpace S] [T1Space S]
    [ChartedSpace ℂ S] {C : Set S} (hC : IsOpen C) (hCc : IsPreconnected C) (p : S) :
    IsPreconnected (C \ {p}) := by
  let O : TopologicalSpace.Opens S := ⟨C, hC⟩
  have : PreconnectedSpace O := Subtype.preconnectedSpace hCc
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  have hfin : (Subtype.val ⁻¹' {p} : Set O).Finite :=
    (finite_singleton p).preimage Subtype.val_injective.injOn
  have h : IsPreconnected (Subtype.val ⁻¹' {p} : Set O)ᶜ := by
    rcases (Subtype.val ⁻¹' {p} : Set O)ᶜ.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact isPreconnected_empty
    · exact (isPathConnected_iff.2 ⟨⟨x, hx⟩, fun u hu v hv => Manifold.joinedIn_compl_finite hrank
        hfin hu hv (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)⟩).isConnected
          |>.isPreconnected
  have himg : Subtype.val '' (Subtype.val ⁻¹' {p} : Set O)ᶜ = C \ {p} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
    · rintro ⟨hz, hzp⟩; exact ⟨⟨z, hz⟩, hzp, rfl⟩
  rw [← himg]
  exact h.image _ continuous_subtype_val.continuousOn

/-- Mutually inverse maps of two levels, the identity far out, keep the ball of radius `80`. -/
theorem norm_le_of_inverse {E : Type*} [SeminormedAddCommGroup E] {f g : E → E} {P Q : Set E}
    (hinv : ∀ p ∈ P, g (f p) = p) (hmaps : ∀ p ∈ P, f p ∈ Q)
    (hg : ∀ p ∈ Q, 5000 ≤ ‖p‖ ^ 2 → g p = p) {p : E} (hp : p ∈ P) (hn : ‖p‖ ≤ 80) :
    ‖f p‖ ≤ 80 := by
  by_contra! h
  have h1 := hg _ (hmaps p hp) (by nlinarith)
  rw [hinv p hp] at h1
  exact absurd (h1 ▸ h) (not_lt.2 hn)

/-- A circle smoothly embedded in a surface, without a closed set, lies in the closure of the
complement of the two. -/
theorem sdiff_subset_closure_compl {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {A : Set S}
    (hA : IsClosed A) : range c \ A ⊆ closure (A ∪ range c)ᶜ := by
  intro y hy
  rw [mem_closure_iff_nhds]
  intro N hN
  set φ := chartAt ℂ y
  have hdense := Manifold.dense_compl_image_of_contMDiffOn (I := 𝓡 1)
    (φ.open_source.preimage hc.continuous)
    ((((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp hc.contMDiffOn fun u hu => hu).of_le
      (by simp)) : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℂ) 1 (φ ∘ c) (c ⁻¹' φ.source))
    (by simp [Complex.finrank_real_complex])
  set W := φ.source ∩ (interior N ∩ Aᶜ)
  have hW : IsOpen W := φ.open_source.inter (isOpen_interior.inter hA.isOpen_compl)
  obtain ⟨w, hw, hwc⟩ := hdense.inter_open_nonempty _
    (φ.isOpen_image_of_subset_source hW inter_subset_left)
    ⟨φ y, y, ⟨mem_chart_source ℂ y, mem_interior_iff_mem_nhds.2 hN, hy.2⟩, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨z, interior_subset hz.2.1, ?_⟩
  rintro (h | ⟨u, rfl⟩)
  · exact hz.2.2 h
  · exact hwc ⟨u, hz.1, rfl⟩

end FloerAnalysis.MOV

end
