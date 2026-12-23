import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# Bands glued from closed parts

Let a property of a point and a width pass to smaller widths.  A point has a band when some
positive width has the property at all nearby points.  Bands over finitely many closed parts, on
each of which they are read through an embedded space, give a band over their union.

## Main results

* `CobordismSingularities.Excision.exists_band_of_closed_cover`: bands from closed parts.
* `CobordismSingularities.Excision.exists_band_range`: a band read through an embedded space.
-/

open Filter Set
open scoped Topology

namespace CobordismSingularities.Excision

variable {Q Q' : Type*} [TopologicalSpace Q] [TopologicalSpace Q'] {Φ : Q → ℝ → Prop}

/-- A band in an embedded space is a band at the nearby points of its range. -/
theorem exists_band_range {f : Q' → Q} (hf : Topology.IsInducing f) {q' : Q'}
    (h : ∃ c > 0, ∀ᶠ z in 𝓝 q', Φ (f z) c) :
    ∃ c > 0, ∀ᶠ z in 𝓝 (f q'), z ∈ range f → Φ z c := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [hf.nhds_eq_comap] at hev
  filter_upwards [eventually_comap.1 hev] with z hz ⟨w, hw⟩
  exact hw ▸ hz w hw

/-- **Bands from closed parts.** A point has a band over a set covered near it by finitely many
closed parts when it has one over each of these parts which contains it. -/
theorem exists_band_of_closed_cover {ι : Type*} (J : Finset ι)
    (hmono : ∀ z c c', c' ≤ c → Φ z c → Φ z c') {C : ι → Set Q} (hC : ∀ j ∈ J, IsClosed (C j))
    {S : Set Q} {q : Q} (hcov : ∀ᶠ z in 𝓝 q, z ∈ S → ∃ j ∈ J, z ∈ C j)
    (h : ∀ j ∈ J, q ∈ C j → ∃ c > 0, ∀ᶠ z in 𝓝 q, z ∈ C j → Φ z c) :
    ∃ c > 0, ∀ᶠ z in 𝓝 q, z ∈ S → Φ z c := by
  have key : ∀ j ∈ J, ∃ c > 0, ∀ᶠ z in 𝓝 q, z ∈ C j → Φ z c := fun j hj ↦ by
    by_cases hq : q ∈ C j
    · exact h j hj hq
    · exact ⟨1, one_pos,
        ((hC j hj).isOpen_compl.eventually_mem hq).mono fun z hz hzC ↦ absurd hzC hz⟩
  choose! c hc hev using key
  obtain ⟨c₀, hc₀, hle⟩ : ∃ c₀ > 0, ∀ j ∈ J, c₀ ≤ c j := by
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨j, hj, hmin⟩ := J.exists_min_image c hne
      exact ⟨c j, hc j hj, hmin⟩
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hcov, J.eventually_all.2 hev] with z hz hall hzS
  obtain ⟨j, hj, hzj⟩ := hz hzS
  exact hmono z _ _ (hle j hj) (hall j hj hzj)

end CobordismSingularities.Excision
