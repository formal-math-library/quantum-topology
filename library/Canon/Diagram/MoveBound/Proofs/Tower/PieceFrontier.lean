/-
The frontier of a piece on the links of the cusps.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspRescale
import Canon.Lemmas.LowDimensionalTopology.Tower.TruncatedQuotient

/-!
# The frontier on the links

The links of two cusp vertices are disjoint and together they are the points of the truncated
model at which a cusp weighs one half.  So a map that takes the boundary tori bijectively onto the
links, one torus for each cusp vertex, is injective on the whole frontier and has this set as
image.

## Main results

* `LowDimensionalTopology.Tower.bijOn_iUnion_links`: the map on the frontier.
-/

open Set Pointwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G : Type*} [Group G] {L : Set (Set G)} [Fintype (ChainOrbit L)]

/-- Two cusp vertices do not both weigh at a point. -/
theorem IsLabelFamily.eq_of_pos (hL : IsLabelFamily L) {y : ChainOrbit L → ℝ}
    (hy : y ∈ (chainComplex L).stdRealization) {v w : ChainOrbit L} (hv : IsCuspVertex v)
    (hw : IsCuspVertex w) (hyv : y v ≠ 0) (hyw : y w ≠ 0) : v = w := by
  obtain ⟨s, hs, -, hzero⟩ := mem_iUnion₂.1 hy
  exact hL.eq_of_isCuspVertex hs (by_contra fun hn => hyv (hzero v hn))
    (by_contra fun hn => hyw (hzero w hn)) hv hw

/-- **The frontier goes to the links.**  If the tori go bijectively onto the links of the cusp
vertices, the map is injective on their union and its image is where some cusp weighs one half. -/
theorem bijOn_iUnion_links (hL : IsLabelFamily L) {κ α : Type*}
    (e : κ ≃ {v : ChainOrbit L // IsCuspVertex v}) {T : κ → Set α} {F : α → ChainOrbit L → ℝ}
    (hF : ∀ i, BijOn F (T i) (cuspLink (chainComplex L) (e i).1 (1 / 2))) :
    InjOn F (⋃ i, T i) ∧
      F '' (⋃ i, T i) =
        Subtype.val '' {y : truncatedModel L | ∃ v, IsCuspVertex v ∧ y.1 v = 1 / 2} := by
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun x hx x' hx' he => ?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    obtain ⟨hy, hyi⟩ := (hF i).mapsTo hi
    obtain ⟨-, hyj⟩ := (hF j).mapsTo hj
    rw [← he] at hyj
    obtain rfl : i = j := e.injective (Subtype.ext
      (hL.eq_of_pos hy (e i).2 (e j).2 (hyi.trans_ne hne) (hyj.trans_ne hne)))
    exact (hF i).injOn hi hj he
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨hy, hyi⟩ := (hF i).mapsTo hi
    refine ⟨⟨F x, hy, fun v hv => ?_⟩, ⟨(e i).1, (e i).2, hyi⟩, rfl⟩
    rcases eq_or_ne (F x v) 0 with h0 | h0
    · rw [h0]; norm_num
    · rw [hL.eq_of_pos hy hv (e i).2 h0 (hyi.trans_ne hne), hyi]
  · rintro _ ⟨y, ⟨v, hv, hyv⟩, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
    obtain ⟨x, hx, hxy⟩ := (hF i).surjOn (show y.1 ∈ cuspLink (chainComplex L) (e i).1 (1 / 2) from
      ⟨y.2.1, by rw [mem_ofPred_eq, hi]; exact hyv⟩)
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, hxy⟩

end LowDimensionalTopology.Tower
