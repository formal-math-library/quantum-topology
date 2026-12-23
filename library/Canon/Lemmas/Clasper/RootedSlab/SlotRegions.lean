/-
The plane regions of the three slots of a node, one against the other.
-/
import Canon.Lemmas.Clasper.RootedSlab.RootRing
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel

/-!
# The slots of a node in the plane

The disc and the band at one slot of a node lie away from the bands at the other two.

## Main results

* `Clasper.RootedSlab.re_le_of_slotCoord`: the discs and bands at the slots `1` and `2` are
  short of `8/5`.
* `Clasper.RootedSlab.slotCoord_notMem_band`, `band_subset_outer_slot`: the regions apart.
* `Clasper.RootedSlab.slotRot_notMem_edgeSupport`: the slots apart from the edge into the node.
-/

open Set Metric
open scoped ComplexConjugate

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-- The disc and the band at the slot `1` or `2` lie short of `8/5`. -/
theorem re_le_of_slotCoord {k : Fin 3} (hk : k ≠ 0) {ζ : ℂ}
    (h : ‖slotCoord k ζ - 1‖ ≤ 21 / 10 ∨ slotCoord k ζ ∈ band) : ζ.re ≤ 8 / 5 := by
  rw [← slotCoord_zero ζ]
  rcases h with h | h
  · exact re_slotCoord_le_of_norm hk h
  · have := re_slotCoord_le_of_bandAt hk (k := 0) (ζ := ζ)
      (by rw [bandAt_eq_one h]; exact one_ne_zero)
    linarith

/-- The band at one slot misses that at another. -/
theorem slotCoord_notMem_band {j k : Fin 3} (hjk : j ≠ k) {ζ : ℂ}
    (h : slotCoord j ζ ∈ band) : slotCoord k ζ ∉ band := fun hk => by
  have := bandAt_eq_zero_of_bandAt hjk (by rw [bandAt_eq_one hk]; exact one_ne_zero)
  rw [bandAt_eq_one h] at this
  exact one_ne_zero this

/-- The band at one slot lies outside the disc and the band at another. -/
theorem band_subset_outer_slot {j k : Fin 3} (hjk : j ≠ k) {ζ : ℂ}
    (h : slotCoord j ζ ∈ band) : slotCoord k ζ ∈ outer := by
  refine ⟨?_, slotCoord_notMem_band hjk h⟩
  by_contra hk
  have := re_slotCoord_le_of_norm hjk.symm (not_lt.1 hk)
  linarith [h.1]

/-- The disc and the band at the slot `k` lie in the contents of the node, and a point outside
the contents is outside both. -/
theorem slotCoord_mem_outer {k : Fin 3} {ζ : ℂ}
    (h : slotCoord k ζ ∉ closedBall (1 : ℂ) (21 / 10) ∪ band) : slotCoord k ζ ∈ outer := by
  rw [mem_union, not_or, mem_closedBall, not_le, dist_eq_norm] at h
  exact h

/-- What a node carries at the slot `1` or `2` misses the support of the edge into it. -/
theorem slotRot_notMem_edgeSupport {k : Fin 3} (hk : k ≠ 0) {q : ℝ × ℂ}
    (hq : q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) : slotRot k q ∉ edgeSupport := by
  rintro (hm | hm)
  · rcases hq with hq | ⟨-, hq⟩
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hq
      obtain ⟨⟨s, v⟩, ⟨-, hv⟩, e⟩ := hm
      refine slotRot_stdTube_ne_of_ne (Ne.symm hk) s t (w := v) (w' := w) ?_ ?_
        (by rwa [slotRot_zero])
      · exact (mem_closedBall_zero_iff.1 hv).trans (by norm_num)
      · exact (mem_closedBall_zero_iff.1 hw).trans (by norm_num)
    · have h1 := (tube_slot_spec (k := 0) hm).2.2.1
      rw [slotRot_zero] at h1
      have h2 := ringAt_eq_zero_of_bandAt hk.symm (ζ := (slotRot k q).2)
        (by rw [bandAt_eq_one (by rwa [slotCoord_slotRot])]; exact one_ne_zero)
      rw [h2] at h1
      exact zero_ne_one h1
  · have hre : (slotRot k q).2.re ≤ 8 / 5 := by
      refine re_le_of_slotCoord hk ?_
      rw [slotCoord_slotRot]
      exact hq.imp (fun h => (tubeRegion_bounds h).2.2.trans (by norm_num)) And.right
    rw [mem_flip_image] at hm
    have h1 := (Complex.re_le_norm _).trans hm.2
    rw [Complex.sub_re, Complex.one_re, stdFlip_false_re] at h1
    linarith

end Clasper.RootedSlab
