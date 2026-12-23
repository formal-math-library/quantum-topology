/-
The circles formed at the seam of two stacked straight cubes, and their framings.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedPieces

/-!
# The seam of two stacked cubes

A bottom arc of the upper tangle and the top arc of the lower one over the same points continue
each other as tubes when both are straight of the same speed, and their framings when these are
constant near the ends.

## Main results

* `FiniteTypeFoundations.continues_seam`: the tubes continue each other.
* `FiniteTypeFoundations.endClamp`, `FiniteTypeFoundations.continues_endClamp`: the framings.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {h g f : ℕ}

/-- **Straight tubes continue each other across the seam.** -/
theorem continues_seam {KA : ArcIndex h g → ℝ × ℂ → Space} {KB : ArcIndex g f → ℝ × ℂ → Space}
    {cA : ArcIndex h g → ℝ} {cB : ArcIndex g f → ℝ} {δA δB δ : ℝ}
    (hA : TubesStraight KA cA δA) (hB : TubesStraight KB cB δB) (j : Fin g)
    (hc : cA (Sum.inr j) = cB (Sum.inl j)) (h0 : 0 < δ) (h1 : δ ≤ δA) (h2 : δ ≤ δB)
    (h3 : δ ≤ 1 / 2) :
    Continues (upperHalf ∘ KA (Sum.inr j)) (lowerHalf ∘ KB (Sum.inl j)) δ := by
  refine ⟨h0, h3, fun t w ht => ?_⟩
  obtain ⟨hA0, hA1⟩ := hA (Sum.inr j) w t (ht.trans_le h1)
  obtain ⟨hB0, hB1⟩ := hB (Sum.inl j) w t (ht.trans_le h2)
  have e0 := upperHalf_flatEnd_inr (g := g) (f := f) (n := h) j false w
  have e1 := upperHalf_flatEnd_inr (g := g) (f := f) (n := h) j true w
  simp only [Function.comp_apply, hA0, hA1, hB0, hB1, hc, upperHalf_eq_halfMap,
    lowerHalf_eq_halfMap, halfMap_eq, map_sub, map_add] at e0 e1 ⊢
  have hi : halveHeight ((cB (Sum.inl j) * t) • inward (Sum.inr j : ArcIndex h g)) =
      -halveHeight ((cB (Sum.inl j) * t) • inward (Sum.inl j : ArcIndex g f)) := by
    rw [← map_neg, ← smul_neg]
    congr 2
    ext i
    fin_cases i <;> simp [inward, ArcIndex.isTop, faceHeight]
  rw [hi]
  constructor
  · rw [sub_neg_eq_add, add_right_comm _ (halveHeight _) !₂[(0 : ℝ), 0, 1 / 2], e1,
      add_right_comm]
    rfl
  · rw [sub_eq_add_neg, add_right_comm _ (-halveHeight _) !₂[(0 : ℝ), 0, -1 / 2],
      show (!₂[(0 : ℝ), 0, -1 / 2]) = !₂[(0 : ℝ), 0, (-1) / 2] from rfl]
    simp only [Bool.not_false] at e0
    rw [← e0]
    abel

/-- A field along an arc, continued by the end vector beyond the ends. -/
def endClamp (u : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  if p.1 ∈ Icc (0 : ℝ) 1 then u p.1 else (0, -1, 0)

theorem endClamp_of_mem (u : ℝ → ℝ × ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    endClamp u (t, w) = u t := if_pos ht

variable {u v : ℝ → ℝ × ℝ × ℝ} {δ : ℝ}

/-- A field which is the end vector near the ends is continued by it. -/
theorem endClamp_eq_end (hu : ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → u t = (0, -1, 0))
    (p : ℝ × ℂ) (hp : p.1 < δ ∨ 1 - δ < p.1) : endClamp u p = (0, -1, 0) := by
  by_cases hm : p.1 ∈ Icc (0 : ℝ) 1
  · rw [endClamp, if_pos hm, hu _ hm hp]
  · rw [endClamp, if_neg hm]

theorem contDiff_endClamp (hus : ContDiff ℝ ∞ u) (hδ : 0 < δ)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → u t = (0, -1, 0)) :
    ContDiff ℝ ∞ (endClamp u) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hm : p.1 ∈ Ioo (0 : ℝ) 1
  · refine (hus.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hm] with q hq
    exact if_pos (Ioo_subset_Icc_self hq)
  · refine (contDiffAt_const (c := ((0, -1, 0) : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
    have hp : p ∈ Prod.fst ⁻¹' (Iio δ ∪ Ioi (1 - δ)) := by
      rcases not_and_or.1 hm with hm | hm
      · exact .inl ((not_lt.1 hm).trans_lt hδ)
      · exact .inr (show 1 - δ < p.1 by linarith [not_lt.1 hm])
    filter_upwards [((isOpen_Iio.union isOpen_Ioi).preimage continuous_fst).mem_nhds hp] with q hq
    exact endClamp_eq_end hu q hq

/-- **Framings constant near the ends continue each other.** -/
theorem continues_endClamp (h0 : 0 < δ) (h3 : δ ≤ 1 / 2)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → u t = (0, -1, 0))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → v t = (0, -1, 0)) :
    Continues (endClamp u) (endClamp v) δ := by
  refine ⟨h0, h3, fun t w ht => ?_⟩
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  rw [endClamp_eq_end hu (1 + t, w) (.inr (show 1 - δ < 1 + t by linarith)),
    endClamp_eq_end hv (t, w) (.inl ht2), endClamp_eq_end hu (t, w) (.inl ht2),
    endClamp_eq_end hv (1 + t, w) (.inr (show 1 - δ < 1 + t by linarith))]
  exact ⟨rfl, rfl⟩

end FiniteTypeFoundations

end
