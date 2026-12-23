/-
The figure of a set near the edges of the rectangle of a chart of a half disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfChart

/-!
# The edges of the rectangle of a chart of a half disc

A set which keeps away from the gap and the figure below the line do not meet the sides of the
rectangle, and near the top the set consists of the verticals over the places of its graphs.

## Main results

* `DefectTQFT.FRS.HalfChart.mem_Ioo_of_figure`, `DefectTQFT.FRS.HalfChart.mem_iff_top`.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.HalfChart

open Net (Plane)

variable {c : Plane} {r₁ σ : ℝ} (H : HalfChart c r₁ σ) {G : Set Plane} {q : ℝ × ℝ}

/-- The figure does not meet the sides of the rectangle. -/
theorem mem_Ioo_of_figure {rb θ τ L₀ : ℝ}
    (hbound : ∀ v t, v < 0 → t < 1 →
      discMap c r₁ (σ * (Real.pi / 2)) σ ((1 - t) ^ 2 * v, t) ∈ G →
        1 - t ≤ L₀ ∧ -v * (1 - t) ^ 2 ≤ L₀)
    (hlong : 2 * L₀ < H.left) (hleft : ∀ t, H.shear (-H.left) t = -H.left)
    (hv₁τ : θ * τ < 2 * r₁ * H.v₁) (hq : q ∈ columnRect)
    (hfig : (0 ≤ H.toFun q 0 ∧ H.toFun q ∈ G) ∨ H.toFun q ∈ foldBand c rb θ τ) :
    q.1 ∈ Ioo (0 : ℝ) 1 := by
  have hr := H.radius_pos
  have hqU := H.columnRect_subset hq
  refine ⟨lt_of_le_of_ne hq.1.1 fun h => ?_, lt_of_le_of_ne hq.1.2 fun h => ?_⟩
  · have hxl : q.1 < H.line := h ▸ H.line_mem.1
    rcases hfig with ⟨-, hqG⟩ | hband'
    · obtain ⟨-, hlt, he⟩ := H.apply_left hqU hxl.le
      obtain ⟨-, h2⟩ := hbound _ _ (hlt hxl) (H.height_lt hqU).2.1 (he ▸ hqG)
      rw [← h, H.place_ends.1, hleft, neg_neg] at h2
      have ht := (H.height_lt hqU).1
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by linarith [H.bend.δ_le] : 3 / 4 ≤ 1 - (H.coord q).2) 2) H.left_pos.le, H.left_pos]
    · exact absurd hband'.1 ((H.apply_sides hqU).1 hxl).le.not_gt
  · have hxl : H.line < q.1 := h.symm ▸ H.line_mem.2
    rcases hfig with ⟨h0, -⟩ | ⟨-, hz | ⟨hz, -⟩⟩
    · exact absurd ((H.apply_sides hqU).2.2 hxl) h0.not_gt
    · have := (H.axis hqU hxl hq.2.1 hz).2
      rw [h, H.place_ends.2] at this
      linarith [H.room_pos]
    · have h1 := (H.bend.fst_mem (p := (H.place q.1, q.2))
        ⟨hqU.1.2.1.le, hqU.1.2.2.le⟩).1.1
      have hpl : H.place q.1 = H.w + H.room := by rw [h]; exact H.place_ends.2
      have hge : H.v₁ ≤ (H.coord q).1 := by
        show H.v₁ ≤ (bendMap _ _ _ _ _ (H.place q.1, q.2)).1
        linarith [H.room_pos, H.bend.v₁_lt, H.bend.v₂_lt, H.bend.δ_small]
      rw [H.apply_right_zero hqU hxl.le, halfShape_of_ge H.bend.v₁_pos hge] at hz
      linarith [mul_le_mul_of_nonneg_left hge (mul_pos two_pos hr).le]

/-- Near the top the set is on the circle's side and consists of verticals. -/
theorem mem_iff_top {r₀ δc κ : ℝ} {n : ℕ} {b : Fin n → ℝ} {h : Fin n → ℝ → ℝ} {a : Fin n → ℝ}
    (hgraphs : ∀ v t, v < 0 → |t| < δc →
      (discMap c r₁ (σ * (Real.pi / 2)) σ ((1 - t) ^ 2 * v, t) ∈ G ↔ ∃ i, v = h i t))
    (hstraight : ∀ i t, |t| ≤ κ → H.shear (b i) t = h i t) (hpa : ∀ i, H.place (a i) = b i)
    (hκc : κ < δc) (hδκ : 2 * H.shift < κ)
    (hin : max r₀ 0 ^ 2 < r₁ ^ 2 * (1 - 16 * H.shift)) (hq : q ∈ columnRect)
    (hε : 3 / 4 ≤ q.2) (hx : q.1 < H.line) :
    r₀ < dist (H.toFun q) c ∧ (H.toFun q ∈ G ↔ q.1 ∈ range a) := by
  have hσ := H.sign
  have hδ := H.bend.δ_pos
  have hqU := H.columnRect_subset hq
  have hTq : (H.coord q).2 = H.shift * (q.2 - 1) :=
    bendMap_snd_of_ge (p := (H.place q.1, q.2)) (show 3 / 4 ≤ q.2 by linarith)
  have habs : |(H.coord q).2| ≤ H.shift := by
    rw [hTq, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 ⟨by linarith, by linarith [hq.2.2]⟩)
  obtain ⟨-, hlt, he⟩ := H.apply_left hqU hx.le
  rw [he]
  refine ⟨?_, ?_⟩
  · have h3 := (dist_sq_discMap_mem (c := c) (r := r₁) (φ := σ * (Real.pi / 2)) hσ
      (w := ((1 - (H.coord q).2) ^ 2 * H.shear (H.place q.1) (H.coord q).2, (H.coord q).2))
      (by linarith [H.bend.δ_le])).1
    exact (le_max_left r₀ 0).trans_lt ((pow_lt_pow_iff_left₀ (le_max_right _ _) dist_nonneg
      two_ne_zero).1 (hin.trans_le (le_trans (by gcongr) h3)))
  · rw [hgraphs _ _ (hlt hx) (by linarith)]
    constructor
    · rintro ⟨i, hi⟩
      rw [← hstraight i _ (by linarith)] at hi
      exact ⟨i, H.strictMono_place.injective
        ((hpa i).trans ((H.shear_deriv _).1.injective hi).symm)⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← hi, hpa, hstraight i _ (by linarith)]⟩

end DefectTQFT.FRS.HalfChart

end
