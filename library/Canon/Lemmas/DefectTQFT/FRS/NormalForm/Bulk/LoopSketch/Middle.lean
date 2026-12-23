/-
The middle levels of a sheared loop.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.PartBands

/-!
# The middle levels of a loop

Between the levels `11 / 10` and `5 / 2` of the disc a sheared loop consists of two arcs of the
circle of radius `31 / 10`, one of each side; so the rays of slope `± 59 / 100` meet it there only.

## Main results

* `DefectTQFT.FRS.IsLoopShear.ribbon_middle`, `DefectTQFT.FRS.IsLoopShear.coupon_middle`: the
  middle levels.
* `DefectTQFT.FRS.middle_of_slope`: points of the rays outside the radius `293 / 100` are in the
  middle levels.
-/

open Set Real Clasper
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS

/-- A point of slope `± 59 / 100` upwards between the bands is in the middle levels. -/
theorem middle_of_slope {w : ℝ × ℝ} (hv : w.2 = 59 / 100 * |w.1|)
    (h : w.1 ^ 2 + w.2 ^ 2 ∈ Ioo ((293 / 100) ^ 2 : ℝ) ((46 / 10) ^ 2)) :
    w.2 ∈ Ioo (11 / 10 : ℝ) (5 / 2) := by
  have h0 := abs_nonneg w.1
  rw [← sq_abs w.1, hv] at h
  rw [hv]
  constructor <;> nlinarith [h.1, h.2]

namespace IsLoopShear

variable {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} (hφ : IsLoopShear φ)

include hφ

/-- From the level `1` on the shear keeps the points. -/
theorem apply_of_one_le {p : ℝ × ℝ} (h : 1 ≤ p.2) : φ.toFun 1 p = p :=
  φ.fixed 1 p fun hs => absurd (hφ.support hs).2.2 (by linarith [chartEps_pos])

/-- A point which is carried to the middle levels is one there. -/
theorem one_le_of_middle {p : ℝ × ℝ} (hp : 1 - 6 * chartEps ≤ p.2)
    (h : 11 / 10 < (φ.toFun 1 (unbend (warp p))).2) : 1 ≤ p.2 := by
  by_contra hn
  have := hφ.mem_of_mem (unbend (warp p)).1 p.2 ⟨hp, (not_le.1 hn).le⟩
  rw [show ((unbend (warp p)).1, p.2) = unbend (warp p) from rfl] at this
  linarith [this.2]

/-- **In the middle levels the ribbons are the two arcs of the circle.** -/
theorem ribbon_middle {r : LoopRibbon} (hr : r ∈ LoopRibbon.loop) {y : ℝ}
    (hy : y ∈ Icc r.loopStart r.levels.2)
    (h : (φ.toFun 1 (unbend (warp (r.place y, y)))).2 ∈ Ioo (11 / 10 : ℝ) (5 / 2)) :
    y ∈ Ioo (11 / 10 : ℝ) (5 / 2) ∧
      (r = .armLeft ∧ φ.toFun 1 (unbend (warp (r.place y, y))) = (-√(961 / 100 - y ^ 2), y) ∨
        r = .armRight ∧ φ.toFun 1 (unbend (warp (r.place y, y))) = (√(961 / 100 - y ^ 2), y)) := by
  have hlo : 1 - 6 * chartEps ≤ y := (LoopRibbon.loopStart_spec hr).2.2.1.trans hy.1
  have h1 := hφ.one_le_of_middle (p := (r.place y, y)) hlo h.1
  rw [unbend_warp_of_one_le h1, hφ.apply_of_one_le (by exact h1)] at h ⊢
  refine ⟨h, ?_⟩
  have hw : loopWidth y = √(961 / 100 - y ^ 2) := by
    rw [loopWidth_circle h.1.le (by linarith [h.2])]
    norm_num
  rcases r with b | _ | _ | _ | _ | _ | _
  case armLeft => exact Or.inl ⟨rfl, by simp [LoopRibbon.place, hw]⟩
  case armRight => exact Or.inr ⟨rfl, by simp [LoopRibbon.place, hw]⟩
  all_goals
    exfalso
    simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc] at hy
    linarith [hy.1, h.2]

/-- **In the middle levels there is no coupon of the loop.** -/
theorem coupon_middle {c : LoopCoupon} (hc : c ∈ LoopCoupon.loop) {p : ℝ × ℝ}
    (hy : p.2 ∈ Icc c.rect.2.1 c.rect.2.2) :
    (φ.toFun 1 (unbend (warp p))).2 ∉ Ioo (11 / 10 : ℝ) (5 / 2) := by
  intro h
  have h1 := hφ.one_le_of_middle ((LoopCoupon.rect_mem_loop hc).1.trans hy.1) h.1
  rw [unbend_warp_of_one_le (x := p.1) h1, hφ.apply_of_one_le (by exact h1)] at h
  have := chartEps_pos
  rcases c with b | _ | _ | _ | _ | _
  case base => exact absurd rfl (hc b)
  all_goals
    simp only [LoopCoupon.rect, mem_Icc] at hy
    linarith [h.1, h.2, hy.1, hy.2]

end IsLoopShear

end DefectTQFT.FRS

end
