/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Region

/-!
# Where the move of a segment goes

After the time `0` the moved points are inside the segment, with less weight than the point under
them; with their weights they are all points of the closed segment up to the weight there, each
once.  A moved point is on the boundary of the page inside the segment only if it never moved.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.gauge_movedPoint_lt`: moved points are inside.
* `FieldTheoryResults.PinchCollar.Segment.weight_lt_of_pos`: moving loses weight.
* `FieldTheoryResults.PinchCollar.Segment.movedPoint_injective`, `exists_movedPoint_eq`: the weights up to
  that of the point, each once.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (straighten mid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Segment

variable {n : ℕ} (s : Segment n)

/-- The core is inside the segment. -/
theorem gauge_lt_one_of_core {v : ℂ} (h : s.rect v ≤ s.core) : s.gauge v < 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [s.isSize_gauge.map_zero]
    exact one_pos
  · exact (s.gauge_lt_rect hv).trans_le (h.trans s.core_mem.2.le)

/-- **After the time `0` a moved point is inside the segment.** -/
theorem gauge_movedPoint_lt (x : {x : page n // s.gauge (s.coord x) ≤ 1}) {σ : Icc (0 : ℝ) 1}
    (hσ : 0 < (σ : ℝ)) : s.gauge (s.coord (s.movedPoint (x, σ))) < 1 := by
  obtain ⟨h₀, h₁⟩ := s.core_mem
  rw [s.coord_movedPoint]
  dsimp only
  rcases le_or_gt (s.rect (s.coord x.1)) s.core with h | h
  · rw [radialPush_of_le h₀ h]
    exact s.gauge_lt_one_of_core h
  · have hv : s.coord x.1 ≠ 0 := fun e => by rw [e, s.isSize_rect.map_zero] at h; linarith
    have hlt := radialFactor_lt_one s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁ h
      ⟨hσ, σ.2.2⟩
    have hp := (radialFactor_mem s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁
      (s.coord x.1) σ.2).1
    rw [radialPush, s.isSize_gauge.smul _ hp.le]
    exact (mul_lt_of_lt_one_left (s.isSize_gauge.pos _ hv) hlt).trans_le x.2

/-- The depth on the closed segment by the level. -/
theorem depth_eq_of_gauge_le {x : page n} (hx : s.gauge (s.coord x) ≤ 1) :
    s.depth x = 1 / 4 * (1 - s.level x) :=
  congrArg (1 / 4 * ·) (max_eq_right (sub_nonneg.2 (((s.level_lt_one_iff [] x).2.1).2 hx)))

/-- **Moving loses weight**: after the time `0` less is left than there is at the moved point. -/
theorem weight_lt_of_pos (x : {x : page n // s.gauge (s.coord x) ≤ 1}) {σ : Icc (0 : ℝ) 1}
    (hσ : 0 < (σ : ℝ)) :
    (1 - (σ : ℝ)) * (1 - s.level x.1) < 1 - s.level (s.movedPoint (x, σ)) := by
  obtain ⟨h₀, h₁⟩ := s.core_mem
  rw [level, level, s.coord_movedPoint]
  dsimp only
  set v := s.coord x.1
  rcases le_or_gt (s.rect v) s.core with h | h
  · rw [radialPush_of_le h₀ h, radialLevel_of_le h]
    linarith
  have hv : v ≠ 0 := fun e => by rw [e, s.isSize_rect.map_zero] at h; linarith
  have e := size_radialPush_sub s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁ h.le
    σ.2
  set P := radialPush s.core s.rect s.gauge σ v
  have hp : ¬s.rect P ≤ s.core := fun hle => h.not_ge ((s.rect_radialPush_le_iff σ.2).1 hle)
  have eP := radialLevel_mul s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁
    (not_le.1 hp).le
  have hC : 1 < s.rect v / s.gauge v :=
    (one_lt_div (s.isSize_gauge.pos v hv)).2 (s.gauge_lt_rect hv)
  have hsame : s.rect P / s.gauge P = s.rect v / s.gauge v := by
    obtain ⟨hq, -⟩ := radialFactor_mem s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁
      v σ.2
    rw [show P = _ • v from rfl, s.isSize_rect.smul _ hq.le, s.isSize_gauge.smul _ hq.le,
      mul_div_mul_left _ _ hq.ne']
  rw [hsame, e] at eP
  have hl := radialLevel_nonneg s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁ v
  have hl1 : radialLevel s.core s.rect s.gauge v ≤ 1 :=
    (radialLevel_le_one_iff s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁ v).1.2 x.2
  generalize radialLevel s.core s.rect s.gauge v = l at eP hl hl1
  generalize radialLevel s.core s.rect s.gauge P = l' at eP
  generalize s.rect v / s.gauge v = C at eP hC
  have hd : 0 < C - s.core := by linarith
  refine lt_of_mul_lt_mul_right (a := C - s.core) ?_ hd.le
  rw [sub_mul (1 : ℝ) l', eP]
  nlinarith [mul_pos hσ (show 0 < l * (C - 1) + (1 - l) * (C - s.core) by
    rcases hl1.lt_or_eq with hl1 | rfl
    · have := mul_nonneg hl (show (0 : ℝ) ≤ C - 1 by linarith)
      have := mul_pos (sub_pos.2 hl1) hd
      linarith
    · linarith)]

/-- Moved points with the weight that is left are different. -/
theorem movedPoint_injective {x x' : {x : page n // s.gauge (s.coord x) ≤ 1}}
    {σ σ' : Icc (0 : ℝ) 1} (h : s.movedPoint (x, σ) = s.movedPoint (x', σ'))
    (hw : (1 - (σ : ℝ)) * s.depth x.1 = (1 - (σ' : ℝ)) * s.depth x'.1) : x = x' ∧ σ = σ' := by
  obtain ⟨hx, hσ⟩ := radialPush_injective s.isSize_rect s.isSize_gauge
    (fun _ => s.gauge_lt_rect) s.core_mem.1 s.core_mem.2 x.2 x'.2 σ.2 σ'.2
    ((s.coord_movedPoint (x, σ)).symm.trans
      ((congrArg s.coord h).trans (s.coord_movedPoint (x', σ')))) (by
      rw [s.depth_eq_of_gauge_le x.2, s.depth_eq_of_gauge_le x'.2] at hw
      unfold level at hw
      linarith)
  exact ⟨Subtype.ext (s.coord_injective hx), Subtype.ext hσ⟩

/-- A place of the unit of the segment with its holes left out is a point of the page. -/
theorem straighten_mem_page {v : ℂ} (hv : s.gauge v ≤ 1)
    (hh : ∀ k : Fin n, ‖straighten n ((s.centre : ℂ) + v) - k.val‖ < 1 / 20 →
      s.rect v ≤ s.core → False) : straighten n ((s.centre : ℂ) + v) ∈ page n := by
  refine ⟨(Model.norm_straighten_add_nine_le_iff n _).1.2 ?_, fun k => not_lt.1 fun hk => ?_⟩
  · exact s.hexSize_le_one.1 hv
  · have hfix : straighten n (straighten n ((s.centre : ℂ) + v)) =
        straighten n ((s.centre : ℂ) + v) :=
      Model.straighten_of_near (c := slots n) isCentres_slots (k := k) (by
        show ‖_ - ((k : ℕ) : ℂ)‖ ≤ _
        linarith)
    rw [Model.straighten_injective n hfix] at hk
    have hk' : ‖((s.centre : ℂ) + v) - (k : ℕ)‖ ≤ 1 / 10 := by linarith
    by_cases hks : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size
    · have hr := s.rect_le_core hks.1 hks.2 hk'
      rw [add_sub_cancel_left] at hr
      exact hh k (by rwa [Model.straighten_injective n hfix]) hr
    · have := s.one_lt_gauge_of_slot k.isLt (by omega) hk'
      rw [add_sub_cancel_left] at this
      linarith

/-- **Every weight up to that of a point of the closed segment is reached there.** -/
theorem exists_movedPoint_eq {y : page n} (hy : s.gauge (s.coord y) ≤ 1) {m : ℝ} (hm₀ : 0 ≤ m)
    (hm : m ≤ s.depth y) : ∃ (x : {x : page n // s.gauge (s.coord x) ≤ 1}) (σ : Icc (0 : ℝ) 1),
      s.movedPoint (x, σ) = y ∧ (1 - (σ : ℝ)) * s.depth x.1 = m := by
  obtain ⟨h₀, h₁⟩ := s.core_mem
  rw [s.depth_eq_of_gauge_le hy, level] at hm
  obtain ⟨t, ht, v, hv, hpush, hw⟩ := exists_radialPush_eq s.isSize_rect s.isSize_gauge
    (fun _ => s.gauge_lt_rect) h₀ h₁ hy (m := 4 * m) (by linarith) (by linarith)
  have hmem : straighten n ((s.centre : ℂ) + v) ∈ page n :=
    s.straighten_mem_page hv fun k hk hcore => by
      have := y.2.2 k
      rw [← s.straighten_coord y, ← hpush, radialPush_of_le h₀ hcore] at this
      linarith
  have hc : s.coord (⟨_, hmem⟩ : page n) = v := by
    rw [coord, Model.flatten_straighten, add_sub_cancel_left]
  refine ⟨⟨⟨_, hmem⟩, by rwa [hc]⟩, ⟨t, ht⟩, s.coord_injective ?_, ?_⟩
  · rw [s.coord_movedPoint]
    dsimp only
    rw [hc, hpush]
  · rw [s.depth_eq_of_gauge_le (by rwa [hc]), level, hc]
    dsimp only
    linarith

end Segment

end FieldTheoryResults.PinchCollar

end
