/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowBand

/-!
# A moved leg beyond the band of its window

Once a moved leg has left the band of heights of its window it is on the side of its triangle and
runs away from the middle up to its level.  So between the band and any later height short of the
level it is one stretch.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsShownWindow.exists_stretch`: the stretch.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (stage state legHeight)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (isUpper)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {hr : Schedule W T l} {k : Fin l.length} {μ : Fin 4 → ℝ}
  {B : Coordinates.SpiderMove} {up : Fin 4 → Fin 3 → Bool} {right : Fin 4 → Fin 2 → Bool}
  {margin : ℝ} {low high : Fin 4 → ℝ} {small K : ℝ} {turnTime : Fin 4 → ℕ → ℝ} {b : ℝ}
  {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η δ ε : ℝ} {φ : ℝ × ℝ → ℝ} {L : Fin 4 → ℝ}
  {γ : Fin 4 → ℝ → ℝ × ℝ × ℝ}

/-- **Beyond the band of its window a leg is one stretch**: up to a parameter it is strictly inside
the band, from there its height runs away from the middle to beyond a twentieth of a flip. -/
theorem IsShownWindow.exists_stretch (hB : IsWindowMove hr k μ B)
    (hW : IsShownWindow hr k B S η δ ε φ L γ)
    (hT : IsWindowStaged l[k.1].order B up right margin low high small K turnTime b) (j : Fin 4) :
    ∃ u₁ ∈ Ico (12 / 17 : ℝ) 1,
      (∀ u ∈ Icc (0 : ℝ) u₁, |(γ j u).2.2 - (windowCentre n ε B).2| <
        (windowScale n ε).2 * (K * B.range)) ∧
      (∀ u ∈ Ioo u₁ 1, 0 < sense l[k.1] j * deriv (fun x => (γ j x).2.2) u) ∧
      (windowScale n ε).2 * (1 / (20 * l.length)) <
        sense l[k.1] j * ((γ j 1).2.2 - (windowCentre n ε B).2) := by
  set v := windowLine l[k.1].order B j
  have hp := hT.ratio.pass j
  have hξ := hB.range_pos
  have hH : 0 < |v.2.2| := by rw [abs_windowLine hB]; exact hB.height_pos
  set s₀ := K * B.range / |v.2.2|
  have hs₀ : high j * (stage B.forms B.ratio B.range 1).width ≤ s₀ :=
    le_of_forall_gt_imp_ge_of_dense fun s hs => hT.ratio.lt_stop j s ((div_lt_iff₀ hH).1 hs)
  have ht₁ : turnTime j 1 < s₀ := ((hp.time_mem 1 (by norm_num) rfl).2).trans_le hs₀
  have hstart : B.factor * (3 / 4) < turnTime j 1 :=
    (hT.ratio.start_lt j _ hT.start_le).trans_le (((hp.time_mem 3 (by norm_num) rfl).1).trans
      (((hp.time_mem 3 (by norm_num) rfl).2.trans hp.window_lt).le))
  have hs₀stop : s₀ ≤ windowStop B K := by
    rw [div_le_iff₀ hH, windowStop_mul hB K j]
    linarith [mul_pos (zero_lt_one.trans_le (hT.one_le_edge hξ)) hξ]
  set s₁ := (turnTime j 1 + s₀) / 2
  obtain ⟨u₁, hu₁, hsu₁⟩ := hT.exists_ray hB (s := s₁)
    ⟨by simp only [s₁]; linarith, by simp only [s₁]; linarith⟩
  have hs := windowScale_pos (n := n) hW.eps_lt
  obtain ⟨r, hS⟩ := hW.straightening
  have hcut := hW.cut_mem
  have hmono := strictMonoOn_squeezedShare hB.factor_mem
  refine ⟨u₁, ⟨hu₁.1, hu₁.2.trans_lt (by norm_num)⟩, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rcases le_or_gt u (12 / 17) with h | h
    · exact (hW.core_near hB hT ⟨hu.1, h⟩).2.trans_le
        (mul_le_mul_of_nonneg_left (hT.inner_le_edge hB).2 hs.2.le)
    · have hle : squeezedShare B.factor u ≤ s₁ := hsu₁ ▸ hmono.monotoneOn h.le hu₁.1 hu.2
      rw [hW.ray_eq hB hT ⟨h.le, hu.2.trans hu₁.2⟩
        (hle.trans (by simp only [s₁]; linarith))]
      simp only [add_sub_cancel_left, abs_mul, abs_of_pos hs.2]
      refine mul_lt_mul_of_pos_left (lt_of_not_ge fun hge => ?_) hs.2
      have hpos : 0 < squeezedShare B.factor u := by
        refine lt_of_le_of_lt ?_ (hmono self_mem_Ici h.le h)
        rw [squeezedShare_middle]
        exact mul_nonneg hB.factor_mem.1.le (by norm_num)
      have e := hp.row_top _ hpos ((hT.ratio.high_le_edge j).trans hge)
      change K * B.range ≤ |legHeight B.forms B.ratio B.range v _| at hge
      rw [e, abs_mul, abs_of_pos hpos, ← div_le_iff₀ hH] at hge
      linarith [show s₁ < s₀ by simp only [s₁]; linarith]
  · have hu' : 12 / 17 < u := hu₁.1.trans_lt hu.1
    rcases le_or_gt u (legCut δ) with h | h
    · rw [hW.deriv_height_spider ⟨by linarith, h⟩, sense,
        show outward (!isUpper (l[k.1].order.symm j)) = -outward (isUpper (l[k.1].order.symm j))
          by cases isUpper (l[k.1].order.symm j) <;> simp [outward], neg_mul, neg_pos]
      refine outward_mul_deriv_windowLeg_height_neg hB hS.contDiff hW.id_inner hW.near
        hW.height_ne hW.eta_le hW.eps_lt (hW.far j) ⟨hu', hu.2.le⟩ fun _ => hp.deriv_after _ ?_
      have := hmono hu₁.1 hu'.le hu.1
      rw [hsu₁] at this
      simp only [s₁] at this
      linarith
    · have e : (fun y => (γ j y).2.2) =ᶠ[𝓝 u] fun y =>
          (1 - ε - branchTime l[k.1] S l.length k.1 j δ (L j) y) / (1 - 2 * ε) := by
        filter_upwards [Ioo_mem_nhds h hu.2] with y hy
        exact hW.lane_height j y (Ioo_subset_Icc_self hy)
      rw [e.deriv_eq, deriv_div_const, deriv_const_sub, ← mul_div_assoc, mul_neg]
      exact div_pos (neg_pos.2 (deriv_branchTime_neg hS k.pos (hW.gap j) ⟨h.le, hu.2.le⟩))
        (by linarith [hW.eps_lt])
  · rw [hW.lane_height j 1 ⟨hcut.2.le, le_rfl⟩, branchTime_one hS.pos,
      show (windowCentre n ε B).2 = (1 - ε - windowTime l.length k 0) / (1 - 2 * ε) by
        show (Coordinates.screen n ε B.origin).2.2 = _
        rw [hB.origin_eq]
        rfl, ← sub_div, windowScale, one_div_mul_eq_div, ← mul_div_assoc]
    refine div_lt_div_of_pos_right ?_ (by linarith [hW.eps_lt])
    have hg := hW.gap j
    have hσ : sense l[k.1] j * sense l[k.1] j = 1 := by rw [← abs_mul_abs_self, abs_sense, one_mul]
    have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
    have e : sense l[k.1] j * (windowTime l.length k 0 - windowEdge l[k.1] l.length k.1 j) =
        MoveBall.rate / 12 / l.length := by
      rw [windowEdge, windowTime]
      simp only [Prod.snd_zero]
      field_simp
      linear_combination (8 * MoveBall.rate) * hσ
    have : 0 < MoveBall.rate / 12 / (l.length : ℝ) :=
      div_pos (by norm_num [MoveBall.rate]) hF
    have : 1 / (20 * (l.length : ℝ)) ≤ 1 / (8 * l.length) := by
      gcongr
      norm_num
    linarith

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
