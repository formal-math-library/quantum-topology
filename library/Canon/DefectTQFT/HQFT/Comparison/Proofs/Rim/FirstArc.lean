/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.LowerSheet

/-!
# Round the first arc on the left

The far half of the sheet of the inputs of a coupon runs in the lower half of the box of the
coupon, and left of the first slot it comes through the box of the first arc beside its middle.
So the way from the far side of the coupon round the first slot to the near side has the degree of
the curve from the top of the coupon round its first arc.

## Main results

* `FurtherProofs.HQFTComparison.rimPoint_mem_couponLower`, `rimPoint_mem_arcLeft`: where it runs.
* `FurtherProofs.HQFTComparison.deg_roundFirst`: the degree of the way round.
-/

open Set FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree)
open scoped unitInterval

universe w'

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- The lower half of a box. -/
def lowerBox : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ box ∧ p.2.2 < 0}

theorem starConvex_lowerBox : StarConvex ℝ ((1 / 2 : ℝ), (1 / 2 : ℝ), (-1 : ℝ)) lowerBox := by
  rintro p ⟨hp, hz⟩ a b ha hb hab
  have hm : ((1 / 2 : ℝ), (1 / 2 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  refine ⟨((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)))
    hm hp ha hb hab, ?_⟩
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_neg, mul_one]
  rcases hb.eq_or_lt with rfl | hb
  · linarith
  · have := mul_neg_of_pos_of_neg hb hz
    linarith

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem coupon_lowerBox_notMem (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ lowerBox) :
    Γ.coupon c p ∈ Γ.supportᶜ :=
  Γ.coupon_notMem c hp.1 hp.2.ne

/-- **Away from the holes the far half of the sheet runs below the graph.** -/
theorem rimPoint_mem_couponLower (c : Fin Γ.coupons) {z : ℂ} (hz : z ∈ couponPage (Γ.size c))
    (him : 0 < z.im) (hfar : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) :
    rimPoint Γ c false z ∈ Γ.coupon c '' lowerBox := by
  obtain ⟨p, hp, e, h⟩ := exists_rimPoint_coupon Γ c hz hfar
  exact ⟨p, ⟨hp, (neg_iff_pos_of_mul_neg (h him.ne')).2 him⟩, e.symm⟩

/-- **Next to a hole, off the line of the slots or on the circle left of it, it runs beside the
middle of the arc.** -/
theorem rimPoint_mem_arcLeft (c : Fin Γ.coupons) (j : Fin (Γ.size c)) {z : ℂ}
    (hz : z ∈ couponPage (Γ.size c))
    (him : z.im ≠ 0 ∨ z.re < (j : ℕ) ∧ ‖z - (j : ℕ)‖ = 1 / 20)
    (hn : ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    rimPoint Γ c false z ∈ Γ.arc ⟨c, j⟩ '' sidedBox (Ioo 0 1) false := by
  refine ⟨_, ⟨tubeBox_mem false (hz.2.2 j) hn, ?_⟩, (rimPoint_of_tube Γ c false hn).symm⟩
  rcases him with h | ⟨h, hc⟩
  · left
    have := mul_im_squared_pos (o := z - (j : ℕ)) (by simpa using h)
    simp only [tubeBox]
    intro e
    rw [show (squared (z - (j : ℕ))).im = 0 by linarith, mul_zero] at this
    exact this.false
  · right
    refine ⟨?_, ?_⟩
    · have hm := maxPart_pos (o := z - (j : ℕ)) fun e => by simp [e] at hc
      simp only [cond_false, tubeBox, squared, Complex.smul_re, smul_eq_mul]
      have : 1 / (8 * max |(z - (j : ℕ)).re| |(z - (j : ℕ)).im|) * (z - (j : ℕ)).re < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by simpa using h)
      linarith
    · simp [tubeBox, hc]
      norm_num

variable {G : Type w'} [Group G] (ν : PathDegree (↥Γ.supportᶜ) G)

/-- **The way from the far side of a coupon round its first arc to the near side.** -/
theorem deg_roundFirst (c : Fin Γ.coupons) {v₁ i₁ i₀ v₀ : ↥Γ.supportᶜ} (q₁ : Path v₁ i₁)
    (q₂ : Path i₁ i₀) (q₃ : Path i₀ v₀)
    (l₁ : Path v₁ ⟨rimVertex Γ (.inl (c, true)), rimVertex_mem Γ _⟩)
    (l₀ : Path v₀ (Γ.couponBase c))
    (hi₁ : (i₁ : W.W) = Γ.arc (firstArc Γ c) (1 / 2, 1, -1))
    (hi₀ : (i₀ : W.W) = Γ.arc (firstArc Γ c) (1 / 2, 1, 1))
    (h₁ : ∀ t, (q₁ t : W.W) ∈ Γ.coupon c '' lowerBox)
    (h₂ : ∀ t, (q₂ t : W.W) ∈ Γ.arc (firstArc Γ c) '' sidedBox (Ioo 0 1) false)
    (h₃ : ∀ t, (q₃ t : W.W) ∈ Γ.coupon c '' upperBox)
    (g₁ : ∀ t, (l₁ t : W.W) ∈ Γ.coupon c '' lowerBox)
    (g₀ : ∀ t, (l₀ t : W.W) ∈ Γ.coupon c '' upperBox) :
    ν.deg q₁ * ν.deg q₂ * ν.deg q₃ = ν.deg l₁ * ν.deg (topCurve Γ c) * (ν.deg l₀)⁻¹ := by
  have hA := Γ.isBoxEmbedding_arc (firstArc Γ c)
  -- the port of the first arc, at the two heights
  have hport : ∀ z : ℝ, |z| = 1 → ∀ t : I, boxMix (0, 1, z) (1 / 2, 1, z) t ∈ box ∧
      (boxMix (0, 1, z) (1 / 2, 1, z) t).2.2 = z ∧
      ∃ p ∈ box, p.2.2 = z ∧ Γ.coupon c p =
        Γ.arc (firstArc Γ c) (boxMix (0, 1, z) (1 / 2, 1, z) t) := fun z hz t => by
    have hzI : z ∈ Icc (-1 : ℝ) 1 := abs_le.1 hz.le
    have hm : boxMix (0, 1, z) (1 / 2, 1, z) t ∈ box :=
      boxMix_mem ⟨by norm_num, by norm_num, hzI⟩ ⟨by norm_num, by norm_num, hzI⟩ t
    obtain ⟨δ, hδ, h⟩ := Γ.arc_start (firstArc Γ c)
    set q := boxMix (0, 1, z) (1 / 2, 1, z) t with hq
    have hq₂ : q.2.1 = 1 := by simp [hq, boxMix]
    have hq₃ : q.2.2 = z := by simp [hq, boxMix]; ring
    have e := h _ hm.1 _ hm.2.2 0 (by simpa using hδ)
    rw [add_zero, mul_zero] at e
    refine ⟨hm, hq₃, (portPlace (Γ.size c) 0 q.1, 0, q.2.2), ⟨?_, by norm_num, hm.2.2⟩, hq₃,
      e.symm.trans ?_⟩
    · exact Ioo_subset_Icc_self (portPlace_mem_Ioo (⟨0, Γ.size_pos c⟩ : Fin (Γ.size c)) hm.1)
    · show Γ.arc _ (q.1, 1, q.2.2) = Γ.arc _ q
      rw [← hq₂]
  have hJ : ∀ z : ℝ, |z| = 1 → ∀ t : I,
      Γ.arc (firstArc Γ c) (boxMix (0, 1, z) (1 / 2, 1, z) t) ∈ Γ.supportᶜ := fun z hz t => by
    obtain ⟨p, hp, hpz, e⟩ := (hport z hz t).2.2
    exact e ▸ Γ.coupon_notMem c hp (hpz ▸ fun e => by simp [e] at hz)
  have hup : ∀ t : I, ∃ p ∈ upperBox, Γ.coupon c p =
      Γ.arc (firstArc Γ c) (boxMix (0, 1, 1) (1 / 2, 1, 1) t) := fun t => by
    obtain ⟨-, -, p, hp, hpz, e⟩ := hport 1 abs_one t
    exact ⟨p, ⟨hp, hpz ▸ one_pos⟩, e⟩
  have hlow : ∀ t : I, ∃ p ∈ lowerBox, Γ.coupon c p =
      Γ.arc (firstArc Γ c) (boxMix (0, 1, -1) (1 / 2, 1, -1) t) := fun t => by
    obtain ⟨-, -, p, hp, hpz, e⟩ := hport (-1) (by simp) t
    exact ⟨p, ⟨hp, hpz ▸ neg_one_lt_zero⟩, e⟩
  -- the parts of the curve
  obtain ⟨a₁, a₀, T₁, T₂, T₃, e₁, e₀, hT₁, hT₂, hT₃, e⟩ : ∃ (a₁ a₀ : ↥Γ.supportᶜ)
      (T₁ : Path ⟨rimVertex Γ (.inl (c, true)), rimVertex_mem Γ _⟩ a₁) (T₂ : Path a₁ a₀)
      (T₃ : Path a₀ (Γ.couponBase c)), (a₁ : W.W) = Γ.arc (firstArc Γ c) (0, 1, -1) ∧
        (a₀ : W.W) = Γ.arc (firstArc Γ c) (0, 1, 1) ∧
        (∀ t, (T₁ t : W.W) ∈ Γ.coupon c '' lowerBox) ∧
        (∀ t, (T₂ t : W.W) ∈ Γ.arc (firstArc Γ c) '' sidedBox (Ioo 0 1) false) ∧
        (∀ t, (T₃ t : W.W) ∈ Γ.coupon c '' upperBox) ∧
        ν.deg (topCurve Γ c) = ν.deg T₁ * (ν.deg T₂ * ν.deg T₃) := by
    refine ⟨_, _, _, _, _, ?_, ?_, ?_, ?_, ?_,
      (ν.deg_trans _ _).trans (congrArg _ (ν.deg_trans _ _))⟩
    · rfl
    · rfl
    · refine fun t => ⟨_, ⟨boxMix_mem (poleBox_mem true)
        (firstPort_mem Γ c ⟨le_rfl, by norm_num⟩) t, ?_⟩, rfl⟩
      simp [boxMix, poleBox]
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · refine ⟨_, ⟨boxMix_mem ⟨by norm_num, by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num, by norm_num⟩ _, Or.inl ?_⟩, rfl⟩
        simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        ring_nf
        norm_num
      · rw [Path.trans_apply]
        split_ifs
        · refine ⟨_, ⟨boxMix_mem ⟨by norm_num, by norm_num, by norm_num⟩
            ⟨by norm_num, by norm_num, by norm_num⟩ _, Or.inr ?_⟩, rfl⟩
          simp [boxMix]
          norm_num
          constructor <;> linarith
        · refine ⟨_, ⟨boxMix_mem ⟨by norm_num, by norm_num, by norm_num⟩
            ⟨by norm_num, by norm_num, by norm_num⟩ _, Or.inl ?_⟩, rfl⟩
          simp [boxMix]
    · refine fun t => ⟨_, ⟨boxMix_mem (firstPort_mem Γ c ⟨by norm_num, le_rfl⟩)
        (poleBox_mem false) t, ?_⟩, rfl⟩
      simp [boxMix, poleBox]
  let J₁ : Path a₁ i₁ := (boxCurve Γ hA ⟨by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num⟩ (hJ (-1) (by simp))).cast
      (Subtype.ext e₁) (Subtype.ext hi₁)
  let J₀ : Path a₀ i₀ := (boxCurve Γ hA ⟨by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num⟩ (hJ 1 abs_one)).cast
      (Subtype.ext e₀) (Subtype.ext hi₀)
  have k₁ : ν.deg q₁ = ν.deg l₁ * ν.deg T₁ * ν.deg J₁ := by
    rw [← ν.deg_trans, ← ν.deg_trans]
    refine deg_eq_of_mem_image Γ ν (Γ.isBoxEmbedding_coupon c) starConvex_lowerBox (fun _ h => h.1)
      (fun _ h => coupon_lowerBox_notMem Γ c h) _ _ rfl rfl h₁ fun t => ?_
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      exacts [g₁ _, hT₁ _]
    · exact hlow _
  have k₂ : ν.deg J₁ * ν.deg q₂ = ν.deg T₂ * ν.deg J₀ := by
    rw [← ν.deg_trans, ← ν.deg_trans]
    refine deg_eq_of_mem_image Γ ν hA (starConvex_sidedBox
      ((convex_Ioo 0 1).starConvex ⟨by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩ false)
      (fun _ h => h.1) (fun _ => arc_sidedBox_notMem Γ _) _ _ rfl rfl (fun t => ?_) fun t => ?_ <;>
      rw [Path.trans_apply] <;> split_ifs
    · exact ⟨_, ⟨(hport (-1) (by simp) _).1, Or.inl (by
        rw [(hport (-1) (by simp) _).2.1]; norm_num)⟩, rfl⟩
    · exact h₂ _
    · exact hT₂ _
    · exact ⟨_, ⟨(hport 1 abs_one _).1, Or.inl (by
        rw [(hport 1 abs_one _).2.1]; norm_num)⟩, rfl⟩
  have k₃ : ν.deg T₃ = ν.deg J₀ * ν.deg q₃ * ν.deg l₀ := by
    rw [← ν.deg_trans, ← ν.deg_trans]
    refine deg_eq_of_mem_image Γ ν (Γ.isBoxEmbedding_coupon c) starConvex_upperBox (fun _ h => h.1)
      (fun _ h => coupon_upperBox_notMem Γ c h) _ _ rfl rfl hT₃ fun t => ?_
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      exacts [hup _, h₃ _]
    · exact g₀ _
  rw [e, k₁, k₃, eq_mul_inv_iff_mul_eq]
  calc _ = ν.deg l₁ * ν.deg T₁ * (ν.deg J₁ * ν.deg q₂) * ν.deg q₃ * ν.deg l₀ := by group
    _ = _ := by rw [k₂]; group

end FurtherProofs.HQFTComparison

end
