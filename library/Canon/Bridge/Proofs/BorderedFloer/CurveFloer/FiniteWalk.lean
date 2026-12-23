/-
The walk of all crossings of a line that runs to infinity at both ends.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.HalfPlaneRegion
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.WalkMeander
import Canon.Lemmas.BorderedFloer.CurveFloer.MeanderLunes
import Canon.Lemmas.BorderedFloer.CurveFloer.SimpleZeros

/-!
# Finite walks of lines

If a transverse line crosses the axis only finitely often and neither of its two ends stays in a
compact set, then its rays before the first and after the last crossing start outside the gaps of
the steps on their sides: under such a step a ray could not get away.

## Main results

* `BorderedFloer.CurveFloer.IsCrossingWalk.isFiniteWalk`: the walk of all crossings is finite.
-/

open Complex Set

noncomputable section

namespace BorderedFloer.CurveFloer

variable {ℓ : ℝ → ℂ} {T : ℕ → ℝ} {side : ℕ → Bool} {m : ℕ}

/-- A connected piece of a line on the side of a step, away from it and contained in no compact set,
meets the axis outside the gap of the step. -/
theorem IsCrossingWalk.not_inGap_of_ray (hℓ : IsTransverseLine ℓ)
    (hW : IsCrossingWalk ℓ T side 0 m) {a : ℕ} (ha : a < m) {S : Set ℝ} {c : ℝ}
    (hS : IsPreconnected S) (hc : c ∈ S) (h0 : (ℓ c).im = 0)
    (hsign : ∀ τ ∈ S, τ ≠ c → if side a then 0 < (ℓ τ).im else (ℓ τ).im < 0)
    (hdis : Disjoint S (uIcc (T a) (T (a + 1))))
    (hesc : ∀ R : Set ℂ, IsCompact R → ¬ℓ '' S ⊆ R) :
    ¬InGap (fun k => (ℓ (T k)).re) a (ℓ c).re := by
  wlog hs : side a = true generalizing ℓ side
  · intro hg
    refine this hℓ.neg hW.neg (by simpa using h0) (fun τ hτ hne => ?_)
      (fun R hR hsub => hesc (-R) hR.neg ?_) (by simpa using hs) ?_
    · have := hsign τ hτ hne
      simp only [Bool.not_eq_true] at hs
      simp_all
    · rintro _ ⟨τ, hτ, rfl⟩
      exact hsub (mem_image_of_mem (fun τ => -ℓ τ) hτ)
    · simp only [neg_re]
      exact inGap_neg.2 hg
  intro hg
  have hinj := hW.monotone_times.elim StrictMonoOn.injOn StrictAntiOn.injOn
  obtain ⟨R, hR⟩ := exists_isArcRegion (isHalfPlaneArc_timeArc hℓ
    (fun e => by have := hinj ⟨a.zero_le, ha.le⟩ ⟨(a + 1).zero_le, ha⟩ e; omega)
    (fun τ hτ => by simpa [hs] using hW.arc_side a a.zero_le ha τ hτ)
    (hW.im_eq a ⟨a.zero_le, ha.le⟩) (hW.im_eq (a + 1) ⟨(a + 1).zero_le, ha⟩))
  refine hesc R hR.isCompact (hR.subset_of_isPreconnected _
    (hS.image ℓ hℓ.contDiff.continuous.continuousOn) ?_ ?_ ⟨ℓ c, mem_image_of_mem ℓ hc, ?_⟩)
  · rintro _ ⟨τ, hτ, rfl⟩
    rcases eq_or_ne τ c with rfl | hne
    · exact h0.ge
    · have := hsign τ hτ hne
      rw [hs, if_pos rfl] at this
      exact this.le
  · rw [image_timeArc]
    exact hdis.image hℓ.injective.injOn (subset_univ _) (subset_univ _)
  · refine (hR.mem_axis _ h0).2 ?_
    simp only [timeArc_zero, timeArc_one, mem_uIcc]
    exact hg.imp (fun h => ⟨h.1.le, h.2.le⟩) fun h => ⟨h.1.le, h.2.le⟩

/-- Across a crossing that is the only one between two times the height changes its sign. -/
theorem IsTransverseLine.im_mul_im_neg (hℓ : IsTransverseLine ℓ) {p c q : ℝ} (hpc : p < c)
    (hcq : c < q) (h0 : (ℓ c).im = 0) (hz : ∀ x ∈ Icc p q, (ℓ x).im = 0 → x = c) :
    (ℓ p).im * (ℓ q).im < 0 := by
  have hd : ∀ x, HasDerivAt (fun x => (ℓ x).im) (deriv ℓ x).im x := fun x =>
    imCLM.hasFDerivAt.comp_hasDerivAt x (hℓ.contDiff.differentiable (by simp) x).hasDerivAt
  have hset : {x ∈ Icc p q | (ℓ x).im = 0} = {c} :=
    Subset.antisymm (fun x hx => hz x hx.1 hx.2) (by simp [h0, hpc.le, hcq.le])
  have hp : (ℓ p).im ≠ 0 := fun e => hpc.ne (hz p ⟨le_rfl, (hpc.trans hcq).le⟩ e)
  have hq : (ℓ q).im ≠ 0 := fun e => hcq.ne' (hz q ⟨(hpc.trans hcq).le, le_rfl⟩ e)
  have h := even_ncard_zeros_iff (h := fun x => (ℓ x).im) (fun x => (hd x).differentiableAt)
    (fun x hx => (hd x).deriv ▸ hℓ.transverse x hx) (hpc.trans hcq).le hp hq
    (by rw [hset]; exact finite_singleton c)
  rw [hset, ncard_singleton] at h
  exact (mul_ne_zero hp hq).lt_or_gt.resolve_right fun e => absurd (h.2 e) (by simp)

/-- The walk through all crossings of a transverse line whose ends stay in no compact set is a
finite walk. -/
theorem IsCrossingWalk.isFiniteWalk (hℓ : IsTransverseLine ℓ)
    (hW : IsCrossingWalk ℓ T side 0 m) (hT : StrictMonoOn T (Icc 0 m))
    (hz : ∀ τ, (ℓ τ).im = 0 → τ ∈ T '' Iic m)
    (hesc : ∀ (R : Set ℂ) (τ : ℝ), IsCompact R → ¬ℓ '' Iic τ ⊆ R ∧ ¬ℓ '' Ici τ ⊆ R) :
    IsFiniteWalk (fun k => (ℓ (T k)).re) m where
  walk := hW.isMeanderWalk hℓ
  first a ha hodd := by
    obtain ⟨d, rfl⟩ := hodd
    have hm : 1 ≤ m := by omega
    have m₀ : (0 : ℕ) ∈ Icc 0 m := ⟨le_rfl, m.zero_le⟩
    have m₁ : (1 : ℕ) ∈ Icc 0 m := ⟨zero_le_one, hm⟩
    have h01 : T 0 < T 1 := hT m₀ m₁ zero_lt_one
    obtain ⟨q, hq, hq'⟩ := exists_between h01
    refine hW.not_inGap_of_ray hℓ ha isPreconnected_Iic self_mem_Iic (hW.im_eq 0 m₀) ?_ ?_
      fun R hR => (hesc R _ hR).1
    · intro τ hτ hne
      have h := hℓ.im_mul_im_neg ((mem_Iic.1 hτ).lt_of_ne hne) hq (hW.im_eq 0 m₀) fun x hx hx0 => by
        obtain ⟨k, hk, rfl⟩ := hz x hx0
        have := (hT.lt_iff_lt ⟨k.zero_le, hk⟩ m₁).1 (hx.2.trans_lt hq')
        rw [show k = 0 by omega]
      have hs := hW.arc_side 0 le_rfl (by omega) q (by rw [uIoo_of_lt h01]; exact ⟨hq, hq'⟩)
      have e := hW.side_add (k := 0) le_rfl (2 * d + 1) (by omega)
      rw [zero_add, if_neg (show ¬(2 * d + 1) % 2 = 0 by omega)] at e
      rw [e]
      cases e' : side 0 <;> simp [e'] at hs ⊢ <;> nlinarith
    · rw [uIcc_of_le (hT.monotoneOn ⟨(2 * d + 1).zero_le, ha.le⟩ ⟨(2 * d + 1 + 1).zero_le, ha⟩
        (Nat.le_succ _))]
      exact disjoint_left.2 fun τ h₁ h₂ => absurd ((mem_Iic.1 h₁).trans_lt
        ((hT m₀ ⟨(2 * d + 1).zero_le, ha.le⟩ (Nat.succ_pos _)).trans_le h₂.1)) (lt_irrefl _)
  last a ha heven := by
    have he : (a + m) % 2 = 0 := Nat.even_iff.1 heven
    have m₀ : m - 1 ∈ Icc 0 m := ⟨Nat.zero_le _, m.sub_le 1⟩
    have m₁ : m ∈ Icc 0 m := ⟨m.zero_le, le_rfl⟩
    have h01 : T (m - 1) < T m := hT m₀ m₁ (by omega)
    obtain ⟨p, hp, hp'⟩ := exists_between h01
    refine hW.not_inGap_of_ray hℓ ha isPreconnected_Ici self_mem_Ici (hW.im_eq m m₁) ?_ ?_
      fun R hR => (hesc R _ hR).2
    · intro τ hτ hne
      have h := hℓ.im_mul_im_neg hp' ((mem_Ici.1 hτ).lt_of_ne' hne) (hW.im_eq m m₁)
        fun x hx hx0 => by
        obtain ⟨k, hk, rfl⟩ := hz x hx0
        have := (hT.lt_iff_lt m₀ ⟨k.zero_le, hk⟩).1 (hp.trans_le hx.1)
        rw [show k = m by simp only [mem_Iic] at hk; omega]
      have hs := hW.arc_side (m - 1) (Nat.zero_le _) (by omega) p
        (by rw [show m - 1 + 1 = m by omega, uIoo_of_lt h01]; exact ⟨hp, hp'⟩)
      have e := hW.side_add (Nat.zero_le a) (m - 1 - a) (by omega)
      rw [show a + (m - 1 - a) = m - 1 by omega, if_neg (show ¬(m - 1 - a) % 2 = 0 by omega)] at e
      rw [e] at hs
      cases e' : side a <;> simp [e'] at hs ⊢ <;> nlinarith
    · rw [uIcc_of_le (hT.monotoneOn ⟨a.zero_le, ha.le⟩ ⟨(a + 1).zero_le, ha⟩ (Nat.le_succ _))]
      exact disjoint_left.2 fun τ h₁ h₂ => absurd ((h₂.2.trans_lt
        (hT ⟨(a + 1).zero_le, ha⟩ m₁ (by omega))).trans_le h₁) (lt_irrefl _)

end BorderedFloer.CurveFloer
