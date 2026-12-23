/-
Vertical homeomorphisms of the cylinder over the disc.
-/
import Canon.Lemmas.BarNatan.SupportedHomeo
import Mathlib.Analysis.Complex.Basic

/-!
# Vertical homeomorphisms of the cylinder over the disc

## Main results

* `BarNatan.exists_vertical_homeomorph`: an increasing bijection `φ` of the interval `[0, 1]` gives
  a homeomorphism of `ℂ × ℝ` that moves points only vertically and only inside the cylinder over
  the unit disc, and that applies `φ` to the heights away from the wall.
-/

open Set Filter Topology

namespace BarNatan

/-- An increasing bijection of the interval `[0, 1]`, extended by the identity, increases. -/
theorem strictMono_extend {φ : ℝ → ℝ} (hmono : StrictMonoOn φ (Icc 0 1)) :
    StrictMono fun t : ℝ => φ (max 0 (min 1 t)) + (t - max 0 (min 1 t)) := by
  intro s t hst
  have hc : ∀ u : ℝ, max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h1 : max 0 (min 1 s) ≤ max 0 (min 1 t) := by gcongr
  have h2 : s - max 0 (min 1 s) ≤ t - max 0 (min 1 t) := by
    rcases le_total s 0 with a | a <;> rcases le_total s 1 with b | b <;>
      rcases le_total t 0 with c | c <;> rcases le_total t 1 with d | d <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, c, d, zero_le_one,
        sub_zero, sub_self, sub_nonneg] <;> linarith
  rcases h1.lt_or_eq with h | h
  · exact add_lt_add_of_lt_of_le (hmono (hc s) (hc t) h) h2
  · simp only [h]
    linarith

/-- An increasing bijection `φ` of the interval `[0, 1]` gives a homeomorphism of `ℂ × ℝ` that
moves points only vertically and only inside the cylinder over the unit disc, and that applies `φ`
to the heights of the points with distance at least `δ` from the wall. -/
theorem exists_vertical_homeomorph {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hmono : StrictMonoOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ p, ¬(‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1) → h p = p) ∧
      (∀ p, (h p).1 = p.1) ∧
      ∀ p, ‖p.1‖ ≤ 1 - δ → p.2 ∈ Icc (0 : ℝ) 1 → h p = (p.1, φ p.2) := by
  set ψ : ℝ → ℝ := fun t => φ (max 0 (min 1 t)) + (t - max 0 (min 1 t)) with hψ
  have hψm : StrictMono ψ := strictMono_extend hmono
  have hψc : Continuous ψ := by fun_prop
  have hψlow : ∀ t ≤ 0, ψ t = t := fun t ht => by
    simp only [hψ, min_eq_right (ht.trans zero_le_one), max_eq_left ht, h0, sub_zero, zero_add]
  have hψhigh : ∀ t, 1 ≤ t → ψ t = t := fun t ht => by
    simp only [hψ, min_eq_left ht, max_eq_right zero_le_one, h1, add_sub_cancel]
  have hψin : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = φ t := fun t ht => by
    simp only [hψ, min_eq_right ht.2, max_eq_right ht.1, sub_self, add_zero]
  set c : ℂ → ℝ := fun z => max 0 (min 1 ((1 - ‖z‖) / δ)) with hc
  have hcc : Continuous c := by fun_prop
  have hc0 : ∀ z, 0 ≤ c z := fun z => le_max_left _ _
  have hc1 : ∀ z, c z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  set F : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, (1 - c p.1) * p.2 + c p.1 * ψ p.2) with hF
  have hFc : Continuous F := by fun_prop
  have hFm : ∀ z, StrictMono fun t => (1 - c z) * t + c z * ψ t := fun z s t hst => by
    have := hψm hst
    have a := hc0 z
    have b := hc1 z
    rcases a.eq_or_lt with h | h
    · simp only [← h]
      linarith
    · have := mul_lt_mul_of_pos_left this h
      have := mul_le_mul_of_nonneg_left hst.le (sub_nonneg.2 b)
      exact add_lt_add_of_le_of_lt this (by assumption)
  have hoff : ∀ p, ¬(‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1) → F p = p := fun p hp => by
    refine Prod.ext rfl ?_
    show (1 - c p.1) * p.2 + c p.1 * ψ p.2 = p.2
    by_cases hz : ‖p.1‖ < 1
    · have : p.2 ≤ 0 ∨ 1 ≤ p.2 := by
        by_contra hn
        rw [not_or, not_le, not_le] at hn
        exact hp ⟨hz, hn⟩
      have e : ψ p.2 = p.2 := this.elim (hψlow _) (hψhigh _)
      rw [e]
      ring
    · have e : c p.1 = 0 := max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
      rw [e]
      ring
  have hbij : Function.Bijective F := by
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · have e1 : p.1 = q.1 := (congrArg Prod.fst hpq :)
      have e2 := congrArg Prod.snd hpq
      simp only [hF, e1] at e2
      exact Prod.ext e1 ((hFm q.1).injective e2)
    · by_cases hp : ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1
      · have hcont : ContinuousOn (fun t => (1 - c p.1) * t + c p.1 * ψ t) (Icc 0 1) := by
          fun_prop
        have := intermediate_value_Icc zero_le_one hcont
        simp only [hψlow 0 le_rfl, hψhigh 1 le_rfl, mul_zero, add_zero, mul_one,
          sub_add_cancel] at this
        obtain ⟨t, -, ht⟩ := this ⟨hp.2.1.le, hp.2.2.le⟩
        exact ⟨(p.1, t), Prod.ext rfl ht⟩
      · exact ⟨p, hoff p hp⟩
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hhom := IsHomeomorph.of_eq_off_isCompact hFc hbij hK fun p hp => hoff p fun hn =>
    hp ⟨mem_closedBall_zero_iff.2 hn.1.le, hn.2.1.le, hn.2.2.le⟩
  refine ⟨hhom.homeomorph, hoff, fun p => rfl, fun p hp ht => ?_⟩
  have e : c p.1 = 1 := by
    have : 1 ≤ (1 - ‖p.1‖) / δ := (one_le_div hδ).2 (by linarith)
    simp only [hc, min_eq_left this, max_eq_right zero_le_one]
  show F p = _
  refine Prod.ext rfl ?_
  show (1 - c p.1) * p.2 + c p.1 * ψ p.2 = φ p.2
  rw [e, hψin _ ht]
  ring

end BarNatan
