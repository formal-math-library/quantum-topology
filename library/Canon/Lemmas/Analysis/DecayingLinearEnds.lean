/-
Linear differential equations with decaying coefficients on the two ends of a line.
-/
import Canon.Lemmas.Analysis.DecayOverTimes
import Canon.Lemmas.Analysis.DecayingLinearEquation

/-!
# Linear equations with decaying coefficients on the two ends of a line

A reflection and a translation of the time carry the limit of a linear equation with a decaying
coefficient from the half line `t > 0` to the ends `t < 0` and `t > 1` of the line.

## Main results

* `SmoothDecay.decaysOver_Iic_iff`, `SmoothDecay.decaysOver_Ici_iff`: decay on an end.
* `SmoothDecay.exists_limit_Iic`, `SmoothDecay.exists_limit_Ici`: the limits.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SmoothDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} {δ : ℝ}

section Ends

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The reversal of the time. -/
def reverseTime (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ × E ≃ₗᵢ[ℝ] ℝ × E where
  toLinearEquiv := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ E)
  norm_map' p := by simp [Prod.norm_def]

@[simp] theorem reverseTime_apply (p : ℝ × E) : reverseTime E p = (-p.1, p.2) := rfl

/-- Decay for very negative times, by the reversed time. -/
theorem decaysOver_Iic_iff {f : ℝ × E → V} :
    DecaysOver Q (Iic (-1)) δ f ↔ ∀ m, DecayBound Q m δ fun p => f (-p.1, p.2) := by
  have e : ∀ (m : ℕ) (s : ℝ) (x : E), ‖iteratedFDeriv ℝ m (fun p : ℝ × E => f (-p.1, p.2)) (s, x)‖ =
      ‖iteratedFDeriv ℝ m f (-s, x)‖ := fun m s x =>
    (reverseTime E).norm_iteratedFDeriv_comp_right f (s, x) m
  constructor
  · intro h m K hKQ hK
    obtain ⟨c, hc⟩ := h K hKQ hK m
    refine ⟨c, fun t ht x hx => ?_⟩
    rw [e]
    have := hc (-t) (neg_le_neg ht) x hx
    rwa [abs_neg, abs_of_nonneg (zero_le_one.trans ht)] at this
  · intro h K hKQ hK m
    obtain ⟨c, hc⟩ := h m K hKQ hK
    refine ⟨c, fun t ht x hx => ?_⟩
    have ht' : t ≤ -1 := ht
    have := hc (-t) (by linarith) x hx
    rw [e, neg_neg] at this
    rwa [abs_of_nonpos (by linarith)]

/-- Decay for very positive times, by the time from one on. -/
theorem decaysOver_Ici_iff {f : ℝ × E → V} :
    DecaysOver Q (Ici 2) δ f ↔ ∀ m, DecayBound Q m δ fun p => f (p.1 + 1, p.2) := by
  have e : ∀ (m : ℕ) (s : ℝ) (x : E),
      ‖iteratedFDeriv ℝ m (fun p : ℝ × E => f (p.1 + 1, p.2)) (s, x)‖ =
        ‖iteratedFDeriv ℝ m f (s + 1, x)‖ := fun m s x => by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m ((1 : ℝ), (0 : E)) (s, x)
    rw [show (s, x) + ((1 : ℝ), (0 : E)) = (s + 1, x) by simp] at h
    rw [← h]
    congr 2
    funext p
    simp [Prod.add_def]
  constructor
  · intro h m K hKQ hK
    obtain ⟨c, hc0, hc⟩ := h.exists_nonneg hKQ hK m
    refine ⟨c * Real.exp (-δ), fun t ht x hx => ?_⟩
    have := hc (t + 1) (show (2 : ℝ) ≤ t + 1 by linarith) x hx
    rw [abs_of_nonneg (by linarith), show -δ * (t + 1) = -δ + -δ * t by ring, Real.exp_add,
      ← mul_assoc] at this
    rwa [e]
  · intro h K hKQ hK m
    obtain ⟨c, hc⟩ := h m K hKQ hK
    refine ⟨c * Real.exp δ, fun t ht x hx => ?_⟩
    have ht' : 2 ≤ t := ht
    have := hc (t - 1) (by linarith) x hx
    rw [e, sub_add_cancel, show -δ * (t - 1) = δ + -δ * t by ring, Real.exp_add,
      ← mul_assoc] at this
    rwa [abs_of_nonneg (by linarith)]

end Ends

variable [FiniteDimensional ℝ E] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {k l b : ℝ × E → 𝔸} {C : ℝ}

/-- The limit for very negative times. -/
theorem exists_limit_Iic (hQ : IsOpen Q) (hk : ContDiffOn ℝ ∞ k (Iio 0 ×ˢ Q))
    (hl : ContDiffOn ℝ ∞ l (Iio 0 ×ˢ Q)) (hb : ContDiffOn ℝ ∞ b (Iio 0 ×ˢ Q))
    (hkl : ∀ p ∈ Iio (0 : ℝ) ×ˢ Q, k p * l p = 1) (hlk : ∀ p ∈ Iio (0 : ℝ) ×ˢ Q, l p * k p = 1)
    (hk0 : ∀ p ∈ Iio (0 : ℝ) ×ˢ Q, ‖k p‖ ≤ C) (hl0 : ∀ p ∈ Iio (0 : ℝ) ×ˢ Q, ‖l p‖ ≤ C)
    (hkd : ∀ t < 0, ∀ x ∈ Q, HasDerivAt (fun s => k (s, x)) (-(b (t, x) * k (t, x))) t)
    (hld : ∀ t < 0, ∀ x ∈ Q, HasDerivAt (fun s => l (s, x)) (l (t, x) * b (t, x)) t)
    (hδ : 0 < δ) (h : DecaysOver Q (Iic (-1)) δ b) :
    ∃ e : E → 𝔸, ContDiffOn ℝ ∞ e Q ∧ DecaysOver Q (Iic (-1)) δ fun p => k p - e p.2 := by
  have hm : MapsTo (reverseTime E) (Ioi 0 ×ˢ Q) (Iio 0 ×ˢ Q) := fun p hp =>
    ⟨show -p.1 < 0 by linarith [mem_Ioi.1 hp.1], hp.2⟩
  have hc := (reverseTime E).contDiff (n := ∞)
  suffices h' : ∃ e : E → 𝔸, ContDiffOn ℝ ∞ e Q ∧ ∀ m, DecayBound Q m δ
      fun p => k (-p.1, p.2) - e p.2 from
    h'.imp fun e he => ⟨he.1, decaysOver_Iic_iff.2 he.2⟩
  refine exists_limit_of_linear (l := fun p => l (-p.1, p.2)) (b := fun p => -b (-p.1, p.2)) hQ
    (hk.comp hc.contDiffOn hm) (hl.comp hc.contDiffOn hm) (hb.comp hc.contDiffOn hm).neg
    (fun p hp => hkl _ (hm hp)) (fun p hp => hlk _ (hm hp)) (fun p hp => hk0 _ (hm hp))
    (fun p hp => hl0 _ (hm hp)) (fun t ht x hx => ?_) (fun t ht x hx => ?_) hδ fun m => ?_
  · have := (hkd (-t) (neg_neg_of_pos ht) x hx).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  · have := (hld (-t) (neg_neg_of_pos ht) x hx).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  · exact ((decaysOver_Iic_iff.1 h m).clm_comp hQ (hb.comp hc.contDiffOn hm)
      (-ContinuousLinearMap.id ℝ 𝔸)).congr hQ fun p _ => rfl

/-- The limit for very positive times. -/
theorem exists_limit_Ici (hQ : IsOpen Q) (hk : ContDiffOn ℝ ∞ k (Ioi 1 ×ˢ Q))
    (hl : ContDiffOn ℝ ∞ l (Ioi 1 ×ˢ Q)) (hb : ContDiffOn ℝ ∞ b (Ioi 1 ×ˢ Q))
    (hkl : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Q, k p * l p = 1) (hlk : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Q, l p * k p = 1)
    (hk0 : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Q, ‖k p‖ ≤ C) (hl0 : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Q, ‖l p‖ ≤ C)
    (hkd : ∀ t > 1, ∀ x ∈ Q, HasDerivAt (fun s => k (s, x)) (-(b (t, x) * k (t, x))) t)
    (hld : ∀ t > 1, ∀ x ∈ Q, HasDerivAt (fun s => l (s, x)) (l (t, x) * b (t, x)) t)
    (hδ : 0 < δ) (h : DecaysOver Q (Ici 2) δ b) :
    ∃ e : E → 𝔸, ContDiffOn ℝ ∞ e Q ∧ DecaysOver Q (Ici 2) δ fun p => k p - e p.2 := by
  have hm : MapsTo (fun p : ℝ × E => (p.1 + 1, p.2)) (Ioi 0 ×ˢ Q) (Ioi 1 ×ˢ Q) := fun p hp =>
    ⟨show 1 < p.1 + 1 by linarith [mem_Ioi.1 hp.1], hp.2⟩
  have hc : ContDiff ℝ ∞ fun p : ℝ × E => (p.1 + 1, p.2) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  suffices h' : ∃ e : E → 𝔸, ContDiffOn ℝ ∞ e Q ∧ ∀ m, DecayBound Q m δ
      fun p => k (p.1 + 1, p.2) - e p.2 from
    h'.imp fun e he => ⟨he.1, decaysOver_Ici_iff.2 he.2⟩
  exact exists_limit_of_linear (l := fun p => l (p.1 + 1, p.2)) (b := fun p => b (p.1 + 1, p.2)) hQ
    (hk.comp hc.contDiffOn hm) (hl.comp hc.contDiffOn hm) (hb.comp hc.contDiffOn hm)
    (fun p hp => hkl _ (hm hp)) (fun p hp => hlk _ (hm hp)) (fun p hp => hk0 _ (hm hp))
    (fun p hp => hl0 _ (hm hp))
    (fun t ht x hx => (hkd (t + 1) (by linarith) x hx).comp_add_const t 1)
    (fun t ht x hx => (hld (t + 1) (by linarith) x hx).comp_add_const t 1) hδ
    (decaysOver_Ici_iff.1 h)

end SmoothDecay

end
