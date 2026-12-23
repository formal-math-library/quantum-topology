/-
The wave maps and the scattering map of a family of plane flows without trapped orbits.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Flow

/-!
# Wave maps

The orbits of a field which is horizontal off a square are horizontal lines on either side of it.
If none is trapped, the points of one vertical line on a side and the times of flow are
coordinates on the plane: this is the wave map of that side.  The scattering map compares the two
sides and commutes with horizontal translations.

## Main definitions

* `BordismPresentation.PlaneSmale.waveMap`: the wave map through a vertical line.

## Main results

* `BordismPresentation.PlaneSmale.exists_waveInverse`: a wave map has a smooth inverse.
* `BordismPresentation.PlaneSmale.exists_waveMap`: the left wave map and the scattering map.
-/

open Set Filter Function Complex
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.PlaneSmale

/-- The point reached from the foot of `z` on the line `re = b` after the time `z.re - b`. -/
def waveMap (Φ : ℝ → ℝ → ℂ → ℂ) (b s : ℝ) (z : ℂ) : ℂ :=
  Φ s (z.re - b) (b + z.im * I)

theorem contDiff_waveMap {Φ : ℝ → ℝ → ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => Φ p.1 p.2.1 p.2.2) (b : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => waveMap Φ b p.1 p.2 :=
  hΦ.comp (contDiff_fst.prodMk (((reCLM.contDiff.comp contDiff_snd).sub contDiff_const).prodMk
    (contDiff_const.add ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const))))

section Side

variable {Φ : ℝ → ℝ → ℂ → ℂ} (hadd : ∀ s t u z, Φ s (t + u) z = Φ s t (Φ s u z))

include hadd

theorem waveMap_add (b s : ℝ) (z : ℂ) (t : ℝ) :
    waveMap Φ b s (z + (t : ℂ)) = Φ s t (waveMap Φ b s z) := by
  rw [waveMap, waveMap, ← hadd]
  congr 1
  · simp only [add_re, ofReal_re]
    ring
  · simp

/-- **A wave map has a smooth inverse**, if on the side `A` of its line the flow is the horizontal
translation and every orbit gets inside this side. -/
theorem exists_waveInverse (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => Φ p.1 p.2.1 p.2.2)
    (h0 : ∀ s z, Φ s 0 z = z) {A : Set ℝ} {b : ℝ} (hb : b ∈ A)
    (hA : IsLowerSet A ∨ IsUpperSet A)
    (hfree : ∀ s z (t : ℝ), z.re ∈ A → z.re + t ∈ A → Φ s t z = z + (t : ℂ))
    (hreach : ∀ s z, ∃ t, (Φ s t z).re ∈ interior A) :
    ∃ k : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => k p.1 p.2) ∧
      (∀ s, LeftInverse (k s) (waveMap Φ b s)) ∧ (∀ s, RightInverse (k s) (waveMap Φ b s)) ∧
      (∀ s t z, k s (Φ s t z) = k s z + (t : ℂ)) ∧
      ∀ s z, z.re ∈ A → waveMap Φ b s z = z := by
  choose τ hτ using hreach
  set k : ℝ → ℂ → ℂ := fun s z => Φ s (τ s z) z - (τ s z : ℂ) with hk
  have hfix : ∀ s z, z.re ∈ A → waveMap Φ b s z = z := fun s z hz => by
    rw [waveMap, hfree s _ _ (by simpa using hb) (by simpa using hz)]
    apply Complex.ext <;> simp
  -- any admissible time gives the same point
  have hind : ∀ s z (t : ℝ), (Φ s t z).re ∈ A → k s z = Φ s t z - (t : ℂ) := fun s z t ht => by
    have key : ∀ t u : ℝ, (Φ s t z).re ∈ A → (Φ s t z).re + (u - t) ∈ A →
        Φ s u z - (u : ℂ) = Φ s t z - (t : ℂ) := fun t u ht hu => by
      rw [show Φ s u z = Φ s (u - t) (Φ s t z) by rw [← hadd, sub_add_cancel],
        hfree s _ _ ht hu]
      push_cast
      ring
    have hτ' : (Φ s (τ s z) z).re ∈ A := interior_subset (hτ s z)
    rcases hA with hA | hA <;> rcases le_total (τ s z) t with h | h
    · exact (key t (τ s z) ht (hA (by linarith) ht))
    · exact (key (τ s z) t hτ' (hA (by linarith) hτ')).symm
    · exact (key (τ s z) t hτ' (hA (by linarith) hτ')).symm
    · exact (key t (τ s z) ht (hA (by linarith) ht))
  refine ⟨k, contDiff_iff_contDiffAt.2 fun p => ?_, fun s z => ?_, fun s z => ?_,
    fun s t z => ?_, hfix⟩
  · have hc : ContDiff ℝ ∞ fun q : ℝ × ℂ => Φ q.1 (τ p.1 p.2) q.2 :=
      hΦ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hd := hc.sub (contDiff_const (c := ((τ p.1 p.2 : ℝ) : ℂ)))
    refine hd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_re.comp hc.continuous).continuousAt.eventually
      (isOpen_interior.mem_nhds (hτ p.1 p.2))] with q hq
    exact hind q.1 q.2 _ (interior_subset hq)
  · have h : Φ s (b - z.re) (waveMap Φ b s z) = b + z.im * I := by
      rw [waveMap, ← hadd, sub_add_sub_cancel, sub_self, h0]
    rw [hind s _ (b - z.re) (by rw [h]; simpa using hb), h]
    apply Complex.ext <;> simp
  · have hw := hfix s _ (interior_subset (hτ s z))
    have := waveMap_add hadd b s (Φ s (τ s z) z) (-τ s z)
    rw [hw, ← hadd, neg_add_cancel, h0, ofReal_neg, ← sub_eq_add_neg] at this
    exact this
  · have h : Φ s (τ s z - t) (Φ s t z) = Φ s (τ s z) z := by rw [← hadd, sub_add_cancel]
    rw [hind s (Φ s t z) (τ s z - t) (by rw [h]; exact interior_subset (hτ s z)), h]
    simp only [hk]
    push_cast
    ring

end Side

/-- **The wave map and the scattering map** of flows without trapped orbits of fields horizontal
off a square. -/
theorem exists_waveMap {W : ℝ → ℂ → ℂ} {P : Set ℝ} {R : ℝ}
    (hout : ∀ s z, s ∉ P ∨ R ≤ |z.re| ∨ R ≤ |z.im| → W s z = 1) {Φ : ℝ → ℝ → ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => Φ p.1 p.2.1 p.2.2) (h0 : ∀ s z, Φ s 0 z = z)
    (hadd : ∀ s t u z, Φ s (t + u) z = Φ s t (Φ s u z))
    (huniq : ∀ s (γ : ℝ → ℂ) (a b : ℝ), (∀ t ∈ uIcc a b, HasDerivAt γ (W s (γ t)) t) →
      γ b = Φ s (b - a) (γ a))
    (hplus : ∀ s z, ∃ t : ℝ, 0 ≤ t ∧ Φ s t z ∉ Icc (-R) R ×ℂ Icc (-R) R)
    (hminus : ∀ s z, ∃ t : ℝ, t ≤ 0 ∧ Φ s t z ∉ Icc (-R) R ×ℂ Icc (-R) R) :
    ∃ g k S Si : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => k p.1 p.2) ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => S p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Si p.1 p.2) ∧
      (∀ s z, k s (g s z) = z ∧ g s (k s z) = z) ∧ (∀ s z, Si s (S s z) = z ∧ S s (Si s z) = z) ∧
      (∀ (s t : ℝ) z, g s (z + t) = Φ s t (g s z)) ∧ (∀ (s t : ℝ) z, S s (z + t) = S s z + t) ∧
      (∀ s z, z.re ≤ -R ∨ R ≤ |z.im| → g s z = z) ∧ (∀ s z, R ≤ |z.im| → S s z = z) ∧
      (∀ s z, R ≤ (S s z).re → g s z = S s z) ∧
      (∀ s, (∀ z, R ≤ z.re → g s z = z) → ∀ z, S s z = z) ∧
      ∀ s, s ∉ P → ∀ z, g s z = z := by
  have hline : ∀ s z (t : ℝ), (∀ u ∈ uIcc (0 : ℝ) t, W s (z + (u : ℂ)) = 1) →
      Φ s t z = z + (t : ℂ) := fun s z t h => by
    have := huniq s (fun u : ℝ => z + (u : ℂ)) 0 t fun u hu => by
      rw [h u hu]
      exact ((hasDerivAt_id u).ofReal_comp.const_add z).congr_deriv (by simp)
    simpa using this.symm
  have him : ∀ s z, s ∉ P ∨ R ≤ |z.im| → ∀ t : ℝ, Φ s t z = z + (t : ℂ) := fun s z h t =>
    hline s z t fun u _ => hout s _ (h.imp_right fun h => Or.inr (by simpa using h))
  have hleft : ∀ s z (t : ℝ), z.re ∈ Iic (-R) → z.re + t ∈ Iic (-R) →
      Φ s t z = z + (t : ℂ) := fun s z t h1 h2 => hline s z t fun u hu => hout s _ <| by
    simp only [mem_Iic] at h1 h2
    refine Or.inr (Or.inl (le_trans ?_ (neg_le_abs _)))
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hu
      simp only [add_re, ofReal_re]
      linarith [hu.2]
    · rw [uIcc_of_ge ht] at hu
      simp only [add_re, ofReal_re]
      linarith [hu.2]
  have hright : ∀ s z (t : ℝ), z.re ∈ Ici R → z.re + t ∈ Ici R →
      Φ s t z = z + (t : ℂ) := fun s z t h1 h2 => hline s z t fun u hu => hout s _ <| by
    simp only [mem_Ici] at h1 h2
    refine Or.inr (Or.inl (le_trans ?_ (le_abs_self _)))
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hu
      simp only [add_re, ofReal_re]
      linarith [hu.1]
    · rw [uIcc_of_ge ht] at hu
      simp only [add_re, ofReal_re]
      linarith [hu.1]
  -- outside the square an orbit runs on to its side, or back to it
  have hback : ∀ s z (t : ℝ), 0 ≤ t → R ≤ |(Φ s t z).im| ∨ (Φ s t z).re ≤ -R →
      z = Φ s t z + ((-t : ℝ) : ℂ) := fun s z t ht h => by
    have e : Φ s (-t) (Φ s t z) = z := by rw [← hadd, neg_add_cancel, h0]
    refine (e.symm.trans ?_)
    rcases h with h | h
    · exact him s _ (Or.inr h) _
    · exact hleft s _ _ h (by simp only [mem_Iic]; linarith)
  have hfwd : ∀ s z (t : ℝ), t ≤ 0 → R ≤ |(Φ s t z).im| ∨ R ≤ (Φ s t z).re →
      z = Φ s t z + ((-t : ℝ) : ℂ) := fun s z t ht h => by
    have e : Φ s (-t) (Φ s t z) = z := by rw [← hadd, neg_add_cancel, h0]
    refine (e.symm.trans ?_)
    rcases h with h | h
    · exact him s _ (Or.inr h) _
    · exact hright s _ _ h (by simp only [mem_Ici]; linarith)
  have hreachR : ∀ s z, ∃ t, (Φ s t z).re ∈ interior (Ici R) := fun s z => by
    simp only [interior_Ici, mem_Ioi]
    -- first out of the left side
    set a := max 0 (-R - z.re) with ha
    set w := Φ s a z with hw
    have hwre : -R ≤ w.re ∨ R ≤ |w.im| := by
      by_contra h
      simp only [not_or, not_le] at h
      have := hback s z a (le_max_left _ _) (Or.inr h.1.le)
      have hre := congrArg re this
      simp only [add_re, ofReal_re] at hre
      linarith [le_max_right 0 (-R - z.re), h.1]
    obtain ⟨t, ht, hout'⟩ := hplus s w
    by_cases hI : R ≤ |(Φ s t w).im|
    · refine ⟨(R + 1 - (Φ s t w).re) + (t + a), ?_⟩
      rw [hadd, hadd, him s _ (Or.inr hI)]
      simp only [add_re, ofReal_re]
      linarith
    have hR : R < (Φ s t w).re := by
      rw [mem_reProdIm, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_and_or] at hout'
      rcases hout' with h | h
      · rcases lt_abs.1 (not_le.1 h) with h | h
        · exact h
        · exfalso
          have hb := hback s w t ht (Or.inr (by linarith))
          have hre := congrArg re hb
          have him' := congrArg im hb
          simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at hre him'
          rcases hwre with h' | h'
          · linarith
          · exact hI (him' ▸ h')
      · exact absurd (not_le.1 h).le hI
    exact ⟨t + a, by rw [hadd]; exact hR⟩
  have hreachL : ∀ s z, ∃ t, (Φ s t z).re ∈ interior (Iic (-R)) := fun s z => by
    simp only [interior_Iic, mem_Iio]
    set a := min 0 (R - z.re) with ha
    set w := Φ s a z with hw
    have hwre : w.re ≤ R ∨ R ≤ |w.im| := by
      by_contra h
      simp only [not_or, not_le] at h
      have := hfwd s z a (min_le_left _ _) (Or.inr h.1.le)
      have hre := congrArg re this
      simp only [add_re, ofReal_re] at hre
      linarith [min_le_right 0 (R - z.re), h.1]
    obtain ⟨t, ht, hout'⟩ := hminus s w
    by_cases hI : R ≤ |(Φ s t w).im|
    · refine ⟨(-R - (Φ s t w).re - 1) + (t + a), ?_⟩
      rw [hadd, hadd, him s _ (Or.inr hI)]
      simp only [add_re, ofReal_re]
      linarith
    have hR : (Φ s t w).re < -R := by
      rw [mem_reProdIm, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_and_or] at hout'
      rcases hout' with h | h
      · rcases lt_abs.1 (not_le.1 h) with h | h
        · exfalso
          have hb := hfwd s w t ht (Or.inr h.le)
          have hre := congrArg re hb
          have him' := congrArg im hb
          simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at hre him'
          rcases hwre with h' | h'
          · linarith
          · exact hI (him' ▸ h')
        · linarith
      · exact absurd (not_le.1 h).le hI
    exact ⟨t + a, by rw [hadd]; exact hR⟩
  obtain ⟨k, hk, hkl, hkr, hkΦ, hfixL⟩ := exists_waveInverse hadd hΦ h0 (b := -R)
    (mem_Iic.2 le_rfl : -R ∈ Iic (-R)) (Or.inl (isLowerSet_Iic _)) hleft hreachL
  obtain ⟨l, hl, hll, hlr, hlΦ, hfixR⟩ := exists_waveInverse hadd hΦ h0 (b := R)
    (mem_Ici.2 le_rfl : R ∈ Ici R) (Or.inr (isUpperSet_Ici _)) hright hreachR
  have hwave : ∀ b s z, (s ∉ P ∨ R ≤ |z.im|) → waveMap Φ b s z = z := fun b s z h => by
    rw [waveMap, him s _ (h.imp_right fun h => by simpa using h)]
    apply Complex.ext <;> simp
  set g : ℝ → ℂ → ℂ := waveMap Φ (-R) with hg
  set S : ℝ → ℂ → ℂ := fun s z => l s (g s z) with hS
  have hSadd : ∀ s z (t : ℝ), S s (z + (t : ℂ)) = S s z + (t : ℂ) := fun s z t => by
    simp only [hS, hg, waveMap_add hadd, hlΦ]
  have hlfix : ∀ s z, waveMap Φ R s z = z → l s z = z := fun s z h => by
    conv_lhs => rw [← h]
    exact hll s z
  refine ⟨g, k, S, fun s z => k s (waveMap Φ R s z), contDiff_waveMap hΦ _, hk,
    hl.comp (contDiff_fst.prodMk (contDiff_waveMap hΦ _)),
    hk.comp (contDiff_fst.prodMk (contDiff_waveMap hΦ _)), fun s z => ⟨hkl s z, hkr s z⟩,
    fun s z => ⟨?_, ?_⟩, fun s t z => waveMap_add hadd _ s z t, fun s t z => hSadd s z t, ?_,
    fun s z h => ?_, fun s z h => ?_,
    fun s h z => ?_, fun s hs z => hwave _ s z (Or.inl hs)⟩
  · change k s (waveMap Φ R s (l s (g s z))) = z
    rw [hlr s, hkl s]
  · change l s (g s (k s (waveMap Φ R s z))) = z
    rw [hkr s, hll s]
  · rintro s z (h | h)
    · exact hfixL s z h
    · exact hwave _ s z (Or.inr h)
  · simp only [hS, hg, hwave _ s z (Or.inr h)]
    exact hlfix s z (hwave _ s z (Or.inr h))
  · have := hfixR s _ h
    rwa [show waveMap Φ R s (S s z) = g s z from hlr s _] at this
  · have hre : R ≤ (z + ((R - z.re : ℝ) : ℂ)).re := by simp
    have hfix : S s (z + ((R - z.re : ℝ) : ℂ)) = z + ((R - z.re : ℝ) : ℂ) := by
      simp only [hS, h _ hre]
      exact hlfix s _ (hfixR s _ hre)
    rw [hSadd] at hfix
    exact add_right_cancel hfix

end BordismPresentation.PlaneSmale

end
