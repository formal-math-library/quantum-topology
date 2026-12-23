/-
Exponential decay of derivatives under changes of the space coordinate and up to time zero.
-/
import Canon.Lemmas.Analysis.ExponentialSmoothDecay
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Transfer of exponential decay

Exponential decay of all derivatives of a map of a time and a place is kept by smooth changes of
the place and by smooth factors that do not depend on time.  It may be checked near each place,
and a map smooth up to time zero satisfies the bound for all times after zero.

## Main results

* `SmoothDecay.decayBound_comp_snd`: a map of the place alone has bounded derivatives.
* `SmoothDecay.DecayBound.comp_place`: the rule for changes of the place.
* `SmoothDecay.decayBound_of_local`: the bound is local in the place.
* `SmoothDecay.exists_bound_Ici`: bounds up to time zero.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SmoothDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Set E} {Q' : Set E'} {m : ℕ} {r : ℝ}

/-- Derivatives after a translation in time are those of the translated map. -/
theorem iteratedFDeriv_comp_add_time (f : ℝ × E → V) (s : ℝ) (p : ℝ × E) :
    iteratedFDeriv ℝ m (fun q => f (q + (s, 0))) p = iteratedFDeriv ℝ m f (p + (s, 0)) :=
  iteratedFDeriv_comp_add_right m (s, 0) p

/-- A smooth map of the place alone has bounded derivatives. -/
theorem decayBound_comp_snd (hQ : IsOpen Q) {h : E → V} (hh : ContDiffOn ℝ ∞ h Q) (m : ℕ) :
    DecayBound Q m 0 (fun p : ℝ × E => h p.2) := fun K hKQ hK => by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ Q) := isOpen_Ioi.prod hQ
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × E => h p.2) (Ioi 0 ×ˢ Q) :=
    hh.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hc : ContinuousOn (iteratedFDeriv ℝ m fun p : ℝ × E => h p.2) (Ioi 0 ×ˢ Q) :=
    (hf.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top)
      hO.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen m hO hp).symm
  obtain ⟨C, hC⟩ := ((isCompact_singleton (x := (1 : ℝ))).prod hK).exists_bound_of_continuousOn
    (hc.mono fun p hp => ⟨by rw [mem_singleton_iff.1 hp.1]; exact mem_Ioi.2 one_pos, hKQ hp.2⟩)
  refine ⟨C, fun t _ x hx => ?_⟩
  have h1 := iteratedFDeriv_comp_add_time (m := m) (fun p : ℝ × E => h p.2) (t - 1) (1, x)
  simp only [Prod.mk_add_mk, add_sub_cancel, add_zero, Prod.snd_add] at h1
  rw [← h1, neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact hC (1, x) ⟨rfl, hx⟩

/-- Bounds in all orders up to `m` are kept by a smooth change of the place. -/
theorem DecayBound.comp_place (hQ : IsOpen Q) (hQ' : IsOpen Q') {g : ℝ × E' → V}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ Q')) (h : ∀ i ≤ m, DecayBound Q' i r g) {τ : E → E'}
    (hτ : ContDiffOn ℝ ∞ τ Q) (hmaps : MapsTo τ Q Q') :
    DecayBound Q m r (fun p : ℝ × E => g (p.1, τ p.2)) := fun K hKQ hK => by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ Q) := isOpen_Ioi.prod hQ
  have hO' : IsOpen (Ioi (0 : ℝ) ×ˢ Q') := isOpen_Ioi.prod hQ'
  set Φ : ℝ × E → ℝ × E' := fun p => (p.1, τ p.2) with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ (Ioi 0 ×ˢ Q) :=
    contDiff_fst.contDiffOn.prodMk (hτ.comp contDiff_snd.contDiffOn fun p hp => hp.2)
  -- derivatives of the change at time one
  have hD : ∀ i : ℕ, ∃ B, ∀ x ∈ K, ‖iteratedFDeriv ℝ i Φ (1, x)‖ ≤ B := fun i => by
    have hc : ContinuousOn (iteratedFDeriv ℝ i Φ) (Ioi 0 ×ˢ Q) :=
      (hΦ.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top)
        hO.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen i hO hp).symm
    obtain ⟨B, hB⟩ := ((isCompact_singleton (x := (1 : ℝ))).prod hK).exists_bound_of_continuousOn
      (hc.mono fun p hp => ⟨by rw [mem_singleton_iff.1 hp.1]; exact mem_Ioi.2 one_pos, hKQ hp.2⟩)
    exact ⟨B, fun x hx => hB (1, x) ⟨rfl, hx⟩⟩
  choose B hB using hD
  set D : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |B i| with hDdef
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hBD : ∀ i, 1 ≤ i → i ≤ m → ∀ x ∈ K, ‖iteratedFDeriv ℝ i Φ (1, x)‖ ≤ D ^ i :=
    fun i hi him x hx => by
    refine ((hB i x hx).trans (le_abs_self _)).trans (le_trans ?_ (le_self_pow₀ hD1 (by omega)))
    exact (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le him))).trans (le_add_of_nonneg_left zero_le_one)
  have hK' : IsCompact (τ '' K) := hK.image_of_continuousOn (hτ.continuousOn.mono hKQ)
  have hK'Q : τ '' K ⊆ Q' := by
    rintro - ⟨x, hx, rfl⟩
    exact hmaps (hKQ hx)
  choose C hC0 hC using fun i : Fin (m + 1) =>
    (h i (Nat.lt_succ_iff.1 i.2)).exists_nonneg hK'Q hK'
  refine ⟨(m.factorial : ℝ) * (∑ i, C i) * D ^ m, fun t ht x hx => ?_⟩
  have ht0 : (0 : ℝ) < t := one_pos.trans_le ht
  -- shift the time so that the change is evaluated at time one
  set gs : ℝ × E' → V := fun q => g (q + (t - 1, 0)) with hgs
  have hshift : iteratedFDeriv ℝ m (fun p : ℝ × E => g (p.1, τ p.2)) (t, x) =
      iteratedFDeriv ℝ m (gs ∘ Φ) (1, x) := by
    have h1 := iteratedFDeriv_comp_add_time (m := m) (fun p : ℝ × E => g (p.1, τ p.2))
      (t - 1) (1, x)
    simp only [Prod.mk_add_mk, add_sub_cancel, add_zero, Prod.fst_add, Prod.snd_add] at h1
    rw [← h1]
    simp [gs, Φ, Function.comp_def]
  obtain ⟨O, hOdef⟩ : ∃ O, O = (fun q : ℝ × E' => q + (t - 1, 0)) ⁻¹' (Ioi (0 : ℝ) ×ˢ Q') :=
    ⟨_, rfl⟩
  have hOo : IsOpen O := hOdef ▸ hO'.preimage (continuous_id.add continuous_const)
  have hgsm : ContDiffOn ℝ ∞ gs O :=
    hg.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => by
      rw [hOdef] at hq
      exact hq
  have hx1 : ((1 : ℝ), x) ∈ Ioi (0 : ℝ) ×ˢ Q ∩ Φ ⁻¹' O :=
    ⟨⟨mem_Ioi.2 one_pos, hKQ hx⟩, by simp [hOdef, Φ, ht0, hmaps (hKQ hx)]⟩
  have hSo : IsOpen (Ioi (0 : ℝ) ×ˢ Q ∩ Φ ⁻¹' O) := hΦ.continuousOn.isOpen_inter_preimage hO hOo
  rw [hshift, ← iteratedFDerivWithin_of_isOpen m hSo hx1]
  have hCle : ∀ i, i ≤ m → ‖iteratedFDerivWithin ℝ i gs O (Φ (1, x))‖ ≤
      (∑ j, C j) * Real.exp (-r * t) := fun i hi => by
    rw [iteratedFDerivWithin_of_isOpen i hOo hx1.2, hgs,
      iteratedFDeriv_comp_add_time (m := i) g (t - 1) (Φ (1, x))]
    have h2 : Φ (1, x) + (t - 1, 0) = (t, τ x) := by simp [Φ]
    rw [h2]
    exact (hC ⟨i, Nat.lt_succ_of_le hi⟩ t ht _ (mem_image_of_mem τ hx)).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ _))
        (Real.exp_pos _).le)
  refine (norm_iteratedFDerivWithin_comp_le hgsm (hΦ.mono inter_subset_left)
    (WithTop.coe_le_coe.2 le_top) hOo.uniqueDiffOn hSo.uniqueDiffOn (fun p hp => hp.2) hx1 hCle
    (D := D) fun i hi him => ?_).trans_eq (by ring)
  rw [iteratedFDerivWithin_of_isOpen i hSo hx1]
  exact hBD i hi him x hx

/-- A bound near every place is a bound. -/
theorem decayBound_of_local [LocallyCompactSpace E] {f : ℝ × E → V}
    (h : ∀ x ∈ Q, ∃ D : Set E, IsOpen D ∧ x ∈ D ∧ DecayBound D m r f) :
    DecayBound Q m r f := fun K hKQ hK => by
  have hloc : ∀ x ∈ K, ∃ L ∈ 𝓝 x, ∃ C, 0 ≤ C ∧ ∀ t ≥ (1 : ℝ), ∀ y ∈ L,
      ‖iteratedFDeriv ℝ m f (t, y)‖ ≤ C * Real.exp (-r * t) := fun x hx => by
    obtain ⟨D, hD, hxD, hb⟩ := h x (hKQ hx)
    obtain ⟨L, hL, hxL, hLD⟩ := exists_compact_subset hD hxD
    exact ⟨L, mem_interior_iff_mem_nhds.1 hxL, hb.exists_nonneg hLD hL⟩
  choose L hL C hC0 hC using hloc
  obtain ⟨t, htK⟩ := hK.elim_nhds_subcover' L hL
  refine ⟨∑ x ∈ t, C x.1 x.2, fun s hs y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htK hy)
  exact (hC x.1 x.2 s hs y hyx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun x : K => C x.1 x.2) (fun x _ => hC0 x.1 x.2) hx)
    (Real.exp_pos _).le)

/-- A map smooth up to time zero with exponentially decaying derivatives satisfies the bound for
all times after zero. -/
theorem exists_bound_Ici (hQ : IsOpen Q) {f : ℝ × E → V}
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ Q)) (h : DecayBound Q m r f) {K : Set E} (hK : IsCompact K)
    (hKQ : K ⊆ Q) :
    ∃ C, ∀ t ≥ (0 : ℝ), ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m f (Ici 0 ×ˢ Q) (t, x)‖ ≤ C * Real.exp (-r * t) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg hKQ hK
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Q) :=
    UniqueDiffOn.prod (uniqueDiffOn_Ici 0) hQ.uniqueDiffOn
  have hc := (hf.continuousOn_iteratedFDerivWithin (m := m) (WithTop.coe_le_coe.2 le_top) hu).mono
    (prod_mono Icc_subset_Ici_self hKQ : Icc (0 : ℝ) 1 ×ˢ K ⊆ Ici (0 : ℝ) ×ˢ Q)
  obtain ⟨C', hC'⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max C (max C' 0 * Real.exp |r|), fun t ht x hx => ?_⟩
  rcases le_total 1 t with h1 | h1
  · have hat : ContDiffAt ℝ ∞ f (t, x) :=
      hf.contDiffAt (prod_mem_nhds (Ici_mem_nhds (one_pos.trans_le h1))
        (hQ.mem_nhds (hKQ hx)))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hat.of_le (WithTop.coe_le_coe.2 le_top))
      ⟨ht, hKQ hx⟩]
    exact (hC t h1 x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine ((hC' (t, x) ⟨⟨ht, h1⟩, hx⟩).trans (le_max_left _ 0)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc]
    refine le_mul_of_one_le_right (le_max_right _ _) ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith [le_abs_self r, neg_abs_le r]

end SmoothDecay

end
