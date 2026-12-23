/-
Double points of a holomorphic curve and its translates.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Deck
import Canon.Lemmas.EmbeddedContact.Adjunction.TwoSolutions

/-!
# Double points of translates

A holomorphic curve in a flow box is tangent to the Reeb direction and the line where the derivative
of its base vanishes.  Near such a point of order `m` its small translates along the line meet it in
at least `m` points, and infinitely often in one more if the curve is not immersed there.

## Main results

* `EmbeddedContact.IsFlowBoxCurve.exists_pairs`: double points near a tangency.
* `EmbeddedContact.IsFlowBoxCurve.frequently_exists_pairs`: one more near a critical point.
-/

open Complex Filter Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder exists_eq_of_norm_dbar_le
  frequently_exists_ne_of_norm_dbar_le)
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {j : ℝ × ℂ → ℂ →L[ℝ] ℂ} {l : ℂ → ℂ →L[ℝ] ℝ} {W Q w : ℂ → ℂ} {ζ₀ : ℂ} {m : ℕ}

/-- If a curve has countably many double points, then the deck transformations move its points. -/
theorem IsDeck.frequently_sub_ne_zero (hw : IsDeck Q w ζ₀) {N₀ : Set ℂ} (hN₀ : N₀ ∈ 𝓝 ζ₀)
    (hi : {ζ ∈ N₀ | ∃ ζ' ∈ N₀, ζ' ≠ ζ ∧ Q ζ' = Q ζ ∧ W ζ' = W ζ}.Countable) :
    ∃ᶠ ζ in 𝓝 ζ₀, W ζ - W (w ζ) ≠ 0 := by
  have ht : Tendsto w (𝓝 ζ₀) (𝓝 ζ₀) := by
    simpa [hw.apply_self] using hw.contDiffAt.continuousAt.tendsto
  refine ((mem_closure_iff_frequently.1 ((hi.insert ζ₀).dense_compl ℝ ζ₀)).and_eventually
    ((eventually_nhdsWithin_iff.1 hw.eventually).and (hw.apply_comp.and
      ((eventually_mem_set.2 hN₀).and (ht.eventually hN₀))))).mono ?_
  rintro ζ ⟨h1, h2, h3, h4, h5⟩ h6
  exact h1 (Or.inr ⟨h4, w ζ, h5, (h2 fun h => h1 (Or.inl h)).2.2, h3, (sub_eq_zero.1 h6).symm⟩)

/-- Near the point the solutions for all deck transformations are different pairs. -/
theorem IsFlowBoxCurve.exists_isDeck_pairs (h : IsFlowBoxCurve j l W Q ζ₀)
    (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m) {N : Set ℂ} (hN : N ∈ 𝓝 ζ₀) :
    ∃ w : Fin m → ℂ → ℂ, (∀ i, IsDeck Q (w i) ζ₀) ∧ ∃ N' ∈ 𝓝 ζ₀, ∀ c : ℝ, c ≠ 0 →
      ∀ T : Finset (Fin m × ℂ), (∀ t ∈ T, t.2 ∈ N' ∧ W t.2 - W (w t.1 t.2) = c) →
        ∃ S : Finset (ℂ × ℂ), S.card = T.card ∧
          ∀ r ∈ S, r.1 ∈ N ∧ r.2 ∈ N ∧ Q r.1 = Q r.2 ∧ W r.1 = W r.2 + c := by
  classical
  obtain ⟨w, hw, hinj⟩ := h.exists_isDeck hm
  have ht (i : Fin m) : Tendsto (w i) (𝓝 ζ₀) (𝓝 ζ₀) := by
    simpa [(hw i).apply_self] using (hw i).contDiffAt.continuousAt.tendsto
  have hN' : ∀ᶠ ζ in 𝓝 ζ₀, (ζ ∈ N ∧ ∀ i, w i ζ ∈ N ∧ Q (w i ζ) = Q ζ) ∧
      (ζ ≠ ζ₀ → Function.Injective fun i => w i ζ) :=
    ((eventually_mem_set.2 hN).and (eventually_all.2 fun i =>
      ((ht i).eventually hN).and (hw i).apply_comp)).and (eventually_nhdsWithin_iff.1 hinj)
  refine ⟨w, hw, _, hN', fun c hc T hT => ⟨T.image fun t => (t.2, w t.1 t.2),
    Finset.card_image_of_injOn fun t ht t' _ h => ?_, fun r hr => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext ((hT t ht).1.2 (fun h3 => hc ?_) (h2.trans (by rw [h1]))) h1
    simpa [h3, (hw t.1).apply_self] using (hT t ht).2.symm
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hT t ht
    exact ⟨h1, (h2 t.1).1, (h2 t.1).2.symm, sub_eq_iff_eq_add'.1 h3⟩

/-- The difference of two branches is of class `C¹`. -/
theorem IsDeck.contDiffAt_sub (hw : IsDeck Q w ζ₀) (hW : ContDiffAt ℝ ∞ W ζ₀) :
    ContDiffAt ℝ 1 (fun ζ => W ζ - W (w ζ)) ζ₀ :=
  (hW.of_le ENat.LEInfty.out).sub (ContDiffAt.comp ζ₀ (by
    rw [hw.apply_self]
    exact hW.of_le ENat.LEInfty.out) hw.contDiffAt)

/-- The pairs of a point and its image under a deck transformation take all small differences. -/
theorem IsFlowBoxCurve.eventually_exists_sub_eq (h : IsFlowBoxCurve j l W Q ζ₀)
    (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m) {N₀ : Set ℂ} (hN₀ : N₀ ∈ 𝓝 ζ₀)
    (hi : {ζ ∈ N₀ | ∃ ζ' ∈ N₀, ζ' ≠ ζ ∧ Q ζ' = Q ζ ∧ W ζ' = W ζ}.Countable) {N : Set ℂ}
    (hN : N ∈ 𝓝 ζ₀) (hw : IsDeck Q w ζ₀) :
    ∀ᶠ c : ℝ in 𝓝 0, ∃ ζ ∈ N, W ζ - W (w ζ) = c := by
  obtain ⟨C, hC⟩ := h.exists_norm_dbar_le (hm.eventually_ne_zero.mono fun ζ h h0 => h (by
    rw [h0, zero_apply])) hw
  refine (continuous_ofReal.tendsto' 0 0 ofReal_zero).eventually
    (exists_eq_of_norm_dbar_le (C := |C|)
      (((hw.contDiffAt_sub h.contDiffAt).eventually (by simp)).mono fun ζ h => h.continuousAt)
      (hC.mono fun ζ hζ => ⟨hζ.1, hζ.2.trans (mul_le_mul (le_abs_self C) (abs_im_le_norm _)
        (abs_nonneg _) (abs_nonneg _))⟩) ?_ (hw.frequently_sub_ne_zero hN₀ hi) hN)
  rw [hw.apply_self, sub_self]

/-- **Double points of translates near a tangency.**  If the base curve has order `m` at the point,
then the small translates of the curve meet it in at least `m` points nearby. -/
theorem IsFlowBoxCurve.exists_pairs (h : IsFlowBoxCurve j l W Q ζ₀)
    (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m) {N₀ : Set ℂ} (hN₀ : N₀ ∈ 𝓝 ζ₀)
    (hi : {ζ ∈ N₀ | ∃ ζ' ∈ N₀, ζ' ≠ ζ ∧ Q ζ' = Q ζ ∧ W ζ' = W ζ}.Countable) {N : Set ℂ}
    (hN : N ∈ 𝓝 ζ₀) : ∀ᶠ c : ℝ in 𝓝[≠] 0, ∃ S : Finset (ℂ × ℂ), S.card = m ∧
      ∀ r ∈ S, r.1 ∈ N ∧ r.2 ∈ N ∧ Q r.1 = Q r.2 ∧ W r.1 = W r.2 + c := by
  classical
  obtain ⟨w, hw, N', hN', hpairs⟩ := h.exists_isDeck_pairs hm hN
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_all.2 fun i =>
    h.eventually_exists_sub_eq hm hN₀ hi hN' (hw i)), self_mem_nhdsWithin] with c hc hc0
  choose f hf using hc
  obtain ⟨S, hS, hS'⟩ := hpairs c hc0 (Finset.univ.image fun i => (i, f i)) (by simpa using hf)
  refine ⟨S, ?_, hS'⟩
  rw [hS, Finset.card_image_of_injective _ fun i k h => (Prod.mk.inj h).1, Finset.card_univ,
    Fintype.card_fin]

/-- **One more double point near a critical point.**  If the curve is not immersed at the point and
the base curve has order `m` there, then arbitrarily small translates meet it in at least `m + 1`
points nearby. -/
theorem IsFlowBoxCurve.frequently_exists_pairs (h : IsFlowBoxCurve j l W Q ζ₀)
    (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m) (h0 : fderiv ℝ Q ζ₀ = 0)
    (hW : fderiv ℝ W ζ₀ = 0) {N₀ : Set ℂ} (hN₀ : N₀ ∈ 𝓝 ζ₀)
    (hi : {ζ ∈ N₀ | ∃ ζ' ∈ N₀, ζ' ≠ ζ ∧ Q ζ' = Q ζ ∧ W ζ' = W ζ}.Countable) {N : Set ℂ}
    (hN : N ∈ 𝓝 ζ₀) : ∃ᶠ c : ℝ in 𝓝[≠] 0, ∃ S : Finset (ℂ × ℂ), S.card = m + 1 ∧
      ∀ r ∈ S, r.1 ∈ N ∧ r.2 ∈ N ∧ Q r.1 = Q r.2 ∧ W r.1 = W r.2 + c := by
  classical
  -- the order is positive
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero fun hm0 => ?_
    obtain h1 | ⟨m', q, hq, -, hqm, hm'⟩ := h.eventually_eq_zero_or_exists_pow
    · obtain ⟨ζ, h2, h3⟩ := (hm.eventually_ne_zero.and
        (eventually_nhdsWithin_of_eventually_nhds h1)).exists
      exact h2 (by rw [h3]; rfl)
    · obtain rfl : m = m' := by exact_mod_cast hm.unique hm'
      have h2 := hqm.self_of_nhds
      rw [h0, hm0, pow_zero, one_mul] at h2
      exact hq (h2.symm.trans (map_zero _))
  obtain ⟨w, hw, N', hN', hpairs⟩ := h.exists_isDeck_pairs hm hN
  let i₀ : Fin m := ⟨0, hm0⟩
  obtain ⟨C, hC⟩ := h.exists_norm_dbar_le (hm.eventually_ne_zero.mono fun ζ h h0 => h (by
    rw [h0, zero_apply])) (hw i₀)
  have hd : HasFDerivAt (fun ζ => W ζ - W (w i₀ ζ)) (0 : ℂ →L[ℝ] ℂ) ζ₀ := by
    have h1 : HasFDerivAt W (0 : ℂ →L[ℝ] ℂ) ζ₀ :=
      hW ▸ (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt W (0 : ℂ →L[ℝ] ℂ) (w i₀ ζ₀) := by rwa [(hw i₀).apply_self]
    exact (h1.sub (h2.comp ζ₀ ((hw i₀).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt)).congr_fderiv (by simp)
  refine ((frequently_exists_ne_of_norm_dbar_le
    ((((hw i₀).contDiffAt_sub h.contDiffAt).eventually (by simp)).mono fun ζ h => h.continuousAt) hC
    (by rw [(hw i₀).apply_self, sub_self]) hd ((hw i₀).frequently_sub_ne_zero hN₀ hi)
    hN').and_eventually ((eventually_nhdsWithin_of_eventually_nhds (eventually_all.2 fun i =>
      h.eventually_exists_sub_eq hm hN₀ hi hN' (hw i))).and self_mem_nhdsWithin)).mono ?_
  rintro c ⟨⟨ζ, hζ, ζ', hζ', hne, h1, h2⟩, hc, hc0⟩
  choose f hf using hc
  obtain ⟨x, hx, hxc, hxf⟩ : ∃ x ∈ N', W x - W (w i₀ x) = c ∧ x ≠ f i₀ := by
    by_cases h3 : ζ = f i₀
    · exact ⟨ζ', hζ', h2, fun h4 => hne (h3.trans h4.symm)⟩
    · exact ⟨ζ, hζ, h1, h3⟩
  obtain ⟨S, hS, hS'⟩ := hpairs c hc0 (insert (i₀, x) (Finset.univ.image fun i => (i, f i)))
    (by simpa using ⟨⟨hx, hxc⟩, hf⟩)
  refine ⟨S, ?_, hS'⟩
  rw [hS, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    fun i k h => (Prod.mk.inj h).1, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, not_exists, not_and]
  rintro i rfl h3
  exact hxf h3.symm

end EmbeddedContact
