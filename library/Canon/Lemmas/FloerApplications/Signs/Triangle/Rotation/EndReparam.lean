/-
Limits at ends read through a change of coordinates that is asymptotically affine.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus

/-!
# Limits at ends under asymptotic translations and half turns

A map of the strip that deep in an end is a translation or a half turn followed by one, up to an
error with limit zero, carries limits at the corresponding end to limits.

## Main results

* `FloerAnalysis.Orientation.EndLimit.comp_near`: the composite has the limit read in the new
  abscissa.
-/

open Set HeegaardFloer
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip
  halfStrip_subset_strip)
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation.EndLimit

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Asymptotically affine changes of coordinates.**  If deep in the end `σ` the map `Φ` is
`η • p + v` for a sign `η` up to an error with limit zero, a function with a limit at the end
`η σ` composed with `Φ` has at `σ` that limit read at the abscissa `η s + v.1`. -/
theorem comp_near {f : ℝ × ℝ → F} {l : ℝ → F} {σ η : ℤˣ} (h : EndLimit f l (η * σ))
    {e Φ : ℝ × ℝ → ℝ × ℝ} (he : EndLimit e (fun _ => 0) σ) {v : ℝ × ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ((η : ℤ) : ℝ) * s + v.1 ∈ Icc (0 : ℝ) 1) {T₀ : ℝ}
    (hΦ : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ p = ((η : ℤ) : ℝ) • p + v + e p ∧ Φ p ∈ strip) :
    EndLimit (f ∘ Φ) (fun s => l (((η : ℤ) : ℝ) * s + v.1)) σ := by
  set ρ := η * σ with hρ
  obtain ⟨T, δ, C, -, hT0, hC0, hδ, hb, hd⟩ := h.exists_bounds_ge 0
  obtain ⟨T₁, δ₁, C₁, hT₁, hT₁0, hC₁, hδ₁, hb₁, hd₁⟩ := he.exists_bounds_ge T₀
  have hcast : ((ρ : ℤ) : ℝ) = ((η : ℤ) : ℝ) * ((σ : ℤ) : ℝ) := by
    rw [hρ]; push_cast; ring
  have habs : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hsq : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hηsq : ((η : ℤ) : ℝ) * ((η : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  have hes : ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * (endMap σ p).2 = p.2 := fun p => by
    rw [endMap_apply, ← mul_assoc, hsq, one_mul]
  -- the map in the coordinates of the two ends
  set T' := max T₁ (T + |v.2| + C₁) with hT'
  have hpre : ∀ p ∈ halfStrip T', endMap σ p ∈ strip ∧
      Φ (endMap σ p) = ((η : ℤ) : ℝ) • endMap σ p + v + e (endMap σ p) ∧
        Φ (endMap σ p) ∈ strip := fun p hp => by
    have hs := endMap_mem_strip σ (halfStrip_subset_strip T' hp)
    refine ⟨hs, hΦ _ hs ?_⟩
    rw [hes]
    exact hT₁.trans ((le_max_left _ _).trans hp.2)
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p => endMap ρ (Φ (endMap σ p)) with hΨ
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (endMap ρ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((η : ℤ) : ℝ) • (endMap σ).toContinuousLinearEquiv.toContinuousLinearMap) with hL
  set E : ℝ × ℝ → ℝ × ℝ := fun p => endMap ρ (e (endMap σ p)) with hE
  have hΨeq : ∀ p ∈ halfStrip T', Ψ p = L p + (endMap ρ v + E p) := fun p hp => by
    rw [hΨ]
    simp only [(hpre p hp).2.1, map_add, hE, hL, add_assoc]
    rfl
  have hEsmall : ∀ p ∈ halfStrip T', ‖e (endMap σ p)‖ ≤ C₁ * Real.exp (-δ₁ * p.2) := fun p hp => by
    simpa using hd₁ p ⟨hp.1, show T₁ ≤ p.2 from (le_max_left _ _).trans hp.2⟩
  have hsnd : ∀ p ∈ halfStrip T', p.2 - |v.2| - C₁ ≤ (Ψ p).2 := fun p hp => by
    have e1 : (Ψ p).2 = p.2 + ((ρ : ℤ) : ℝ) * (v.2 + (e (endMap σ p)).2) := by
      simp only [hΨ]
      rw [(hpre p hp).2.1]
      simp only [endMap_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hcast]
      linear_combination p.2 * (((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ)) * hηsq + p.2 * hsq
    have h2 : |(e (endMap σ p)).2| ≤ C₁ := ((norm_snd_le _).trans (hEsmall p hp)).trans
      (mul_le_of_le_one_right hC₁ (Real.exp_le_one_iff.2 (by
        nlinarith [show (0 : ℝ) ≤ p.2 from hT₁0.trans ((le_max_left _ _).trans hp.2)])))
    have h3 : |((ρ : ℤ) : ℝ) * (v.2 + (e (endMap σ p)).2)| ≤ |v.2| + C₁ := by
      rw [abs_mul, habs, one_mul]
      exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
    rw [e1]
    linarith [(abs_le.1 h3).1]
  have hmaps : MapsTo Ψ (halfStrip T') (halfStrip T) := fun p hp => by
    refine ⟨?_, ?_⟩
    · simp only [hΨ, endMap_fst]
      exact (hpre p hp).2.2.1
    · show T ≤ (Ψ p).2
      linarith [hsnd p hp, show T + |v.2| + C₁ ≤ p.2 from (le_max_right _ _).trans hp.2]
  have hU := uniqueDiffOn_halfStrip T'
  have hEb : HasBoundedDerivs E T' := hasBoundedDerivs_of_uniformBounds
    ((uniformBounds_of_hasBoundedDerivs (Transverse.hasBoundedDerivs_mono (le_max_left _ _)
      hb₁)).clm_comp
      (endMap ρ).toContinuousLinearEquiv.toContinuousLinearMap hU)
  have hΨd : ContDiffOn ℝ ∞ Ψ (halfStrip T') :=
    (L.contDiff.contDiffOn.add (contDiffOn_const.add hEb.1)).congr hΨeq
  have hfd : ∀ p ∈ halfStrip T', _root_.fderivWithin ℝ Ψ (halfStrip T') p =
      L + _root_.fderivWithin ℝ E (halfStrip T') p := fun p hp =>
    ((L.hasFDerivWithinAt.add (((hEb.1.differentiableOn (by simp)) p hp).hasFDerivWithinAt.const_add
      (endMap ρ v))).congr hΨeq (hΨeq p hp)).fderivWithin (hU p hp)
  have hfE : HasUniformDerivBounds ⊤
      (fun _ : Unit => _root_.fderivWithin ℝ Ψ (halfStrip T')) (halfStrip T') :=
    ((HasUniformDerivBounds.of_const (c := fun _ : Unit => L) fun _ => le_rfl).add
      (uniformBounds_of_hasBoundedDerivs hEb.fderivWithin) hU).congr fun _ p hp => hfd p hp
  have hfl := uniformBounds_of_hasBoundedDerivs hb
  refine ⟨h.contDiffOn_limit.comp (by fun_prop) fun s hs => hv s hs, T', ?_⟩
  have hl1 : LocallyLipschitzOn (Icc (0 : ℝ) 1) l :=
    (h.contDiffOn_limit.of_le (by exact_mod_cast le_top)).locallyLipschitzOn (convex_Icc 0 1)
  obtain ⟨K, hK⟩ := hl1.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨min δ δ₁, C * Real.exp (δ * (|v.2| + C₁)) + K * C₁, lt_min hδ hδ₁, ?_, ?_⟩
  · refine Transverse.hasBoundedDerivs_congr (f := (f ∘ endMap ρ) ∘ Ψ) ⟨hb.1.comp hΨd hmaps,
      fun n => ?_⟩ fun p _ => by simp [hΨ, endMap_endMap]
    obtain ⟨D, -, hD⟩ := hfl.exists_forall_le n le_top
    obtain ⟨B, -, hB⟩ := hfE.exists_forall_le n le_top
    refine ⟨n.factorial * D * (max B 1) ^ n, fun p hp => ?_⟩
    refine norm_iteratedFDerivWithin_comp_le hb.1 hΨd (by exact_mod_cast le_top)
      (uniqueDiffOn_halfStrip T) hU hmaps hp (fun j hj => hD j hj () _ (hmaps hp))
      fun j hj1 hjn => ?_
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin hU hp]
    exact ((hB i (by omega) () p hp).trans (le_max_left _ _)).trans
      (le_self_pow₀ (le_max_right _ _) (by omega))
  · intro p hp
    have hp0 : (0 : ℝ) ≤ p.2 := hT₁0.trans ((le_max_left _ _).trans hp.2)
    have e1 : f (Φ (endMap σ p)) = f (endMap ρ (Ψ p)) := by simp [hΨ, endMap_endMap]
    have e2 : (Ψ p).1 = ((η : ℤ) : ℝ) * p.1 + v.1 + (e (endMap σ p)).1 := by
      simp [hΨ, (hpre p hp).2.1, endMap_fst]
    simp only [Function.comp_apply]
    rw [e1]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (l (Ψ p).1) _).trans ?_
    rw [add_mul]
    refine add_le_add ((hd _ (hmaps hp)).trans ?_) ?_
    · rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
      nlinarith [hsnd p hp, min_le_left δ δ₁]
    · refine ((hK.norm_sub_le (hmaps hp).1 (hv _ hp.1)).trans ?_)
      rw [e2, add_sub_cancel_left, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ((hEsmall p hp).trans ?_)) K.2
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        nlinarith [min_le_right δ δ₁])) hC₁

end FloerAnalysis.Orientation.EndLimit
