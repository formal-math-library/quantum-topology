/-
The winding number of closed curves that depend on a parameter.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts

/-!
# Winding numbers in families

## Main results

* `EmbeddedContact.Ends.HasWinding.of_isPreconnected`: the winding number of closed curves without
  zeros does not depend on a parameter.
* `EmbeddedContact.Ends.HasWinding.prod_pairs`: products over all pairs of different indices.
-/

open Complex Filter Set Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {T : ℝ} {k : ℤ}

/-- **The winding number in a family** of closed curves without zeros is constant. -/
theorem HasWinding.of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S) {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (S ×ˢ univ)) (h0 : ∀ s ∈ S, ∀ t, F (s, t) ≠ 0) (hT : 0 < T)
    (hp : ∀ s ∈ S, ∀ t, F (s, t + T) = F (s, t)) {s s' : ℝ} (hs : s ∈ S) (hs' : s' ∈ S)
    (h : HasWinding (fun t => F (s, t)) T k) : HasWinding (fun t => F (s', t)) T k := by
  have hF' : Continuous fun p : S × ℝ => F (p.1, p.2) :=
    hF.comp_continuous (f := fun p : S × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩
  have hc (s : S) : Continuous fun t => F (s, t) := hF'.comp (.prodMk_right s)
  have hpT (s : S) : F (s, T) = F (s, 0) := by simpa using hp s s.2 0
  choose k' hk' using fun s : S => exists_hasWinding (hc s) (h0 s s.2) (hpT s)
  have h1 : IsLocallyConstant k' := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    have h2 : ∀ᶠ x : S in 𝓝 s, ∀ t ∈ Icc 0 T, ‖F (x, t) - F (s, t)‖ < ‖F (s, t)‖ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have h3 : Continuous fun p : S × ℝ => ‖F (p.1, p.2) - F (s, p.2)‖ :=
        (hF'.sub ((hc s).comp continuous_snd)).norm
      refine h3.continuousAt.eventually_lt ((hc s).comp continuous_snd).norm.continuousAt ?_
      simpa using h0 s s.2 t
    filter_upwards [h2] with x hx
    refine (hk' x).unique
      ((hk' s).of_norm_sub_lt (hc s) (hpT s) (hc x) (hpT x) (r := 1) fun t => ?_)
    have h3 : Function.Periodic (fun t => ‖F (x, t) - F (s, t)‖ - ‖F (s, t)‖) T := fun t => by
      simp only [hp x x.2, hp s s.2]
    obtain ⟨t', ht', h4⟩ := h3.exists_mem_Ico₀ hT t
    have h5 := sub_neg.2 (hx t' (Ico_subset_Icc_self ht'))
    rw [← h4] at h5
    simpa using sub_neg.1 h5
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have h2 := h1.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨s', hs'⟩
  exact ((hk' ⟨s, hs⟩).unique h).symm.trans h2 ▸ hk' ⟨s', hs'⟩

/-- The winding number of a quotient. -/
theorem HasWinding.div {f g : ℝ → ℂ} {T : ℝ} {k l : ℤ} (hf : HasWinding f T k)
    (hg : HasWinding g T l) : HasWinding (fun t => f t / g t) T (k - l) := by
  obtain ⟨h0, φ, hφ, h1, h2⟩ := hf
  obtain ⟨h0', φ', hφ', h1', h2'⟩ := hg
  refine ⟨fun t => div_ne_zero (h0 t) (h0' t), fun t => φ t - φ' t, hφ.sub hφ', fun t => ?_, ?_⟩
  · have h3 : 2 * Real.pi * (φ t - φ' t : ℝ) * I =
        2 * Real.pi * φ t * I - 2 * Real.pi * φ' t * I := by
      push_cast
      ring
    rw [h3, exp_sub, norm_div, ofReal_div, div_mul_div_comm, ← h1, ← h1']
  · push_cast
    linarith

open Classical in
/-- **The product over all pairs** in a family that is periodic up to the order. -/
theorem HasWinding.prod_pairs {ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    {D : ι → ι → ℝ × ℝ → ℂ} (hD : ∀ i j, i ≠ j → ContinuousOn (D i j) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ i j, i ≠ j → ∀ e ∈ Icc (0 : ℝ) 1, ∀ t, D i j (e, t) ≠ 0)
    (hπ : ∀ i j, ∀ e ∈ Icc (0 : ℝ) 1, ∀ t, D i j (e, t + 1) = D (π i) (π j) (e, t)) {W : ℤ}
    (h : HasWinding (fun t => ∏ p : ι × ι with p.1 ≠ p.2, D p.1 p.2 (0, t)) 1 W) :
    HasWinding (fun t => ∏ p : ι × ι with p.1 ≠ p.2, D p.1 p.2 (1, t)) 1 W := by
  have hF : ContinuousOn (fun q => ∏ p : ι × ι with p.1 ≠ p.2, D p.1 p.2 q)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_finsetProd _ fun p hp => hD _ _ (Finset.mem_filter.1 hp).2
  refine HasWinding.of_isPreconnected isPreconnected_Icc hF (fun e he t =>
      Finset.prod_ne_zero_iff.2 fun p hp => h0 _ _ (Finset.mem_filter.1 hp).2 e he t) one_pos
    (fun e he t => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h
  rw [Finset.prod_filter, Finset.prod_filter, ← (π.prodCongr π).prod_comp fun p : ι × ι =>
    if p.1 ≠ p.2 then D p.1 p.2 (e, t) else 1]
  simp [hπ _ _ e he]

end EmbeddedContact.Ends
