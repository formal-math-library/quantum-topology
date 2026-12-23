/-
What does not change along paths and at births is the same for all Morse functions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Bordism
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.BirthCancel.Inserted
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.GenericPath

/-!
# Invariants of Morse functions on a bordism

A generic path cuts into paths of Morse functions and births, and each birth is a cancelling pair
inserted in a band inside the interval.  So whatever is unchanged along paths of Morse functions
and by cancelling pairs is the same for any two Morse functions on a bordism of dimension three.

## Main results

* `BordismPresentation.IsMorseFunctionOn.apply_eq_of_invariant`.
-/

open scoped Manifold ContDiff Topology
open Set Filter BordismB

noncomputable section

namespace BordismPresentation

variable {M N : ClosedOrientedManifold 2} {W : BordismB M N} {F : ℝ → W.carrier → ℝ} {a b : ℝ}

/-- A stretch of a family adapted to fixed collars on which all members are Morse is a path of
Morse functions. -/
theorem isMorsePath_of_uIcc
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × W.carrier => F q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        F t (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        F t (W.outCollar p) = b - p.1.1 0)
    {s t : ℝ} (h : ∀ r ∈ Icc s t, IsMorseFunctionOn W (F r) a b) (hst : s ≤ t) :
    IsMorsePath W a b (F s) (F t) := by
  obtain ⟨ε, hε, hcol⟩ := hcol
  refine ⟨fun r x => F (s + r * (t - s)) x, hF.comp
    (((by fun_prop : ContDiff ℝ ∞ fun r : ℝ => s + r * (t - s)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd), by simp, by simp, ⟨ε, hε, fun r => hcol _⟩,
    fun r hr => h _ ⟨?_, ?_⟩⟩
  · nlinarith [hr.1]
  · nlinarith [hr.2]

/-- Morse functions joined by paths have the same value under whatever is unchanged along
paths. -/
theorem MorseJoined.apply_eq {α : Sort*} {Φ : (W.carrier → ℝ) → α}
    (hΦ : ∀ f g, IsMorsePath W a b f g → Φ f = Φ g) {f g : W.carrier → ℝ}
    (h : MorseJoined W a b f g) : Φ f = Φ g := by
  induction h with
  | rel f g h => exact hΦ f g h
  | refl f => rfl
  | symm f g _ ih => exact ih.symm
  | trans f g k _ _ ih ih' => exact ih.trans ih'

/-- **Invariants of Morse functions.**  What is unchanged along paths of Morse functions and by
cancelling pairs in bands inside the interval is the same for any two Morse functions. -/
theorem IsMorseFunctionOn.apply_eq_of_invariant {f₀ f₁ : W.carrier → ℝ}
    (h₀ : IsMorseFunctionOn W f₀ a b) (h₁ : IsMorseFunctionOn W f₁ a b) {α : Sort*}
    {Φ : (W.carrier → ℝ) → α} (hpath : ∀ f g, IsMorsePath W a b f g → Φ f = Φ g)
    (hpair : ∀ (G G' : W.carrier → ℝ) (p q : W.carrier) (c η : ℝ) (k : ℕ),
      IsMorseFunctionOn W G a b → IsMorseFunctionOn W G' a b →
      IsCancellingPair (𝓡∂ (2 + 1)) G G' p q c η k → a < c - η → c + η < b → Φ G = Φ G') :
    Φ f₀ = Φ f₁ := by
  obtain ⟨F, hF, hF0, hF1, hcol, hval, T, hT, hTm, hTb⟩ := h₀.exists_generic_path h₁
  suffices ∀ (n : ℕ) (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ∉ T → t ∉ T →
      (T.filter fun r => s < r ∧ r < t).card ≤ n → s ≤ t → Φ (F s) = Φ (F t) by
    rw [← hF0, ← hF1]
    exact this _ 0 1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (fun h => lt_irrefl _ (hT h).1) (fun h => lt_irrefl _ (hT h).2) le_rfl zero_le_one
  have hfree : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ∉ T → t ∉ T →
      (∀ r ∈ T, ¬(s < r ∧ r < t)) → s ≤ t → Φ (F s) = Φ (F t) := by
    intro s t hs ht hsT htT hno hst
    refine hpath _ _ (isMorsePath_of_uIcc hF hcol (fun r hr => hTm r
      ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ fun hrT => hno r hrT ⟨?_, ?_⟩) hst)
    · exact hr.1.lt_of_ne fun e => hsT (e ▸ hrT)
    · exact hr.2.lt_of_ne fun e => htT (e ▸ hrT)
  intro n
  induction n with
  | zero =>
    intro s t hs ht hsT htT hn hst
    exact hfree s t hs ht hsT htT (Finset.filter_eq_empty_iff.1
      (Finset.card_eq_zero.1 (Nat.le_zero.1 hn))) hst
  | succ n ih =>
    intro s t hs ht hsT htT hn hst
    by_cases hex : ∀ r ∈ T, ¬(s < r ∧ r < t)
    · exact hfree s t hs ht hsT htT hex hst
    push Not at hex
    obtain ⟨τ, hτT, hsτ, hτt⟩ := hex
    have hnear : ∀ᶠ r in 𝓝 τ, r ∈ Ioo s t ∧ r ∉ (T : Set ℝ) \ {τ} :=
      (isOpen_Ioo.eventually_mem ⟨hsτ, hτt⟩).and
        (((T.finite_toSet.sdiff (t := {τ})).isClosed.isOpen_compl).eventually_mem
          (by simp : τ ∈ ((T : Set ℝ) \ {τ})ᶜ))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hnear
    obtain ⟨z, hz, hzn⟩ := hTb τ hτT
    obtain ⟨t₁, t₂, G, G', σ, σ', κ, c, η, ψ, hd₁, hd₂, hd₁₂, hG, hG', hbirth, -, hca, hcb,
        hj₁, hj₂⟩ := hz.exists_isBirthOn_morseJoined hF h₀.lt hcol
      (hval τ (Ioo_subset_Icc_self (hT hτT))) hzn hδ
    obtain ⟨p, q, k, hpq⟩ := hbirth.exists_isCancellingPair hG.contMDiff hG'.contMDiff
    have hstep : Φ (F t₁) = Φ (F t₂) :=
      (hj₁.apply_eq hpath).trans ((hpair G G' p q c η k hG hG' hpq hca hcb).trans
        (hj₂.apply_eq hpath).symm)
    -- a time on either side, in order
    obtain ⟨l, r, hl, hr, hlr⟩ : ∃ l r, (|l - τ| < δ ∧ l < τ) ∧ (|r - τ| < δ ∧ τ < r) ∧
        Φ (F l) = Φ (F r) := by
      rcases lt_trichotomy t₁ τ with h | h | h
      · exact ⟨t₁, t₂, ⟨hd₁, h⟩, ⟨hd₂, by nlinarith⟩, hstep⟩
      · simp [h] at hd₁₂
      · exact ⟨t₂, t₁, ⟨hd₂, by nlinarith⟩, ⟨hd₁, h⟩, hstep.symm⟩
    obtain ⟨⟨hsl, hlt⟩, hlT⟩ := hδ' (y := l) (by rw [Real.dist_eq]; exact hl.1)
    obtain ⟨⟨hsr, hrt⟩, hrT⟩ := hδ' (y := r) (by rw [Real.dist_eq]; exact hr.1)
    have hlT' : l ∉ T := fun h => hlT ⟨h, hl.2.ne⟩
    have hrT' : r ∉ T := fun h => hrT ⟨h, hr.2.ne'⟩
    have hless : ∀ u v : ℝ, s ≤ u → v ≤ t → ¬(u < τ ∧ τ < v) →
        (T.filter fun x => u < x ∧ x < v).card ≤ n := fun u v hu hv hτ => by
      have hsub : (T.filter fun x => u < x ∧ x < v) ⊂ T.filter fun x => s < x ∧ x < t := by
        refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2
          ⟨τ, Finset.mem_filter.2 ⟨hτT, hsτ, hτt⟩, fun h => hτ (Finset.mem_filter.1 h).2⟩
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hu hx.2.1, lt_of_lt_of_le hx.2.2 hv⟩
      have := Finset.card_lt_card hsub
      omega
    have hl01 : l ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hsl.le, hlt.le.trans ht.2⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hsr.le, hrt.le.trans ht.2⟩
    exact (ih s l hs hl01 hsT hlT' (hless s l le_rfl hlt.le fun h => lt_asymm h.2 hl.2)
      hsl.le).trans
      (hlr.trans (ih r t hr01 ht hrT' htT (hless r t hsr.le le_rfl fun h => lt_asymm h.1 hr.2)
        hrt.le))

end BordismPresentation
