/-
A wall through a gate ends on two arcs of the rim.
-/
import Canon.Lemmas.FerromagneticPoint.GateErrors
import Canon.Lemmas.FerromagneticPoint.LongWalls

/-!
# The ends of a wall

The told sets `A` and `S` lie on the boundary of a planar network.  If their relative sign is
undecided, then the truth and a sample of its posterior may differ by a wall between the two sets.
This wall has two ends on the rim, and truth and sample can both be turned behind it.  So the sign
is undecided even if the spins on the rim are told, except for two arcs at the ends of the wall.

## Main results

* `ComparisonTheorems.RandomBond.exists_turn_between`: the two ends of a wall.
* `ComparisonTheorems.RandomBond.noiseMean_mul_setError_le_sum`: the landing in a planar network.
* `ComparisonTheorems.RandomBond.noiseMean_mul_setError_le_caps`: the landing in a box with a told column.
-/

open Finset

open scoped Classical

namespace ComparisonTheorems.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {A S : Set V}

/-- **The best guess as a rule**, also on every event that does not see the relative sign. -/
theorem exists_rule_eq_setError (hp : ∀ e, 0 < p e ∧ p e < 1) (hAS : Disjoint A S) :
    ∃ F : (E → ZMod 2) → ℝ, (∀ c, 0 ≤ F c) ∧
      (∀ c σ a b, a ≠ b → (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) →
        1 ≤ F c + F (c + cut ends σ)) ∧
      ∀ f : (E → ZMod 2) → ℝ, (∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) →
        f (c + cut ends σ) = f c) →
          noiseMean p (fun c => f c * F c) = noiseMean p fun c => f c * setError ends p A S c := by
  set w := toldWeight ends p (A ∪ S) with hw
  set u := border ends A with hu
  have hwσ : ∀ c σ a b, a ≠ b → (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) →
      w (c + cut ends σ) = w (c + u) := fun c σ a b hab ha hb => by
    have h1 : ∀ a b : ZMod 2, a ≠ b → a + 1 + b = 0 := by decide
    have h2 : c + cut ends σ = c + u + cut ends fun v => σ v + A.indicator 1 v + b :=
      funext fun e => by
        simp only [hu, border, Pi.add_apply, cut_apply]
        grind
    rw [h2, hw, toldWeight_add fun v hv => ?_]
    by_cases hvA : v ∈ A
    · rw [ha v hvA, Set.indicator_of_mem hvA, Pi.one_apply, h1 a b hab]
    · rw [hb v (hv.resolve_left hvA), Set.indicator_of_notMem hvA, add_zero,
        CharTwo.add_self_eq_zero]
  have hwu : ∀ c, w (c + u + u) = w c := fun c => congrArg w (border_add_border c)
  set F : (E → ZMod 2) → ℝ := fun c =>
    if w c < w (c + u) then 1 else if w (c + u) < w c then 0 else 1 / 2 with hF
  have hF1 : ∀ c c', w c' = w (c + u) → w (c' + u) = w c → F c + F c' = 1 ∧
      w c * F c + w c' * F c' = min (w c) (w c') := fun c c' h1 h2 => by
    simp only [hF, h1, h2]
    rcases lt_trichotomy (w c) (w (c + u)) with h3 | h3 | h3
    · simp [h3, h3.le, h3.not_gt]
    · norm_num [h3]
      ring
    · simp [h3, h3.le, h3.not_gt]
  refine ⟨F, fun c => ?_, fun c σ a b hab ha hb => (hF1 c _ (hwσ c σ a b hab ha hb) ?_).1.ge,
    fun f hf => ?_⟩
  · simp only [hF]
    split_ifs <;> norm_num
  · rw [add_right_comm, hwσ (c + u) σ a b hab ha hb, hwu]
  have h1 := sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing (A ∪ S)).subtype) (noise p)
    (f := fun c => f c * F c) fun c σ => by
      have h2 : ∀ c, w (c + cut ends σ) = w c := toldWeight_add σ.2
      change f (c + cut ends σ) * F (c + cut ends σ) = f c * F c
      rw [hf c σ 0 0 (fun v hv => σ.2 v (.inl hv)) fun v hv => σ.2 v (.inr hv)]
      simp only [hF, add_right_comm c (cut ends σ), h2]
  change noiseMean p (fun c => f c * F c) = (∑ t, w t * (f t * F t)) / _ at h1
  have h2 : ∑ t, w (t + u) * (f t * F (t + u)) = ∑ t, w t * (f t * F t) :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ fun t => by
      rw [Equiv.coe_addRight, apply_add_border hAS hf]
  have h3 : 2 * ∑ t, w t * (f t * F t) = ∑ t, f t * min (w t) (w (t + u)) := by
    rw [two_mul]
    nth_rw 2 [← h2]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← (hF1 t (t + u) rfl (hwu t)).2]
    ring
  rw [h1, noiseMean_mul_setError hp hAS hf, ← h3]
  exact (mul_div_mul_left _ _ two_ne_zero).symm

/-- **Turning behind a wall.** On an event that does not see the relative sign of `A` and `S`, this
sign is wrong at most twice as often as a rule `F` that tells every configuration from the one that
is turned behind the wall. -/
theorem noiseMean_mul_setError_le_two_mul (hp : ∀ e, 0 < p e ∧ p e < 1) {f F : (E → ZMod 2) → ℝ}
    (hf₀ : ∀ c, 0 ≤ f c) (hF : ∀ c, 0 ≤ F c) (hAS : Disjoint A S)
    (hf : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → f (c + cut ends σ) = f c)
    (h : ∀ τ : V → ZMod 2, (∀ v ∈ A, τ v = 1) → (∀ v ∈ S, τ v = 0) → ∃ χ : V → ZMod 2,
      (∀ v ∈ A, χ v = 0) ∧ (∀ v ∈ S, χ v = 1) ∧
      (∀ e, p e ≠ 1 / 2 → χ (ends e).1 = χ (ends e).2 ∨ τ (ends e).1 ≠ τ (ends e).2) ∧
      ∀ c, 1 ≤ F c + F (c + cut ends χ)) :
    noiseMean p (fun c => f c * setError ends p A S c) ≤ 2 * noiseMean p fun c => f c * F c := by
  have h2 : ∀ σ : V → ZMod 2, σ + σ = 0 := fun σ => funext fun w => CharTwo.add_self_eq_zero (σ w)
  have hcut1 : ∀ σ, cut ends (1 + σ) = cut ends σ := fun σ => funext fun e => by
    simp only [cut_apply, Pi.add_apply, Pi.one_apply]
    linear_combination (CharTwo.add_self_eq_zero (1 : ZMod 2))
  set w := toldWeight ends p (A ∪ S) with hw
  set u := border ends A with hu
  have hw0 : ∀ c, 0 < w c := toldWeight_pos hp
  have hn0 : ∀ c, 0 ≤ noise p c := fun c => (noise_pos hp c).le
  choose! χ hχA hχS hχ hχF using h
  -- the configurations of the two signs
  obtain ⟨P, hP⟩ : ∃ P : ZMod 2 → Finset (V → ZMod 2), ∀ a σ, σ ∈ P a ↔
      (∀ v ∈ A, σ v = a) ∧ ∀ v ∈ S, σ v = 0 :=
    ⟨fun a => {σ | (∀ v ∈ A, σ v = a) ∧ ∀ v ∈ S, σ v = 0}, fun a σ => by simp⟩
  have hwP0 : ∀ t, w t = ∑ σ ∈ P 0, noise p (t + cut ends σ) := fun t => by
    rw [hw, toldWeight_eq_sum]
    refine sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, hP, Set.mem_union, or_imp, forall_and]
  have hA1 : ∀ v ∈ S, A.indicator (1 : V → ZMod 2) v = 0 := fun v hv =>
    Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv) _
  have hA0 : ∀ v ∈ A, A.indicator (1 : V → ZMod 2) v = 1 := fun v hv =>
    Set.indicator_of_mem hv _
  have hwP1 : ∀ t, w (t + u) = ∑ σ ∈ P 1, noise p (t + cut ends σ) := fun t => by
    rw [hwP0]
    refine sum_nbij' (· + A.indicator 1) (· + A.indicator 1) (fun σ hσ => ?_) (fun σ hσ => ?_)
      (fun σ _ => ?_) (fun σ _ => ?_) fun σ _ => ?_
    · rw [hP] at hσ ⊢
      exact ⟨fun v hv => by rw [Pi.add_apply, hσ.1 v hv, hA0 v hv, zero_add],
        fun v hv => by rw [Pi.add_apply, hσ.2 v hv, hA1 v hv, zero_add]⟩
    · rw [hP] at hσ ⊢
      exact ⟨fun v hv => by rw [Pi.add_apply, hσ.1 v hv, hA0 v hv]; rfl,
        fun v hv => by rw [Pi.add_apply, hσ.2 v hv, hA1 v hv, zero_add]⟩
    · rw [add_assoc, h2, add_zero]
    · rw [add_assoc, h2, add_zero]
    · rw [map_add, hu, border, add_assoc, add_comm (cut ends σ)]
  -- the mean of the rule over the configurations of the sign `a`
  set B : ZMod 2 → (E → ZMod 2) → ℝ := fun a t =>
    ∑ σ ∈ P a, noise p (t + cut ends σ) * F (t + cut ends σ) with hB
  have hB0 : ∀ a t, 0 ≤ B a t := fun a t => sum_nonneg fun σ _ => mul_nonneg (hn0 _) (hF _)
  have key : ∀ t, w t * w (t + u) ≤ w (t + u) * B 0 t + w t * B 1 t := fun t => by
    set Φ : (V → ZMod 2) × (V → ZMod 2) → ℝ := fun z =>
      noise p (t + cut ends z.1) * noise p (t + cut ends z.2) with hΦ
    have hΦ0 : ∀ z, 0 ≤ Φ z := fun z => mul_nonneg (hn0 _) (hn0 _)
    have hτ : ∀ z ∈ P 0 ×ˢ P 1, (∀ v ∈ A, (z.1 + z.2) v = 1) ∧ ∀ v ∈ S, (z.1 + z.2) v = 0 :=
      fun z hz => by
        rw [mem_product, hP, hP] at hz
        exact ⟨fun v hv => by rw [Pi.add_apply, hz.1.1 v hv, hz.2.1 v hv, zero_add],
          fun v hv => by rw [Pi.add_apply, hz.1.2 v hv, hz.2.2 v hv, zero_add]⟩
    have h4 : ∑ z ∈ P 0 ×ˢ P 1, Φ z * F (t + cut ends z.1 + cut ends (χ (z.1 + z.2))) =
        ∑ z ∈ P 0 ×ˢ P 1, Φ z * F (t + cut ends z.2) := by
      set T : (V → ZMod 2) × (V → ZMod 2) → (V → ZMod 2) × (V → ZMod 2) := fun z =>
        (1 + (z.2 + χ (z.1 + z.2)), 1 + (z.1 + χ (z.1 + z.2))) with hT
      have h5 : ∀ z, (T z).1 + (T z).2 = z.1 + z.2 := fun z => by
        simp only [hT]
        linear_combination h2 1 + h2 (χ (z.1 + z.2))
      have h6 : ∀ z, T (T z) = z := fun z => by
        have h7 := h5 z
        refine Prod.ext ?_ ?_
        · change 1 + ((T z).2 + χ ((T z).1 + (T z).2)) = z.1
          rw [h7]
          linear_combination h2 1 + h2 (χ (z.1 + z.2))
        · change 1 + ((T z).1 + χ ((T z).1 + (T z).2)) = z.2
          rw [h7]
          linear_combination h2 1 + h2 (χ (z.1 + z.2))
      have h7 : ∀ z ∈ P 0 ×ˢ P 1, T z ∈ P 0 ×ˢ P 1 := fun z hz => by
        have h8 := hτ z hz
        have h9 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [mem_product, hP, hP] at hz ⊢
        simp only [hT, Pi.add_apply, Pi.one_apply]
        refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
        · rw [hz.2.1 v hv, hχA _ h8.1 h8.2 v hv, add_zero, h9]
        · rw [hz.2.2 v hv, hχS _ h8.1 h8.2 v hv, zero_add, h9]
        · rw [hz.1.1 v hv, hχA _ h8.1 h8.2 v hv, add_zero, add_zero]
        · rw [hz.1.2 v hv, hχS _ h8.1 h8.2 v hv, zero_add, h9]
      refine sum_nbij' T T h7 h7 (fun z _ => h6 z) (fun z _ => h6 z) fun z hz => ?_
      have h8 := hτ z hz
      have h9 := noise_add_cut_mul ends p t z.1 z.2 (χ (z.1 + z.2)) (hχ _ h8.1 h8.2)
      simp only [hΦ, hT, hcut1]
      rw [add_assoc t, ← map_add, ← h9]
      ring
    calc w t * w (t + u) = ∑ z ∈ P 0 ×ˢ P 1, Φ z := by
          rw [hwP0, hwP1, sum_mul_sum, ← sum_product']
      _ ≤ ∑ z ∈ P 0 ×ˢ P 1, (Φ z * F (t + cut ends z.1) +
          Φ z * F (t + cut ends z.1 + cut ends (χ (z.1 + z.2)))) := by
        refine sum_le_sum fun z hz => ?_
        have h5 := hτ z hz
        have h6 := mul_le_mul_of_nonneg_left (hχF _ h5.1 h5.2 (t + cut ends z.1)) (hΦ0 z)
        rwa [mul_one, mul_add] at h6
      _ = _ := by
        rw [sum_add_distrib, h4, hwP1, hwP0]
        simp only [hB, hΦ]
        rw [sum_product, sum_product, sum_mul_sum, sum_mul_sum, sum_comm (s := P 1)]
        congr 1
        · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  -- means over the observations
  have hmean : ∀ (a : ZMod 2) (φ g : (E → ZMod 2) → ℝ), (∀ σ ∈ P a, ∀ c, φ (c + cut ends σ) = φ c) →
      ∑ t, φ t * ∑ σ ∈ P a, g (t + cut ends σ) = (P a).card * ∑ c, φ c * g c := fun a φ g hφ => by
    rw [sum_congr rfl fun t _ => mul_sum (P a) _ (φ t), sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun σ hσ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (cut ends σ)) fun c => φ c * g c]
    exact sum_congr rfl fun t _ => by rw [Equiv.coe_addRight, hφ σ hσ]
  have hN : (0 : ℝ) < (P 0).card := Nat.cast_pos.2 (card_pos.2 ⟨0, (hP _ _).2 ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩⟩)
  have hcard : ((P 1).card : ℝ) = (P 0).card := by
    have h4 := hmean 0 (fun _ => 1) (noise p) fun _ _ _ => rfl
    have h5 := hmean 1 (fun _ => 1) (noise p) fun _ _ _ => rfl
    simp only [one_mul, sum_noise, mul_one, ← hwP0, ← hwP1] at h4 h5
    rw [← h4, ← h5]
    exact Equiv.sum_comp (Equiv.addRight u) w
  have hfP : ∀ a, ∀ σ ∈ P a, ∀ c, f (c + cut ends σ) = f c := fun a σ hσ c =>
    hf c σ a 0 ((hP _ _).1 hσ).1 ((hP _ _).1 hσ).2
  have h5 : ∀ a, (P a).card = (P 0).card → ∑ t, f t * B a t =
      (P 0).card * noiseMean p fun c => f c * F c := fun a ha => by
    have h6 := hmean a f (fun c => noise p c * F c) (hfP a)
    rw [ha] at h6
    rw [h6]
    exact congrArg _ (sum_congr rfl fun c _ => by ring)
  have h6 := h5 0 rfl
  have h7 := h5 1 (Nat.cast_injective hcard)
  have h8 : ∑ t, f t * min (w t) (w (t + u)) ≤ ∑ t, (2 * (f t * B 0 t) + 2 * (f t * B 1 t)) := by
    refine sum_le_sum fun t _ => ?_
    have h9 := key t
    have h10 := hw0 t
    have h11 := hw0 (t + u)
    have h12 : min (w t) (w (t + u)) ≤ 2 * (B 0 t + B 1 t) := by
      have h13 := hB0 0 t
      have h14 := hB0 1 t
      rcases le_total (w t) (w (t + u)) with h15 | h15
      · rw [min_eq_left h15]
        nlinarith
      · rw [min_eq_right h15]
        nlinarith
    have h13 := mul_le_mul_of_nonneg_left h12 (hf₀ t)
    linarith
  have h9 : (Fintype.card (vanishing (A ∪ S)) : ℝ) = (P 0).card := by
    rw [← Fintype.card_coe]
    exact congrArg _ (Fintype.card_congr (Equiv.subtypeEquivRight fun σ => by
      rw [hP]
      exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
        fun h v hv => hv.elim (h.1 v) (h.2 v)⟩))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h6, h7] at h8
  rw [noiseMean_mul_setError hp hAS hf, h9, div_le_iff₀ (by positivity)]
  linarith

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- **The two ends of a wall.** The connected sets `A` and `S` touch the rim of a planar network in
`s` and `t` and carry different spins of `τ`.  Then there are two places `a` and `b` and a union of
clusters that contains `S`, but not `A`, and whose part on the rim lies between `a` and `b`. -/
theorem exists_turn_between {τ : V → ZMod 2} {R : Set V} {r : V → ℤ} (hr : Set.InjOn r R) {s t : V}
    {m : ℤ} (hs : s ∈ R) (ht : t ∈ R) (hst : ∀ v ∈ R, r s ≤ r v) (hm : ∀ v ∈ R, r v < m)
    (hA : ∀ v ∈ A, Joined ends p τ s v) (hS : ∀ v ∈ S, Joined ends p τ t v) (hτ : τ s ≠ τ t)
    (hX : ∀ u₁ ∈ R, ∀ u₂ ∈ R, ∀ u₃ ∈ R, ∀ u₄ ∈ R, r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ →
      Joined ends p τ u₁ u₃ → Joined ends p τ u₂ u₄ → Joined ends p τ u₁ u₂) :
    ∃ (χ : V → ZMod 2) (a b : ℤ), r s ≤ a ∧ a < r t ∧ r t < b ∧ b ≤ m ∧ (∀ v ∈ A, χ v = 0) ∧
      (∀ v ∈ S, χ v = 1) ∧ (∀ v ∈ R, r v ≤ a → χ v = 0) ∧ (∀ v ∈ R, b ≤ r v → χ v = 0) ∧
      (∀ v ∈ R, a < r v → r v < b → χ v = 1) ∧
      ∀ e, p e ≠ 1 / 2 → χ (ends e).1 = χ (ends e).2 ∨ τ (ends e).1 ≠ τ (ends e).2 := by
  have hst' : r s < r t := (hst t ht).lt_of_ne fun h => hτ (congrArg τ (hr hs ht h))
  -- the last place before `t` and the first one after `t` in the cluster of `s`
  obtain ⟨x, hx, hxmax⟩ := exists_max_image {v | v ∈ R ∧ Joined ends p τ s v ∧ r v < r t} r
    ⟨s, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hs, .refl, hst'⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hx hxmax
  obtain ⟨b, htb, hbm, hb, hb'⟩ : ∃ b : ℤ, r t < b ∧ b ≤ m ∧
      (∀ v ∈ R, Joined ends p τ s v → r t < r v → b ≤ r v) ∧
      (b = m ∨ ∃ y ∈ R, Joined ends p τ s y ∧ r y = b) := by
    rcases Finset.eq_empty_or_nonempty {v | v ∈ R ∧ Joined ends p τ s v ∧ r t < r v} with h | h
    · refine ⟨m, hm t ht, le_rfl, fun v hv hv' hv'' => absurd (?_ : v ∈ (∅ : Finset V)) (by simp),
        .inl rfl⟩
      rw [← h]
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hv, hv', hv''⟩
    · obtain ⟨y, hy, hymin⟩ := exists_min_image _ r h
      simp only [mem_filter, mem_univ, true_and] at hy hymin
      exact ⟨r y, hy.2.2, (hm y hy.1).le, fun v hv hv' hv'' => hymin v ⟨hv, hv', hv''⟩,
        .inr ⟨y, hy.1, hy.2.1, rfl⟩⟩
  have hC : ∀ w ∈ R, r x < r w → r w < b → ¬Joined ends p τ s w := fun w hw h₁ h₂ h₃ => by
    rcases lt_trichotomy (r w) (r t) with h₄ | h₄ | h₄
    · exact (hxmax w ⟨hw, h₃, h₄⟩).not_gt h₁
    · exact hτ (hr hw ht h₄ ▸ h₃.eq)
    · exact (hb w hw h₃ h₄).not_gt h₂
  set χ : V → ZMod 2 := fun v =>
    if ∃ w ∈ R, (r x < r w ∧ r w < b) ∧ Joined ends p τ w v then 1 else 0 with hχ
  have hχ1 : ∀ w ∈ R, r x < r w → r w < b → ∀ v, Joined ends p τ w v → χ v = 1 :=
    fun w hw h₁ h₂ v h₃ => if_pos ⟨w, hw, ⟨h₁, h₂⟩, h₃⟩
  have hχ0 : ∀ v, (∀ w ∈ R, r x < r w → r w < b → ¬Joined ends p τ w v) → χ v = 0 := fun v h =>
    if_neg fun ⟨w, hw, h₁, h₂⟩ => h w hw h₁.1 h₁.2 h₂
  have hC' : ∀ v, Joined ends p τ s v → χ v = 0 := fun v hv => hχ0 v fun w hw h₁ h₂ h₃ =>
    hC w hw h₁ h₂ (hv.trans h₃.symm)
  refine ⟨χ, r x, b, hst x hx.1, hx.2.2, htb, hbm, fun v hv => hC' v (hA v hv), fun v hv =>
    hχ1 t ht hx.2.2 htb v (hS v hv), fun v hv hvx => ?_, fun v hv hvb => ?_, fun v hv h₁ h₂ =>
    hχ1 v hv h₁ h₂ v .refl, fun e he => ?_⟩
  · -- before the first end
    rcases eq_or_ne v s with rfl | hvs
    · exact hC' v .refl
    rcases eq_or_ne v x with rfl | hvx'
    · exact hC' v hx.2.1
    refine hχ0 v fun w hw h₁ h₂ h₃ => hC w hw h₁ h₂ (.trans ?_ h₃.symm)
    exact hX s hs v hv x hx.1 w hw ((hst v hv).lt_of_ne fun h => hvs (hr hv hs h.symm))
      (hvx.lt_of_ne fun h => hvx' (hr hv hx.1 h)) h₁ hx.2.1 h₃.symm
  · -- behind the second end
    rcases hb' with rfl | ⟨y, hy, hsy, rfl⟩
    · exact absurd (hm v hv) hvb.not_gt
    rcases eq_or_ne v y with rfl | hvy
    · exact hC' v hsy
    refine hχ0 v fun w hw h₁ h₂ h₃ => hC w hw h₁ h₂ (hx.2.1.trans ?_)
    exact hX x hx.1 w hw y hy v hv h₁ h₂ (hvb.lt_of_ne fun h => hvy (hr hy hv h).symm)
      (hx.2.1.symm.trans hsy) h₃
  · by_contra! h
    have : ∀ w, Joined ends p τ w (ends e).1 ↔ Joined ends p τ w (ends e).2 := fun w =>
      ⟨fun h₁ => h₁.tail ⟨h.2, e, he, .inl rfl⟩, fun h₁ => h₁.tail ⟨h.2.symm, e, he, .inr rfl⟩⟩
    exact h.1 (by simp only [hχ, this])

/-- **The landing.** The told sets `A` and `S` lie on the boundary of a planar network.  On an event
that does not see their relative sign, the error of this sign is at most twice the sum of the errors
of the pairs `U k`, `D k`, if these pairs can be told apart for every two places at which a wall
between `A` and `S` may end. -/
theorem noiseMean_mul_setError_le_sum (hp : ∀ e, 0 < p e ∧ p e < 1) (hAS : Disjoint A S)
    {f : (E → ZMod 2) → ℝ} (hf₀ : ∀ c, 0 ≤ f c)
    (hf : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → f (c + cut ends σ) = f c)
    {R : Set V} {r : V → ℤ} (hr : Set.InjOn r R) {s t : V} {m : ℤ} (hs : s ∈ A ∩ R) (ht : t ∈ S ∩ R)
    (hst : ∀ v ∈ R, r s ≤ r v) (hm : ∀ v ∈ R, r v < m)
    (hA : ∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ v ∈ A, Joined ends p σ s v)
    (hS : ∀ σ : V → ZMod 2, (∀ u ∈ S, ∀ v ∈ S, σ u = σ v) → ∀ v ∈ S, Joined ends p σ t v)
    (hX : ∀ σ, ∀ u₁ ∈ R, ∀ u₂ ∈ R, ∀ u₃ ∈ R, ∀ u₄ ∈ R, r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ →
      Joined ends p σ u₁ u₃ → Joined ends p σ u₂ u₄ → Joined ends p σ u₁ u₂)
    {ι : Type*} [Fintype ι] {U D : ι → Set V} (hUD : ∀ k, Disjoint (U k) (D k)) (hU : ∀ k, A ⊆ U k)
    (hD : ∀ k, S ⊆ D k) (h : ∀ a b, r s ≤ a → a < r t → r t < b → b ≤ m → ∃ k,
      (∀ v ∈ U k, v ∈ A ∨ v ∈ R ∧ (r v ≤ a ∨ b ≤ r v)) ∧
        ∀ v ∈ D k, v ∈ S ∨ v ∈ R ∧ a < r v ∧ r v < b) :
    noiseMean p (fun c => f c * setError ends p A S c) ≤
      2 * ∑ k, noiseMean p fun c => f c * setError ends p (U k) (D k) c := by
  choose F hF0 hF hFf using fun k => exists_rule_eq_setError (ends := ends) hp (hUD k)
  refine (noiseMean_mul_setError_le_two_mul hp hf₀ (F := fun c => ∑ k, F k c)
    (fun c => sum_nonneg fun k _ => hF0 k c) hAS hf fun τ hτA hτS => ?_).trans_eq ?_
  · obtain ⟨χ, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      exists_turn_between hr hs.2 ht.2 hst hm
      (hA τ fun u hu v hv => (hτA u hu).trans (hτA v hv).symm)
      (hS τ fun u hu v hv => (hτS u hu).trans (hτS v hv).symm)
      (by rw [hτA s hs.1, hτS t ht.1]; decide) (hX τ)
    obtain ⟨k, hk, hk'⟩ := h a b h1 h2 h3 h4
    refine ⟨χ, h5, h6, h10, fun c =>
      (hF k c χ 0 1 zero_ne_one (fun v hv => ?_) fun v hv => ?_).trans
        (add_le_add (single_le_sum (fun k _ => hF0 k _) (mem_univ k))
          (single_le_sum (fun k _ => hF0 k _) (mem_univ k)))⟩
    · rcases hk v hv with h11 | ⟨h11, h12 | h12⟩
      exacts [h5 v h11, h7 v h11 h12, h8 v h11 h12]
    · rcases hk' v hv with h11 | ⟨h11, h12, h13⟩
      exacts [h6 v h11, h9 v h11 h12 h13]
  · refine congrArg _ ?_
    rw [← sum_congr rfl fun k _ => hFf k f fun c σ a b ha hb =>
      hf c σ a b (fun v hv => ha v (hU k hv)) fun v hv => hb v (hD k hv)]
    simp only [noiseMean, mul_sum]
    exact sum_comm

end Network

section Box

open ToricCode (edgeFaces)

variable {L x₁ x₂ y₁ y₂ i j a b : ℕ} [NeZero L]

/-- **The landing in a box.** The spins in a column of a box are told up to a sign for its upper and
a sign for its lower part.  On an event that does not see the relative sign, its error is at most
twice the sum of five errors, for which some spins on the rim are told too: those on the piece
`[a, b]` of the upper side with the upper part, and those on the same piece of the lower side with
the lower part, or those on one of the four pieces beyond, with the part to which they do not
belong. -/
theorem noiseMean_mul_setError_le_caps (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L) (hx₁ : x₁ < a)
    (ha : a ≤ i) (hb : i ≤ b) (hbx : b < x₂) (hj : y₁ ≤ j) (hj' : j < y₂)
    {p : ZMod L × ZMod L × Fin 2 → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hp' : ∀ e, p e = 1 / 2 ↔ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂))
    {f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ} (hf₀ : ∀ c, 0 ≤ f c)
    (hf : ∀ c σ a b, (∀ v ∈ box L i i (j + 1) y₂, σ v = a) → (∀ v ∈ box L i i y₁ j, σ v = b) →
      f (c + cut (edgeFaces L) σ) = f c) {e : Set (ZMod L × ZMod L) → Set (ZMod L × ZMod L) → ℝ}
    (he : ∀ A S, e A S = noiseMean p fun c => f c * setError (edgeFaces L) p A S c) :
    e (box L i i (j + 1) y₂) (box L i i y₁ j) ≤
      2 * (e (box L i i (j + 1) y₂) (box L i i y₁ j ∪ box L x₁ (a - 1) y₂ y₂) +
        e (box L i i (j + 1) y₂) (box L i i y₁ j ∪ box L (b + 1) x₂ y₂ y₂) +
        e (box L i i (j + 1) y₂ ∪ box L x₁ (a - 1) y₁ y₁) (box L i i y₁ j) +
        e (box L i i (j + 1) y₂ ∪ box L (b + 1) x₂ y₁ y₁) (box L i i y₁ j) +
        e (box L i i (j + 1) y₂ ∪ box L a b y₂ y₂) (box L i i y₁ j ∪ box L a b y₁ y₁)) := by
  -- the places on the rim, counted from the upper end of the column
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_lt (hx₁.trans_le (ha.trans (hb.trans hbx.le)))
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt (hj.trans_lt hj')
  set z : ZMod L × ZMod L := (x₁, y₁) with hz
  set r : ZMod L × ZMod L → ℤ := fun v =>
    rimPlace (x + 1) (y + 1) (2 * (y + 1) + (x + 1) + (x₂ - i)) (v - z) with hr
  set R : Set (ZMod L × ZMod L) := {v | v ∈ box L x₁ x₂ y₁ y₂ ∧
    (v.1.val = x₁ ∨ v.1.val = x₂ ∨ v.2.val = y₁ ∨ v.2.val = y₂)} with hR
  have hsub : ∀ v ∈ box L x₁ x₂ y₁ y₂, (v - z).1.val = v.1.val - x₁ ∧
      (v - z).2.val = v.2.val - y₁ := fun v hv => by
    rw [mem_box] at hv
    have h1 : ((x₁ : ZMod L)).val = x₁ := ZMod.val_natCast_of_lt (by omega)
    have h2 : ((y₁ : ZMod L)).val = y₁ := ZMod.val_natCast_of_lt (by omega)
    refine ⟨(ZMod.val_sub ?_).trans ?_, (ZMod.val_sub ?_).trans ?_⟩
    · rw [h1]; exact hv.1.1
    · rw [h1]
    · rw [h2]; exact hv.2.1
    · rw [h2]
  have hrim : ∀ v ∈ R, v - z ∈ rim L (x + 1) (y + 1) := fun v hv => by
    have h1 := hsub v hv.1
    obtain ⟨h2, h3⟩ := hv
    rw [mem_box] at h2
    exact ⟨by rw [mem_box]; omega, by omega⟩
  have hplace : ∀ v ∈ R, ((2 * (y + 1) + (x + 1) + (x₂ - i) : ℤ) ≤ r v ∧
      r v < 4 * y + 4 * x + 9) ∧ (v.2.val = y₂ → r v = 2 * (y + 1) + (x + 1) + (x₂ - v.1.val) +
        if i < v.1.val then 2 * (x + y + 2) else 0) ∧
      (v.2.val = y₁ → r v = (y + 1) + (v.1.val - x₁) + 2 * (x + y + 2)) := fun v hv => by
    have h1 := hsub v hv.1
    obtain ⟨h2, h3⟩ := hv
    rw [mem_box] at h2
    obtain ⟨k, hk, hk'⟩ := exists_rimPlace_eq (x := x + 1) (y := y + 1)
      (2 * (y + 1) + (x + 1) + (x₂ - i)) (v - z)
    rw [hr]
    dsimp only
    rw [hk]
    rw [h1.1, h1.2] at hk'
    split_ifs <;> omega
  obtain ⟨s, hs⟩ : ∃ s : ZMod L × ZMod L, s.1.val = i ∧ s.2.val = y₂ := ⟨(i, y₂),
    ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)⟩
  obtain ⟨t, ht⟩ : ∃ t : ZMod L × ZMod L, t.1.val = i ∧ t.2.val = y₁ := ⟨(i, y₁),
    ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)⟩
  have hsR : s ∈ R := ⟨by rw [mem_box]; omega, by omega⟩
  have htR : t ∈ R := ⟨by rw [mem_box]; omega, by omega⟩
  have hsA : s ∈ box L i i (j + 1) y₂ := by rw [mem_box]; omega
  have htS : t ∈ box L i i y₁ j := by rw [mem_box]; omega
  -- the pieces that are told
  set U : Fin 5 → Set (ZMod L × ZMod L) := ![∅, ∅, box L x₁ (a - 1) y₁ y₁, box L (b + 1) x₂ y₁ y₁,
    box L a b y₂ y₂] with hU
  set D : Fin 5 → Set (ZMod L × ZMod L) := ![box L x₁ (a - 1) y₂ y₂, box L (b + 1) x₂ y₂ y₂, ∅, ∅,
    box L a b y₁ y₁] with hD
  have h : ∀ a' b', r s ≤ a' → a' < r t → r t < b' → ∃ k,
      (∀ v ∈ U k, v ∈ R ∧ (r v ≤ a' ∨ b' ≤ r v)) ∧ ∀ v ∈ D k, v ∈ R ∧ a' < r v ∧ r v < b' :=
    fun a' b' h1 h2 h3 => by
      have hs' := (hplace s hsR).2.1 hs.2
      have ht' := (hplace t htR).2.2 ht.2
      have hmem : ∀ k₁ k₂, x₁ ≤ k₁ → k₂ ≤ x₂ → ∀ k₃, k₃ = y₁ ∨ k₃ = y₂ → ∀ v ∈ box L k₁ k₂ k₃ k₃,
          v ∈ R ∧ k₁ ≤ v.1.val ∧ v.1.val ≤ k₂ ∧ v.2.val = k₃ := fun k₁ k₂ h4 h5 k₃ h6 v hv => by
        rw [mem_box] at hv
        exact ⟨⟨by rw [mem_box]; omega, by omega⟩, by omega⟩
      rw [if_neg (by omega)] at hs'
      have hhi : ∀ k₁ k₂, x₁ ≤ k₁ → k₂ ≤ x₂ → ∀ v ∈ box L k₁ k₂ y₂ y₂, v ∈ R ∧
          k₁ ≤ v.1.val ∧ v.1.val ≤ k₂ ∧ r v = 2 * (y + 1) + (x + 1) + (x₂ - v.1.val) +
            if i < v.1.val then 2 * (x + y + 2) else 0 := fun k₁ k₂ h4 h5 v hv => by
        obtain ⟨h6, h7, h8, h9⟩ := hmem k₁ k₂ h4 h5 y₂ (.inr rfl) v hv
        exact ⟨h6, h7, h8, (hplace v h6).2.1 h9⟩
      have hlo : ∀ k₁ k₂, x₁ ≤ k₁ → k₂ ≤ x₂ → ∀ v ∈ box L k₁ k₂ y₁ y₁, v ∈ R ∧
          k₁ ≤ v.1.val ∧ v.1.val ≤ k₂ ∧ r v = (y + 1) + (v.1.val - x₁) + 2 * (x + y + 2) :=
        fun k₁ k₂ h4 h5 v hv => by
          obtain ⟨h6, h7, h8, h9⟩ := hmem k₁ k₂ h4 h5 y₁ (.inl rfl) v hv
          exact ⟨h6, h7, h8, (hplace v h6).2.2 h9⟩
      have hem : ∀ {p : ZMod L × ZMod L → Prop}, ∀ v ∈ (∅ : Set (ZMod L × ZMod L)), p v :=
        fun v hv => hv.elim
      by_cases h4 : a' < 2 * (y + 1) + (x + 1) + (x₂ - a + 1)
      · refine ⟨0, hem, fun v hv => ?_⟩
        obtain ⟨h5, h6, h7, h8⟩ := hhi x₁ (a - 1) le_rfl (by omega) v hv
        rw [if_neg (by omega)] at h8
        exact ⟨h5, by omega, by omega⟩
      by_cases h5 : 2 * (y + 1) + (x + 1) + (x₂ - b - 1) + 2 * (x + y + 2) < b'
      · refine ⟨1, hem, fun v hv => ?_⟩
        obtain ⟨h5, h6, h7, h8⟩ := hhi (b + 1) x₂ (by omega) le_rfl v hv
        rw [if_pos (by omega)] at h8
        exact ⟨h5, by omega, by omega⟩
      by_cases h6 : (y + 1) + (a - 1 - x₁) + 2 * (x + y + 2) ≤ a'
      · refine ⟨2, fun v hv => ?_, hem⟩
        obtain ⟨h5, h6, h7, h8⟩ := hlo x₁ (a - 1) le_rfl (by omega) v hv
        exact ⟨h5, by omega⟩
      by_cases h7 : b' ≤ (y + 1) + (b + 1 - x₁) + 2 * (x + y + 2)
      · refine ⟨3, fun v hv => ?_, hem⟩
        obtain ⟨h5, h6, h7, h8⟩ := hlo (b + 1) x₂ (by omega) le_rfl v hv
        exact ⟨h5, by omega⟩
      refine ⟨4, fun v hv => ?_, fun v hv => ?_⟩
      · obtain ⟨h5, h6, h7, h8⟩ := hhi a b hx₁.le hbx.le v hv
        refine ⟨h5, ?_⟩
        split_ifs at h8 <;> omega
      · obtain ⟨h5, h6, h7, h8⟩ := hlo a b hx₁.le hbx.le v hv
        exact ⟨h5, by omega, by omega⟩
  have hdis : ∀ k, Disjoint (box L i i (j + 1) y₂ ∪ U k) (box L i i y₁ j ∪ D k) := fun k => by
    rw [Set.disjoint_left]
    rintro v hv hv'
    fin_cases k <;>
    · simp only [hU, hD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Set.mem_union, mem_box,
        Matrix.cons_val, Set.mem_empty_iff_false, or_false] at hv hv'
      omega
  -- the column is connected
  have hcol : ∀ k₁ k₂, y₁ ≤ k₁ → k₂ ≤ y₂ → ∀ u ∈ box L i i k₁ k₂, ∀ σ : ZMod L × ZMod L → ZMod 2,
      (∀ u ∈ box L i i k₁ k₂, ∀ v ∈ box L i i k₁ k₂, σ u = σ v) → ∀ v ∈ box L i i k₁ k₂,
        Joined (edgeFaces L) p σ u v := fun k₁ k₂ hk₁ hk₂ u hu σ hσ v hv => by
    refine Relation.ReflTransGen.mono (fun v w h2 => ⟨hσ v h2.1.1 w h2.1.2, h2.2.imp fun e he =>
      ⟨fun h3 => (hp' e).1 h3 (inside_mono (fun z hz => ?_) he.1), he.2⟩⟩) _ _
        (linked_box (L := L) (by omega) subset_rfl subset_rfl hu hv)
    rw [mem_box] at hz ⊢
    omega
  -- paths that cross
  have hX : ∀ σ u v, Joined (edgeFaces L) p σ u v → Linked (edgeFaces L) (box L 0 (x + 1) 0 (y + 1))
      (fun w => Joined (edgeFaces L) p σ u (w + z)) (u - z) (v - z) := fun σ u v huv => by
    induction huv with
    | refl => exact .refl
    | @tail v w hv hvw ih =>
      have h1 : ∀ {v w : ZMod L × ZMod L} (g : ZMod L × ZMod L × Fin 2), edgeFaces L g = (v, w) →
          edgeFaces L (g.1 - z.1, g.2.1 - z.2, g.2.2) = (v - z, w - z) := by
        rintro v w ⟨k, l, m⟩ hg
        fin_cases m <;> cases hg
        · exact Prod.ext rfl (Prod.ext rfl (sub_right_comm _ _ _))
        · exact Prod.ext rfl (Prod.ext (sub_right_comm _ _ _) rfl)
      have h2 : ∀ v ∈ box L x₁ x₂ y₁ y₂, v - z ∈ box L 0 (x + 1) 0 (y + 1) := fun v hv => by
        have h3 := hsub v hv
        rw [mem_box] at hv ⊢
        omega
      obtain ⟨hvw', g, hg, hg'⟩ := hvw
      have h3 : g ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) := not_not.1 (mt (hp' g).2 hg)
      refine ih.tail ⟨⟨?_, ?_⟩, (g.1 - z.1, g.2.1 - z.2, g.2.2), ?_, hg'.imp (h1 g) (h1 g)⟩
      · dsimp only
        rwa [sub_add_cancel]
      · dsimp only
        rw [sub_add_cancel]
        exact hv.tail ⟨hvw', g, hg, hg'⟩
      · have h4 := h1 g rfl
        exact ⟨by rw [h4]; exact h2 _ h3.1, by rw [h4]; exact h2 _ h3.2⟩
  have h1 := noiseMean_mul_setError_le_sum hp (A := box L i i (j + 1) y₂) (S := box L i i y₁ j)
    ((hdis 0).mono Set.subset_union_left Set.subset_union_left) hf₀ hf (R := R) (r := r)
    (fun u hu v hv huv => ?_) ⟨hsA, hsR⟩ ⟨htS, htR⟩ (m := 4 * y + 4 * x + 9) ?_
    (fun v hv => (hplace v hv).1.2) (hcol _ _ (by omega) le_rfl s hsA)
    (hcol _ _ le_rfl (by omega) t htS) ?_ hdis (fun k => Set.subset_union_left)
    (fun k => Set.subset_union_left) fun a' b' h1 h2 h3 _ => (h a' b' h1 h2 h3).imp fun k hk =>
      ⟨fun v hv => hv.imp_right (hk.1 v), fun v hv => hv.imp_right (hk.2 v)⟩
  · simp only [← he, Fin.sum_univ_five] at h1
    simpa only [hU, hD, Matrix.cons_val, Set.union_empty] using h1
  · exact sub_left_injective (injOn_rimPlace _ (hrim u hu) (hrim v hv) huv)
  · intro v hv
    have h2 := (hplace s hsR).2.1 hs.2
    rw [if_neg (by omega)] at h2
    have h3 := (hplace v hv).1.1
    omega
  · intro σ u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ h₁₃ h₂₄
    obtain ⟨v, hv, hv'⟩ := exists_of_linked_of_rimPlace (by omega) (by omega) (by omega)
      (by omega) _ (hrim _ h₁) (hrim _ h₂) (hrim _ h₃) (hrim _ h₄) h₁₂ h₂₃ h₃₄ (hX _ _ _ h₁₃)
      (hX _ _ _ h₂₄)
    exact hv.trans hv'.symm

end Box

end ComparisonTheorems.RandomBond
