/-
The parity of a room with two gates.
-/
import Canon.Lemmas.FerromagneticPoint.BalancedGate
import Canon.Lemmas.FerromagneticPoint.WindowErrors

/-!
# The parity of a room

The walls of a room are told, but for two gates, which cut them into two arcs.  The gates are
balanced by the bonds across the gaps.  If these bonds and the room leave the relative sign of the
two arcs open, then the likelihood ratio of the room is what the types of its gates say, for all
pairs of types with one of the two parities.

## Main results

* `AdditionalLemmas.RandomBond.noiseMean_comp_add_border`: turning a part of the told spins.
* `AdditionalLemmas.RandomBond.exists_parity`: the parity of a room.
-/

open Finset Real
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {P : E → ℝ}
  {K U A S : Set V} {R : Set E} {g : E}

/-- **Turning a part of the told spins** changes the probability by the likelihood ratio. -/
theorem noiseMean_comp_add_border [DecidableEq E] (hP : ∀ e, 0 < P e ∧ P e < 1)
    {F : (E → ZMod 2) → ℝ} (hF : ∀ c σ, (∀ v ∈ K, σ v = 0) → F (c + cut ends σ) = F c) :
    noiseMean P (fun c => F (c + border ends U)) =
      noiseMean P fun c => toldRatio ends P K U c * F c := by
  have h₁ := sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing K).subtype) (noise P)
    (f := fun c => F (c + border ends U)) fun c σ => by
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, add_right_comm, hF _ _ σ.2]
  have h₂ := sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing K).subtype) (noise P)
    (f := fun c => toldRatio ends P K U c * F c) fun c σ => by
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, hF _ _ σ.2, toldRatio, toldRatio,
        add_right_comm, toldWeight_add σ.2, toldWeight_add σ.2]
  rw [noiseMean, noiseMean, h₁, h₂]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (border ends U)) _ _ fun c => ?_
  change toldWeight ends P K c * _ = toldWeight ends P K (c + border ends U) * _
  rw [Equiv.coe_addRight, toldRatio, border_add_border, ← mul_assoc,
    mul_div_cancel₀ _ (toldWeight_pos hP _).ne']

omit [Fintype V] [DecidableEq V] in
/-- The mean of a function of one further bond. -/
theorem noiseMean_apply_self [DecidableEq E] (hg : g ∉ R) {G : ZMod 2 → (E → ZMod 2) → ℝ}
    (hG : ∀ a, DependsOn (G a) R) : noiseMean P (fun c => G (c g) c) =
      (1 - P g) * noiseMean P (G 0) + P g * noiseMean P (G 1) := by
  have h₁ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h₂ : ∀ a : ZMod 2, noiseMean P (fun c => (if c g = a then 1 else 0) * G a c) =
      (if a = 0 then 1 - P g else P g) * noiseMean P (G a) := fun a => by
    rw [noiseMean_mul (S := {g}) (Set.disjoint_singleton_left.2 hg)
      (fun c c' hc => by rw [hc _ rfl]) (hG a), noiseMean_apply P g fun x => if x = a then 1 else 0]
    rcases h₁ a with rfl | rfl <;> simp
  have h₃ := congrArg₂ (· + ·) (h₂ 0) (h₂ 1)
  simp only [if_pos, if_neg one_ne_zero] at h₃
  rw [← h₃, noiseMean, noiseMean, noiseMean, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rcases h₁ (c g) with h | h <;> simp [h]

/-- The error of the best guess is small if the likelihood ratio is large or small. -/
theorem setError_le (hP : ∀ e, 0 < P e ∧ P e < 1) (c : E → ZMod 2) :
    setError ends P A S c ≤ exp (-|log (toldRatio ends P (A ∪ S) A c)|) := by
  have h : 0 < toldRatio ends P (A ∪ S) A c :=
    div_pos (toldWeight_pos hP _) (toldWeight_pos hP _)
  rw [setError_eq hP, div_le_iff₀ (by positivity)]
  rcases le_total (toldRatio ends P (A ∪ S) A c) 1 with h₁ | h₁
  · rw [min_eq_right h₁, abs_of_nonpos (log_nonpos h.le h₁), neg_neg, exp_log h]
    nlinarith
  · rw [min_eq_left h₁, abs_of_nonneg (log_nonneg h₁), exp_neg, exp_log h, mul_add,
      inv_mul_cancel₀ h.ne', mul_one]
    exact le_add_of_nonneg_left (inv_pos.2 h).le

/-- The likelihood ratio of a room and of the bonds across its two gaps. -/
theorem log_toldRatio_eq (hP : ∀ e, 0 < P e ∧ P e < 1) (hAS : Disjoint A S) {g : Fin 2 → E}
    (hg : g 0 ≠ g 1) (hgR : ∀ i, g i ∉ R) (hgA : ∀ i, (ends (g i)).1 ∈ A ∧ (ends (g i)).2 ∈ S ∨
      (ends (g i)).1 ∈ S ∧ (ends (g i)).2 ∈ A)
    (hR : ∀ e ∉ R, e ≠ g 0 → e ≠ g 1 → P e = 1 / 2 ∨ e ∈ inside ends A ∨ e ∈ inside ends S)
    (c : E → ZMod 2) : log (toldRatio ends P (A ∪ S) A c) =
      log (toldRatio ends (seen P R) (A ∪ S) A c) -
        (typeSign (c (g 0)) * log ((1 - P (g 0)) / P (g 0)) +
          typeSign (c (g 1)) * log ((1 - P (g 1)) / P (g 1))) := by
  have h₁ : ∀ i, touched ends {g i} ⊆ A ∪ S := by
    rintro i v ⟨e, rfl, rfl | rfl⟩
    · exact (hgA i).imp And.left And.left
    · exact ((hgA i).imp And.right And.right).symm
  have h₂ : ∀ i, border ends A (g i) = 1 := fun i => by
    rw [border, cut_apply]
    rcases hgA i with h | h
    · rw [Set.indicator_of_mem h.1, Set.indicator_of_notMem (Set.disjoint_right.1 hAS h.2),
        Pi.one_apply, add_zero]
    · rw [Set.indicator_of_mem h.2, Set.indicator_of_notMem (Set.disjoint_right.1 hAS h.1),
        Pi.one_apply, zero_add]
  have h₃ : ∀ i, log (toldRatio ends (seen P {g i}) (A ∪ S) A c) =
      -(typeSign (c (g i)) * log ((1 - P (g i)) / P (g i))) := fun i => by
    rw [toldRatio_of_forall_ne (Set.singleton_subset_iff.2 ⟨h₁ i ⟨_, rfl, .inl rfl⟩,
      h₁ i ⟨_, rfl, .inr rfl⟩⟩) rfl (h₂ i) (fun e he hne => absurd he hne) hP]
    unfold typeSign
    split_ifs
    · rw [← inv_div, log_inv, one_mul]
    · rw [neg_one_mul, neg_neg]
  have h₄ : ∀ H : Set E, toldRatio ends (seen P H) (A ∪ S) A c ≠ 0 := fun H =>
    (div_pos (toldWeight_pos (seen_mem hP H) _) (toldWeight_pos (seen_mem hP H) _)).ne'
  rw [← toldRatio_seen (H := R ∪ ({g 0} ∪ {g 1})) hP hAS fun e he => hR e (fun h => he (.inl h))
    (fun h => he (.inr (.inl h))) fun h => he (.inr (.inr h)), toldRatio_union (Set.disjoint_right.2
      fun e he => ?_) (fun v hv => ?_) hP, toldRatio_union (Set.disjoint_singleton.2 hg)
        (fun v hv => h₁ 0 hv.1) hP, log_mul (h₄ _) (mul_ne_zero (h₄ _) (h₄ _)),
    log_mul (h₄ _) (h₄ _), h₃, h₃]
  · ring
  · rcases he with rfl | rfl
    exacts [hgR 0, hgR 1]
  · obtain ⟨e, he, hev⟩ := hv.2
    rcases he with rfl | rfl
    exacts [h₁ 0 ⟨_, rfl, hev⟩, h₁ 1 ⟨_, rfl, hev⟩]

end Network

/-- **The parity of a room.**  Two events are found near the gaps between the told sets `A` and `S`.
Each of them has two types, which are exchanged when `A` is turned, and the bond across the gap
makes both types equally likely.  If the relative sign of `A` and `S` is often guessed wrong when
the types are those of these bonds, then for one of the two parities all pairs of types are likely
together with a fitting likelihood ratio of the room. -/
theorem exists_parity {c C : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∃ C', ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (Q : E → ℝ) (A S : Set V) (R : Set E) (D : Fin 2 → Set E) (g : Fin 2 → E)
      (near : Fin 2 → ZMod 2 → Set (E → ZMod 2)) (n : ZMod 2 → ℝ) (ψ : ℝ),
      (∀ e, 0 < Q e ∧ Q e < 1) → Disjoint A S → g 0 ≠ g 1 →
      (∀ i, g i ∉ R ∧ ((ends (g i)).1 ∈ A ∧ (ends (g i)).2 ∈ S ∨
        (ends (g i)).1 ∈ S ∧ (ends (g i)).2 ∈ A)) →
      (∀ e ∉ R, e ≠ g 0 → e ≠ g 1 → Q e = 1 / 2 ∨ e ∈ inside ends A ∨ e ∈ inside ends S) →
      Disjoint (D 0) (D 1) → (∀ i, D i ⊆ R) → (∀ i a, DependsOn (· ∈ near i a) (D i)) →
      (∀ i t σ u a, (∀ v ∈ A, σ v = u) → (∀ v ∈ S, σ v = 0) →
        (t + cut ends σ ∈ near i (a + u) ↔ t ∈ near i a)) →
      (∀ a, 0 < n a) → (∀ i a, ∑ t with t ∈ near i a, noise Q t = n a) →
      (∀ i, (1 - Q (g i)) * n 0 = Q (g i) * n 1) → |log (n 1 / n 0) - ψ| ≤ C →
      c * noiseMean Q (fun t => ∏ i, if t ∈ near i (t (g i)) then 1 else 0) ≤
        noiseMean Q (fun t => (∏ i, if t ∈ near i (t (g i)) then 1 else 0) *
          setError ends Q A S t) →
      ∃ s : ZMod 2, ∀ P : E → ℝ, (∀ e ∈ R, P e = Q e) → ∀ a b, a + b = s → c' * (n a * n b) ≤
        ∑ t with (t ∈ near 0 a ∧ t ∈ near 1 b) ∧ |log (toldRatio ends (seen P R) (A ∪ S) A t) -
          (typeSign a + typeSign b) * ψ| ≤ C', noise P t := by
  obtain ⟨d, hd⟩ : ∃ d, d = min c 1 / 2 := ⟨_, rfl⟩
  have hd₀ : 0 < d := hd ▸ half_pos (lt_min hc one_pos)
  have hd₁ : d ≤ 1 / 2 := hd ▸ div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have hdc : 2 * d ≤ c := by
    rw [hd, mul_div_cancel₀ _ two_ne_zero]
    exact min_le_left _ _
  refine ⟨d ^ 2 * exp (-(4 * C)), by positivity, 2 * C - log d, ?_⟩
  intro V E _ _ _ _ ends Q A S R D g near n ψ hQ hAS hg hgR hR hD hDR hnear hturn hn₀ hn hr hψ h
  have h₀ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hC := (abs_nonneg _).trans hψ
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = toldRatio ends (seen Q R) (A ∪ S) A := ⟨_, rfl⟩
  have hρ₀ : ∀ t, 0 < ρ t := fun t => hρ ▸
    div_pos (toldWeight_pos (seen_mem hQ R) _) (toldWeight_pos (seen_mem hQ R) _)
  -- the events, and the types that are those of the bonds across the gaps
  obtain ⟨X, hX⟩ : ∃ X : ZMod 2 → ZMod 2 → (E → ZMod 2) → ℝ, ∀ a b t, X a b t =
    if (t ∈ near 0 a ∧ t ∈ near 1 b) ∧ |log (ρ t) - (typeSign a + typeSign b) * ψ| ≤
      2 * C - log d then 1 else 0 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 → ZMod 2 → (E → ZMod 2) → ℝ, ∀ i a t, f i a t =
    if t ∈ near i a then 1 else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hfD : ∀ i a, DependsOn (f i a) (D i) := fun i a t t' ht => by
    rw [hf, hf, if_congr (hnear i a ht).to_iff rfl rfl]
  have hXR : ∀ a b, DependsOn (X a b) R := fun a b t t' ht => by
    rw [hX, hX, hρ, dependsOn_toldRatio R _ _ ht]
    exact if_congr (and_congr_left' (and_congr (hnear 0 a fun e he => ht e (hDR 0 he)).to_iff
      (hnear 1 b fun e he => ht e (hDR 1 he)).to_iff)) rfl rfl
  simp only [Fin.prod_univ_two, ← hf] at h
  have hg₁ : ∀ i, (1 - Q (g i)) / Q (g i) = n 1 / n 0 := fun i => by
    rw [div_eq_div_iff (hQ _).1.ne' (hn₀ 0).ne', hr i, mul_comm]
  have hs : ∀ a, |typeSign a| = 1 := fun a => by
    rcases h₀ a with rfl | rfl <;> simp [typeSign]
  -- the error is small outside these events
  have h₁ : ∀ t, d * (f 0 (t (g 0)) t * f 1 (t (g 1)) t) - X (t (g 0)) (t (g 1)) t ≤
      c * (f 0 (t (g 0)) t * f 1 (t (g 1)) t) - f 0 (t (g 0)) t * f 1 (t (g 1)) t *
        setError ends Q A S t := fun t => by
    have h₂ := setError_le (ends := ends) (A := A) (S := S) hQ t
    by_cases ht : t ∈ near 0 (t (g 0)) ∧ t ∈ near 1 (t (g 1))
    · rw [hf, hf, hX, if_pos ht.1, if_pos ht.2]
      split_ifs with h₃
      · have h₄ := h₂.trans (exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _)))
        linarith
      · have h₄ := not_le.1 fun h => h₃ ⟨ht, h⟩
        rw [log_toldRatio_eq hQ hAS hg (fun i => (hgR i).1) (fun i => (hgR i).2) hR, ← hρ, hg₁,
          hg₁] at h₂
        have h₅ := abs_sub_abs_le_abs_sub
          (log (ρ t) - (typeSign (t (g 0)) + typeSign (t (g 1))) * ψ)
          ((typeSign (t (g 0)) + typeSign (t (g 1))) * (log (n 1 / n 0) - ψ))
        have h₆ : |(typeSign (t (g 0)) + typeSign (t (g 1))) * (log (n 1 / n 0) - ψ)| ≤ 2 * C := by
          rw [abs_mul]
          exact mul_le_mul ((abs_add_le _ _).trans_eq (by rw [hs, hs]; norm_num)) hψ (abs_nonneg _)
            two_pos.le
        rw [show log (ρ t) - (typeSign (t (g 0)) + typeSign (t (g 1))) * ψ -
          (typeSign (t (g 0)) + typeSign (t (g 1))) * (log (n 1 / n 0) - ψ) =
            log (ρ t) - (typeSign (t (g 0)) * log (n 1 / n 0) + typeSign (t (g 1)) *
              log (n 1 / n 0)) by ring] at h₅
        have h₇ := h₂.trans (exp_le_exp.2 (show _ ≤ log d by linarith))
        rw [exp_log hd₀] at h₇
        linarith
    · have h₃ : f 0 (t (g 0)) t * f 1 (t (g 1)) t = 0 := by
        rw [hf, hf]
        split_ifs with h₃ h₄ <;> simp
        exact ht ⟨h₃, h₄⟩
      rw [h₃, hX, if_neg fun h => ht h.1]
      simp
  -- one pair of types
  have hN : ∀ a b, noiseMean Q (fun t => f 0 a t * f 1 b t) = n a * n b := fun a b => by
    rw [noiseMean_mul hD (hfD 0 a) (hfD 1 b), ← hn 0, ← hn 1, noiseMean, noiseMean, sum_filter,
      sum_filter]
    simp only [hf, mul_ite, mul_one, mul_zero]
  obtain ⟨a, b, hab⟩ : ∃ a b, d * (n a * n b) ≤ noiseMean Q (X a b) := by
    by_contra! h₂
    obtain ⟨G, hG⟩ : ∃ G : ZMod 2 → ZMod 2 → (E → ZMod 2) → ℝ, ∀ a b t, G a b t =
      d * (f 0 a t * f 1 b t) - X a b t := ⟨_, fun _ _ _ => rfl⟩
    have hGR : ∀ a b, DependsOn (G a b) R := fun a b t t' ht => by
      rw [hG, hG, hXR a b ht, hfD 0 a fun e he => ht e (hDR 0 he),
        hfD 1 b fun e he => ht e (hDR 1 he)]
    have h₃ : ∀ a b, 0 < noiseMean Q (G a b) := fun a b => by
      have h₃ : noiseMean Q (G a b) = d * (n a * n b) - noiseMean Q (X a b) := by
        rw [← hN, noiseMean, noiseMean, noiseMean, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ => by rw [hG]; ring
      rw [h₃, sub_pos]
      exact h₂ a b
    have h₄ : ∀ {e x y}, 0 < x → 0 < y → 0 < (1 - Q e) * x + Q e * y := fun {e x y} hx hy =>
      add_pos (mul_pos (sub_pos.2 (hQ e).2) hx) (mul_pos (hQ e).1 hy)
    have h₅ : 0 < noiseMean Q fun t => G (t (g 0)) (t (g 1)) t := by
      rw [noiseMean_apply_self (R := insert (g 1) R) (G := fun a t => G a (t (g 1)) t)
        (fun h => h.elim hg (hgR 0).1) fun a t t' ht => by
          dsimp only
          rw [ht (g 1) (.inl rfl), hGR a _ fun e he => ht e (.inr he)]]
      refine h₄ ?_ ?_ <;> rw [noiseMean_apply_self (hgR 1).1 (hGR _)] <;>
        exact h₄ (h₃ _ _) (h₃ _ _)
    refine h₅.not_ge ((sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ((hG _ _ t).trans_le (h₁ t))
      (noise_pos hQ t).le).trans ?_)
    rw [← sub_nonpos, noiseMean, noiseMean, mul_sum, ← sum_sub_distrib] at h
    exact (sum_congr rfl fun t _ => by ring).trans_le h
  -- the other pair of types with the same sum
  have hX₁ : ∀ t, X a b (t + border ends A) = X (a + 1) (b + 1) t := fun t => by
    have h₂ : log (ρ (t + border ends A)) = -log (ρ t) := by
      rw [hρ, toldRatio, toldRatio, border_add_border, ← log_inv, inv_div]
    have h₃ : ∀ i a, t + border ends A ∈ near i a ↔ t ∈ near i (a + 1) := fun i a => by
      rw [← hturn i t (A.indicator 1) 1 (a + 1) (fun v hv => Set.indicator_of_mem hv _)
        fun v hv => Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv) _, add_assoc,
        CharTwo.add_self_eq_zero, add_zero, border]
    rw [hX, hX, h₂, typeSign_add_one, typeSign_add_one]
    refine if_congr (and_congr (and_congr (h₃ 0 a) (h₃ 1 b)) ?_) rfl rfl
    rw [← abs_neg]
    ring_nf
  have hX₂ : exp ((typeSign a + typeSign b) * ψ - (2 * C - log d)) * noiseMean Q (X a b) ≤
      noiseMean Q (X (a + 1) (b + 1)) := by
    have h₂ : ∀ a b, noiseMean Q (X a b) = noiseMean (seen Q R) (X a b) := fun a b =>
      noiseMean_congr (hXR a b) fun e he => (if_pos he).symm
    rw [h₂, h₂, ← funext hX₁, noiseMean_comp_add_border (K := A ∪ S) (seen_mem hQ R)
      fun t σ hσ => ?_, noiseMean, noiseMean, mul_sum]
    · refine sum_le_sum fun t _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (noise_pos (seen_mem hQ R) t).le
      rw [← hρ, hX]
      split_ifs with h₃
      · rw [mul_one, mul_one, ← le_log_iff_exp_le (hρ₀ t)]
        linarith [(abs_le.1 h₃.2).1]
      · rw [mul_zero, mul_zero]
    · have h₃ : ∀ i a, t + cut ends σ ∈ near i a ↔ t ∈ near i a := fun i a => by
        rw [← hturn i t σ 0 a (fun v hv => hσ v (.inl hv)) fun v hv => hσ v (.inr hv), add_zero]
      rw [hX, hX, hρ, toldRatio_add_cut fun v hv _ => hσ v hv]
      exact if_congr (and_congr_left' (and_congr (h₃ 0 a) (h₃ 1 b))) rfl rfl
  have hn₁ : ∀ a, n (a + 1) ≤ exp (typeSign a * ψ + C) * n a := fun a => by
    have h₂ := abs_le.1 hψ
    rw [log_div (hn₀ 1).ne' (hn₀ 0).ne'] at h₂
    rw [← exp_log (hn₀ a), ← exp_add, ← exp_log (hn₀ (a + 1)), exp_le_exp]
    rcases h₀ a with rfl | rfl
    · rw [typeSign, if_pos rfl, zero_add]
      linarith
    · rw [typeSign, if_neg one_ne_zero, CharTwo.add_self_eq_zero]
      linarith
  refine ⟨a + b, fun P hP a' b' hab' => ?_⟩
  have h₂ : seen P R = seen Q R := funext fun e => by
    by_cases he : e ∈ R
    · simp only [seen, if_pos he, hP e he]
    · simp only [seen, if_neg he]
  have h₃ : noiseMean Q (X a' b') = ∑ t with (t ∈ near 0 a' ∧ t ∈ near 1 b') ∧
      |log (toldRatio ends (seen P R) (A ∪ S) A t) - (typeSign a' + typeSign b') * ψ| ≤
        2 * C - log d, noise P t := by
    rw [← noiseMean_congr (hXR a' b') hP, noiseMean, sum_filter, h₂, ← hρ]
    exact sum_congr rfl fun t _ => by rw [hX, mul_ite, mul_one, mul_zero]
  rw [← h₃]
  have h₄ : ∀ a b a' b' : ZMod 2, a' + b' = a + b → a' = a ∧ b' = b ∨ a' = a + 1 ∧ b' = b + 1 := by
    decide
  rcases h₄ a b a' b' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_pos (hn₀ _) (hn₀ _)).le) hab
    have h₅ : d ^ 2 ≤ d := by nlinarith
    exact (mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.2 (by linarith))).trans h₅
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hab (exp_pos _).le).trans hX₂)
    have h₅ := mul_le_mul (hn₁ a) (hn₁ b) (hn₀ _).le (mul_pos (exp_pos _) (hn₀ _)).le
    refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans_eq ?_
    rw [show (typeSign a + typeSign b) * ψ - (2 * C - log d) = -(4 * C) + (typeSign a * ψ + C) +
      (typeSign b * ψ + C) + log d by ring, exp_add _ (log d), exp_log hd₀,
      exp_add _ (typeSign b * ψ + C), exp_add (-(4 * C))]
    ring

end AdditionalLemmas.RandomBond
