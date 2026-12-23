/-
Errors on an event that leaves a relative sign open.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess

/-!
# Errors on an event that leaves a relative sign open

The best guess of the relative sign of two sets is the best one on every event `f` that says nothing
about this sign, not only on average.  So on such an event, too, a rule for other bonds bounds the
error, and whoever is told less errs more often.

## Main results

* `ComparisonTheorems.RandomBond.noiseMean_mul_setError_le`: no rule is better than the best guess.
* `ComparisonTheorems.RandomBond.Tells.noiseMean_mul_setError_le`: a window far from the event.
* `ComparisonTheorems.RandomBond.noiseMean_mul_setError_mono`: who is told less errs more often.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {A S A' S' W : Set V} {D D' : Set E} {f F : (E → ZMod 2) → ℝ} {ε : ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- An event that does not see the relative sign does not change when one of the sets is turned. -/
theorem apply_add_border (hAS : Disjoint A S)
    (hf : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → f (c + cut ends σ) = f c)
    (c : E → ZMod 2) : f (c + border ends A) = f c :=
  hf c _ 1 0 (fun _ hv => Set.indicator_of_mem hv _) fun _ hv =>
    Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv) _

/-- The mean error of the best guess on an event that does not see the relative sign. -/
theorem noiseMean_mul_setError (h : ∀ e, 0 < p e ∧ p e < 1) (hAS : Disjoint A S)
    (hf : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → f (c + cut ends σ) = f c) :
    noiseMean p (fun c => f c * setError ends p A S c) =
      (∑ c, f c * min (toldWeight ends p (A ∪ S) c)
        (toldWeight ends p (A ∪ S) (c + border ends A))) /
          (2 * Fintype.card (vanishing (A ∪ S))) := by
  have h0 := sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing (A ∪ S)).subtype) (noise p)
    (f := fun c => f c * setError ends p A S c) fun c σ => congrArg₂ (· * ·)
      (hf c σ 0 0 (fun v hv => σ.2 v (.inl hv)) fun v hv => σ.2 v (.inr hv)) (setError_add σ.2 c)
  have h1 : ∑ c, toldWeight ends p (A ∪ S) (c + border ends A) * (f c * setError ends p A S c) =
      ∑ c, toldWeight ends p (A ∪ S) c * (f c * setError ends p A S c) :=
    Fintype.sum_equiv (Equiv.addRight (border ends A)) _ _ fun c => by
      rw [Equiv.coe_addRight, setError_add_border, apply_add_border hAS hf]
  have h2 : 2 * ∑ c, toldWeight ends p (A ∪ S) c * (f c * setError ends p A S c) =
      ∑ c, f c * min (toldWeight ends p (A ∪ S) c)
        (toldWeight ends p (A ∪ S) (c + border ends A)) := by
    rw [two_mul]
    nth_rw 2 [← h1]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← add_mul, mul_left_comm, setError, mul_div_cancel₀]
    exact (add_pos (toldWeight_pos h _) (toldWeight_pos h _)).ne'
  rw [noiseMean, h0, ← h2]
  exact (mul_div_mul_left _ _ two_ne_zero).symm

/-- **The best guess is the best one on every event** that does not see the relative sign. -/
theorem noiseMean_mul_setError_le (h : ∀ e, 0 < p e ∧ p e < 1) (hAS : Disjoint A S)
    (hf₀ : ∀ c, 0 ≤ f c)
    (hf : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → f (c + cut ends σ) = f c)
    (hF₀ : ∀ c, 0 ≤ F c) (hF : ∀ c σ a b, a ≠ b → (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) →
      1 ≤ F c + F (c + cut ends σ)) :
    noiseMean p (fun c => f c * setError ends p A S c) ≤ noiseMean p fun c => f c * F c := by
  rw [noiseMean_mul_setError h hAS hf,
    div_le_iff₀ (mul_pos two_pos (Nat.cast_pos.2 Fintype.card_pos))]
  -- the configurations that are not told
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (V → ZMod 2), ∀ τ, τ ∈ Z ↔ ∀ v ∈ A ∪ S, τ v = 0 :=
    ⟨({τ | ∀ v ∈ A ∪ S, τ v = 0} : Finset _), fun τ => by simp⟩
  have hcard : Fintype.card (vanishing (A ∪ S)) = Z.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun τ => (hZ τ).symm)
  have hw : ∀ c, toldWeight ends p (A ∪ S) c = ∑ τ ∈ Z, noise p (c + cut ends τ) := fun c => by
    rw [toldWeight_eq_sum]
    exact sum_congr (Finset.ext fun τ => by simp [hZ]) fun _ _ => rfl
  have h5 : ∀ g : E → ZMod 2, ∑ c, ∑ τ ∈ Z, noise p (c + g + cut ends τ) *
      (f (c + g + cut ends τ) * F (c + g + cut ends τ)) =
        Z.card * noiseMean p fun c => f c * F c := fun g => by
    rw [sum_comm]
    have h6 : ∀ τ : V → ZMod 2, ∑ c, noise p (c + g + cut ends τ) *
        (f (c + g + cut ends τ) * F (c + g + cut ends τ)) = noiseMean p fun c => f c * F c :=
      fun τ => Fintype.sum_equiv (Equiv.addRight (g + cut ends τ)) _ _ fun c => by
        rw [Equiv.coe_addRight, add_assoc]
    rw [sum_congr rfl fun τ _ => h6 τ, sum_const, nsmul_eq_mul]
  have h7 : ∀ c, ∀ τ ∈ Z, f (c + cut ends τ) = f c := fun c τ hτ => by
    rw [hZ] at hτ
    exact hf c τ 0 0 (fun v hv => hτ v (.inl hv)) fun v hv => hτ v (.inr hv)
  have h8 : ∀ c, f c * min (toldWeight ends p (A ∪ S) c)
      (toldWeight ends p (A ∪ S) (c + border ends A)) ≤
      ∑ τ ∈ Z, noise p (c + 0 + cut ends τ) * (f (c + 0 + cut ends τ) * F (c + 0 + cut ends τ)) +
        ∑ τ ∈ Z, noise p (c + border ends A + cut ends τ) *
          (f (c + border ends A + cut ends τ) * F (c + border ends A + cut ends τ)) := fun c => by
    have h9 : ∀ g, f (c + g) = f c → ∑ τ ∈ Z, noise p (c + g + cut ends τ) *
        (f (c + g + cut ends τ) * F (c + g + cut ends τ)) =
          f c * ∑ τ ∈ Z, noise p (c + g + cut ends τ) * F (c + g + cut ends τ) := fun g hg => by
      rw [mul_sum]
      exact sum_congr rfl fun τ hτ => by rw [h7 _ τ hτ, hg]; ring
    rw [h9 0 (by rw [add_zero]), h9 _ (apply_add_border hAS hf c), ← mul_add, hw, hw, add_zero]
    refine mul_le_mul_of_nonneg_left (min_sum_le ⟨0, (hZ 0).2 fun _ _ => rfl⟩
      (fun τ _ => (noise_pos h _).le) (fun τ _ => (noise_pos h _).le) (fun τ _ => hF₀ _)
      (fun τ _ => hF₀ _) fun τ hτ τ' hτ' => ?_) (hf₀ c)
    rw [hZ] at hτ hτ'
    have h9 := hF (c + cut ends τ) (A.indicator 1 + τ + τ') 1 0 one_ne_zero (fun v hv => ?_)
      fun v hv => ?_
    · have h10 : c + cut ends τ + cut ends (A.indicator 1 + τ + τ') =
          c + border ends A + cut ends τ' := funext fun e => by
        simp only [border, map_add, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (cut ends τ e)
      rwa [h10] at h9
    · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hv, hτ v (.inl hv), hτ' v (.inl hv),
        add_zero, add_zero, Pi.one_apply]
    · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv),
        hτ v (.inr hv), hτ' v (.inr hv), add_zero, add_zero]
  refine (sum_le_sum fun c _ => h8 c).trans_eq ?_
  rw [sum_add_distrib, h5, h5, hcard]
  ring

/-- **A window far from the event.** If it tells the relative sign, then the error on the event is
small, however rare the event is. -/
theorem Tells.noiseMean_mul_setError_le {P : E → ℝ} {T : Set E} (hT : Tells ends p W A' S' ε)
    (h : ∀ e, 0 < P e ∧ P e < 1) (hP : ∀ e ∈ inside ends W, P e = p e) (hA : A' ⊆ A) (hS : S' ⊆ S)
    (hAS : Disjoint A S) (hf₀ : ∀ c, 0 ≤ f c)
    (hf : ∀ c σ a b, (∀ v ∈ A, σ v = a) → (∀ v ∈ S, σ v = b) → f (c + cut ends σ) = f c)
    (hfT : DependsOn f T) (hTW : Disjoint T (inside ends W)) :
    noiseMean P (fun c => f c * setError ends P A S c) ≤ noiseMean P f * ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := hT
  refine (RandomBond.noiseMean_mul_setError_le h hAS hf₀ hf h0 fun c σ a b hab ha hb =>
    h2 c σ a b hab (fun v hv => ha v (hA hv)) fun v hv => hb v (hS hv)).trans ?_
  rw [noiseMean_mul hTW hfT h1, noiseMean_congr h1 hP]
  exact mul_le_mul_of_nonneg_left h3 (noiseMean_nonneg h hf₀)

/-- **Who is told less errs more often**, also on an event that the poorer data contain. -/
theorem noiseMean_mul_setError_mono (h : ∀ e, 0 < p e ∧ p e < 1) (hD : D' ⊆ D) (hA : A' ⊆ A)
    (hS : S' ⊆ S) (hAS : Disjoint A S) (hf₀ : ∀ c, 0 ≤ f c) (hfD : DependsOn f D')
    (hf : ∀ c σ a b, (∀ v ∈ A', σ v = a) → (∀ v ∈ S', σ v = b) → f (c + cut ends σ) = f c) :
    noiseMean (seen p D) (fun c => f c * setError ends (seen p D) A S c) ≤
      noiseMean (seen p D') fun c => f c * setError ends (seen p D') A' S' c := by
  have hAS' : Disjoint A' S' := hAS.mono hA hS
  have h' := seen_mem h D'
  set w := toldWeight ends (seen p D') (A' ∪ S') with hw
  -- the best guess of those who are told less
  set F : (E → ZMod 2) → ℝ := fun c => if w c < w (c + border ends A') then 1 else
    if w (c + border ends A') < w c then 0 else 1 / 2 with hF
  have h1 : ∀ c, F c + F (c + border ends A') = 1 := fun c => by
    simp only [hF, border_add_border]
    split_ifs <;> linarith
  have h2 : ∀ c σ, (∀ v ∈ A' ∪ S', σ v = 0) → F (c + cut ends σ) = F c := fun c σ hσ => by
    simp only [hF, add_right_comm c _ (border ends A'), hw, toldWeight_add hσ]
  have h3 : DependsOn F D' := fun c c' hc => by
    have h4 : w c = w c' := dependsOn_toldWeight _ _ hc
    have h5 : w (c + border ends A') = w (c' + border ends A') :=
      dependsOn_toldWeight _ _ fun e he => congrArg (· + _) (hc e he)
    simp only [hF, h4, h5]
  refine (noiseMean_mul_setError_le (F := F) (seen_mem h D) hAS hf₀ (fun c σ a b ha hb =>
    hf c σ a b (fun v hv => ha v (hA hv)) fun v hv => hb v (hS hv)) (fun c => ?_)
      fun c σ a b hab ha hb => ?_).trans_eq ?_
  · simp only [hF]
    split_ifs <;> norm_num
  · -- the configuration is that of `A'`, but for a sign and for spins that are not told
    obtain ⟨τ, hτ⟩ : ∃ τ : V → ZMod 2, ∀ v, τ v = σ v + A'.indicator 1 v + b := ⟨_, fun _ => rfl⟩
    have h4 : ∀ v ∈ A' ∪ S', τ v = 0 := fun v hv => by
      rw [hτ]
      by_cases hvA : v ∈ A'
      · have h5 : ∀ a b : ZMod 2, a ≠ b → a + 1 + b = 0 := by decide
        rw [ha v (hA hvA), Set.indicator_of_mem hvA, Pi.one_apply, h5 a b hab]
      · rw [hb v (hS (hv.resolve_left hvA)), Set.indicator_of_notMem hvA, add_zero,
          CharTwo.add_self_eq_zero]
    have h5 : cut ends σ = border ends A' + cut ends τ := funext fun e => by
      simp only [border, Pi.add_apply, cut_apply, hτ]
      grind
    rw [h5, ← add_assoc, h2 _ τ h4, h1]
  · have h4 : DependsOn (fun c => f c * F c) D' := fun c c' hc =>
      congrArg₂ (· * ·) (hfD hc) (h3 hc)
    have h5 : noiseMean (seen p D) (fun c => f c * F c) =
        noiseMean (seen p D') fun c => f c * F c :=
      noiseMean_congr h4 fun e he => (if_pos (hD he)).trans (if_pos he).symm
    have h6 := sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing (A' ∪ S')).subtype)
      (noise (seen p D')) (f := fun c => f c * F c) fun c σ => congrArg₂ (· * ·)
        (hf c σ 0 0 (fun v hv => σ.2 v (.inl hv)) fun v hv => σ.2 v (.inr hv)) (h2 c σ σ.2)
    rw [h5, noiseMean_mul_setError h' hAS' hf, noiseMean, h6, ← mul_div_mul_left _ _ two_ne_zero]
    refine congrArg (· / _) ?_
    have h7 : ∑ c, w (c + border ends A') * (f c * F (c + border ends A')) =
        ∑ c, w c * (f c * F c) :=
      Fintype.sum_equiv (Equiv.addRight (border ends A')) _ _ fun c => by
        rw [Equiv.coe_addRight, apply_add_border hAS' hf]
    change 2 * ∑ c, w c * (f c * F c) = ∑ c, f c * min (w c) (w (c + border ends A'))
    rw [two_mul]
    nth_rw 2 [← h7]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [hF, border_add_border]
    rcases lt_trichotomy (w c) (w (c + border ends A')) with h8 | h8 | h8
    · rw [if_pos h8, if_neg h8.not_gt, if_pos h8, min_eq_left h8.le]
      ring
    · rw [← h8, if_neg (lt_irrefl _), if_neg (lt_irrefl _), min_self]
      ring
    · rw [if_neg h8.not_gt, if_pos h8, if_pos h8, min_eq_right h8.le]
      ring

end ComparisonTheorems.RandomBond
