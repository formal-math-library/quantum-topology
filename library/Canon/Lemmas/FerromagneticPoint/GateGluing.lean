/-
Gates of small probability glue to a class that is undecided with positive probability.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess
import Canon.Lemmas.FerromagneticPoint.Cheap
import Canon.Lemmas.FerromagneticPoint.Modes
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gates glue

A network is observed through noise, and `u` is a class of signs to be read off.  A gate is a place
with an event of small probability on which `u` is undecided, although more spins are told.  If
there are many gates, and the events are rare because of the bonds near the gates, then after
further noise `u` is undecided with a probability that does not depend on the network.

The sum of the gates has the same mass for both classes, hence `u` is undecided where this mass is.
The mass is not on a small set, since its second moment after further noise is bounded: a product of
modes is damped by a factor for each of its bonds, and is far from most of the gates.

## Main definitions

* `ComparisonTheorems.RandomBond.gateOdds`: the odds of a class, cut off at `1`, on an event.

## Main results

* `ComparisonTheorems.RandomBond.sq_sum_le_of_balanced`: a certificate that a class is undecided.
* `ComparisonTheorems.RandomBond.exists_forall_le_sum_noise`: small functions at many places glue.
* `ComparisonTheorems.RandomBond.exists_forall_le_sum_noise_of_gate_tuples`: tuples of gates glue.
* `ComparisonTheorems.RandomBond.exists_forall_le_sum_noise_of_gates`: the gates of a network glue.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

section Certificate

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G] {ω : A → ℝ}
  {d : G →+ A}

/-- **A certificate that a class is undecided.** If the function `Ψ` has the same mass for the
classes `0` and `u`, then `u` is undecided with a probability of at least half the share of the
first moment in the second moment of `Ψ`. -/
theorem sq_sum_le_of_balanced (hω : ∀ a, 0 ≤ ω a) (hω₁ : ∑ a, ω a = 1) {u : A} {Ψ : A → ℝ}
    (h : ∀ t, ∑ x, ω (t + d x) * Ψ (t + d x) = ∑ x, ω (t + u + d x) * Ψ (t + u + d x)) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    (∑ a, ω a * Ψ a) ^ 2 ≤ 2 * (∑ a with κ * likelihood ω d a ≤ likelihood ω d (a + u), ω a + κ) *
      ∑ a, ω a * Ψ a ^ 2 := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  -- a sum over the errors is a sum over the observations and the truth
  have h₁ : ∀ H : A → ℝ, Fintype.card G * ∑ z, H z = ∑ t, ∑ x, H (t + d x) := fun H => by
    have h₀ : ∀ x, ∑ t, H (t + d x) = ∑ z, H z := fun x => Equiv.sum_comp (Equiv.addRight (d x)) H
    rw [sum_comm, sum_congr rfl fun x _ => h₀ x, sum_const, card_univ, nsmul_eq_mul]
  set L := likelihood ω d with hL
  set M : A → ℝ := fun t => ∑ x, ω (t + d x) * Ψ (t + d x) with hM
  set U : A → ℝ := fun t => ∑ x, ω (t + d x) * Ψ (t + d x) ^ 2 with hU
  have hL₀ : ∀ t, 0 ≤ L t := fun t => sum_nonneg fun x _ => hω _
  have hU₀ : ∀ t, 0 ≤ U t := fun t => sum_nonneg fun x _ => mul_nonneg (hω _) (sq_nonneg _)
  have hMLU : ∀ t, M t ^ 2 ≤ L t * U t := fun t =>
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => hω _)
      (fun x _ => mul_nonneg (hω _) (sq_nonneg _)) fun x _ => le_of_eq (by ring)
  have h₂ : ∑ t with κ * L t ≤ L (t + u), L t =
      Fintype.card G * ∑ a with κ * L a ≤ L (a + u), ω a := by
    have := sum_mul_eq_sum_likelihood (d := d) ω
      (f := fun a => if κ * L a ≤ L (a + u) then 1 else 0) fun t x => by
        simp only [hL, add_right_comm _ (d x), likelihood_add]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at this
    rw [this, mul_div_cancel₀ _ hG.ne']
  have h₃ : (∑ t with κ * L t ≤ L (t + u), M t) ^ 2 ≤
      (∑ t with κ * L t ≤ L (t + u), L t) * ∑ t, U t :=
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => hL₀ t) (fun t _ => hU₀ t)
      fun t _ => hMLU t).trans (mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg hU₀) (sum_nonneg fun t _ => hL₀ t))
  have h₄ : (∑ t with ¬κ * L t ≤ L (t + u), M t) ^ 2 ≤ κ * (∑ t, L t) * ∑ t, U t := by
    have h₅ : ∑ t with ¬κ * L t ≤ L (t + u), M t = ∑ t with ¬κ * L t ≤ L (t + u), M (t + u) :=
      sum_congr rfl fun t _ => h t
    rw [h₅]
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => hL₀ (t + u)) (fun t _ => hU₀ (t + u))
      fun t _ => hMLU (t + u)).trans (mul_le_mul ?_ ?_ (sum_nonneg fun t _ => hU₀ _)
        (mul_nonneg hκ (sum_nonneg fun t _ => hL₀ _)))
    · rw [mul_sum]
      exact (sum_le_sum fun t ht => (not_le.1 (mem_filter.1 ht).2).le).trans
        (sum_le_univ_sum_of_nonneg fun t => mul_nonneg hκ (hL₀ t))
    · rw [← Equiv.sum_comp (Equiv.addRight u) U]
      exact sum_le_univ_sum_of_nonneg fun t => hU₀ (t + u)
  have h₆ : ∑ t, M t = Fintype.card G * ∑ a, ω a * Ψ a := (h₁ fun a => ω a * Ψ a).symm
  have h₇ : ∑ t, L t = Fintype.card G := by
    rw [← mul_one (Fintype.card G : ℝ), ← hω₁, h₁]
    rfl
  have h₈ : ∑ t, U t = Fintype.card G * ∑ a, ω a * Ψ a ^ 2 :=
    (h₁ fun a => ω a * Ψ a ^ 2).symm
  rw [h₇, h₈] at h₄
  rw [h₂, h₈] at h₃
  rw [← sum_filter_add_sum_filter_not univ fun t => κ * L t ≤ L (t + u)] at h₆
  refine le_of_mul_le_mul_left ?_ (pow_pos hG 2)
  rw [← mul_pow, ← h₆]
  nlinarith [sq_nonneg (∑ t with κ * L t ≤ L (t + u), M t - ∑ t with ¬κ * L t ≤ L (t + u), M t)]

end Certificate

section Levels

variable {E ι Λ : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [Fintype Λ]

/-- **The second moment of a sum of small functions**, after further noise `r z`.  For every level
`l` the function `φ z` is bounded by a function of the errors in `B z l`.  The levels have weights
`β`, and every nonempty set `T` of errors avoids the sets `B z l` for levels of small total weight.
-/
theorem sum_sq_sum_coefficient_le {p r : ι → E → ℝ} {q : E → ℝ} (h₀ : ∀ z e, 0 ≤ p z e)
    (h₁ : ∀ z e, p z e ≤ 1) (hq₀ : ∀ e, 0 ≤ q e) (hq₁ : ∀ e, q e ≤ 1) {ρ : ℝ}
    (hρ : ∀ z e, p z e ≠ 0 → q e * (1 - q e) * ((1 - 2 * r z e) / (q e * (1 - q e))) ^ 2 ≤
      ρ * (p z e * (1 - p z e))⁻¹)
    {B : ι → Λ → Set E} {β : ι → Λ → ℝ} {M w : ℝ} (hM : 0 ≤ M) (hβ : ∀ z l, 0 < β z l)
    (hB : ∀ T : Finset E, T.Nonempty → ∃ l : ι → Λ, (∀ z, ∀ e ∈ T, e ∉ B z (l z)) ∧
      ρ ^ T.card * ∑ z, β z (l z) ≤ M)
    {φ : ι → (E → ZMod 2) → ℝ}
    (hφ : ∀ z a, 0 ≤ φ z a) {F : ι → Λ → (E → ZMod 2) → ℝ} (hF : ∀ z l a, φ z a ≤ F z l a)
    (hFB : ∀ z l, DependsOn (F z l) (B z l))
    (hw : ∀ z, ∑ l, noiseMean (p z) (F z l) / β z l ≤ w) :
    ∑ k, (∏ e, if k e = 0 then 1 else q e * (1 - q e)) * (∑ z, (∏ e, if k e = 0 then 1 else
      (1 - 2 * r z e) / (q e * (1 - q e))) * coefficient (p z) (φ z) k) ^ 2 ≤
      (∑ z, noiseMean (p z) (φ z)) ^ 2 + M * w * ∑ z, noiseMean (p z) (φ z) := by
  have hpq : ∀ z e, 0 ≤ (p z e * (1 - p z e))⁻¹ := fun z e =>
    inv_nonneg.2 (mul_nonneg (h₀ z e) (sub_nonneg.2 (h₁ z e)))
  have hqq : ∀ e, 0 ≤ q e * (1 - q e) := fun e => mul_nonneg (hq₀ e) (sub_nonneg.2 (hq₁ e))
  -- the part of a gate in the modes `k`
  set X : ι → (E → ZMod 2) → ℝ := fun z k =>
    (∏ e, if k e = 0 then 1 else (p z e * (1 - p z e))⁻¹) * coefficient (p z) (φ z) k ^ 2 with hX
  have hX₀ : ∀ z k, 0 ≤ X z k := fun z k => mul_nonneg (prod_nonneg fun e _ => by
    split_ifs
    exacts [zero_le_one, hpq z e]) (sq_nonneg _)
  have h₂ : ∀ k : E → ZMod 2, k ≠ 0 → (∏ e, if k e = 0 then 1 else q e * (1 - q e)) *
      (∑ z, (∏ e, if k e = 0 then 1 else (1 - 2 * r z e) / (q e * (1 - q e))) *
        coefficient (p z) (φ z) k) ^ 2 ≤
      M * ∑ z, ∑ l, if ∀ e ∈ B z l, k e = 0 then X z k / β z l else 0 := fun k hk => by
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.1 hk
    obtain ⟨l, hl, hM'⟩ := hB {e | k e ≠ 0} ⟨e₀, by simpa using he₀⟩
    have h₃ : ∀ z, (∏ e, if k e = 0 then 1 else q e * (1 - q e)) *
        ((∏ e, if k e = 0 then 1 else (1 - 2 * r z e) / (q e * (1 - q e))) *
          coefficient (p z) (φ z) k) ^ 2 ≤ ρ ^ #{e | k e ≠ 0} * X z k := fun z => by
      by_cases h : ∃ e, k e ≠ 0 ∧ p z e = 0
      · obtain ⟨e, he, hpe⟩ := h
        have : coefficient (p z) (φ z) k = 0 := sum_eq_zero fun a _ => by
          by_cases ha : a e = 0
          · rw [prod_eq_zero (mem_univ e) (by simp [mode, he, ha, hpe]), zero_mul]
          · have : noise (p z) a = 0 := prod_eq_zero (mem_univ e) (by simp [ha, hpe])
            rw [this, zero_mul, mul_zero]
        simp [X, this]
      push Not at h
      rw [hX, mul_pow, ← mul_assoc, ← mul_assoc, ← prod_pow, ← prod_mul_distrib, ← prod_const,
        prod_filter, ← prod_mul_distrib]
      refine mul_le_mul_of_nonneg_right (prod_le_prod (fun e _ => ?_) fun e _ => ?_) (sq_nonneg _)
      · split_ifs
        · simp
        · exact mul_nonneg (hqq e) (sq_nonneg _)
      · by_cases he : k e = 0
        · simp [he]
        · simpa only [he, if_false, ne_eq, not_false_iff, if_true] using hρ z e (h e he)
    set W := ∏ e, if k e = 0 then 1 else q e * (1 - q e)
    set x : ι → ℝ := fun z => (∏ e, if k e = 0 then 1 else (1 - 2 * r z e) / (q e * (1 - q e))) *
      coefficient (p z) (φ z) k
    have hW : 0 ≤ W := prod_nonneg fun e _ => by
      split_ifs
      exacts [zero_le_one, hqq e]
    calc W * (∑ z, x z) ^ 2 ≤ W * ((∑ z, β z (l z)) * ∑ z, x z ^ 2 / β z (l z)) :=
          mul_le_mul_of_nonneg_left (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => (hβ z _).le)
            (fun z _ => div_nonneg (sq_nonneg _) (hβ z _).le)
              fun z _ => (mul_div_cancel₀ _ (hβ z _).ne').ge) hW
      _ = (∑ z, β z (l z)) * ∑ z, W * x z ^ 2 / β z (l z) := by
          simp only [mul_div_assoc, ← mul_sum]
          ring
      _ ≤ (∑ z, β z (l z)) * ∑ z, ρ ^ #{e | k e ≠ 0} * X z k / β z (l z) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
            div_le_div_of_nonneg_right (h₃ z) (hβ z _).le) (sum_nonneg fun z _ => (hβ z _).le)
      _ = (ρ ^ #{e | k e ≠ 0} * ∑ z, β z (l z)) * ∑ z, X z k / β z (l z) := by
          simp only [mul_div_assoc, ← mul_sum]
          ring
      _ ≤ M * ∑ z, ∑ l, if ∀ e ∈ B z l, k e = 0 then X z k / β z l else 0 := by
          refine mul_le_mul hM' (sum_le_sum fun z _ => ?_)
            (sum_nonneg fun z _ => div_nonneg (hX₀ z k) (hβ z _).le) hM
          refine le_of_eq_of_le (if_pos fun e he => ?_).symm (single_le_sum (f := fun l =>
            if ∀ e ∈ B z l, k e = 0 then X z k / β z l else 0) (fun l _ => ?_) (mem_univ (l z)))
          · by_contra h
            exact hl z e (mem_filter.2 ⟨mem_univ e, h⟩) he
          · split_ifs
            exacts [div_nonneg (hX₀ z k) (hβ z _).le, le_rfl]
  rw [← add_sum_erase _ _ (mem_univ (0 : E → ZMod 2))]
  refine add_le_add ?_ ?_
  · simp [coefficient_zero]
  calc _ ≤ ∑ k, M * ∑ z, ∑ l, if ∀ e ∈ B z l, k e = 0 then X z k / β z l else 0 := by
        refine (sum_le_sum fun k hk => h₂ k (mem_erase.1 hk).1).trans
          (sum_le_univ_sum_of_nonneg fun k => mul_nonneg hM (sum_nonneg fun z _ =>
            sum_nonneg fun l _ => ?_))
        split_ifs
        exacts [div_nonneg (hX₀ z k) (hβ z _).le, le_rfl]
    _ = M * ∑ z, ∑ l, (∑ k with ∀ e ∈ B z l, k e = 0, X z k) / β z l := by
        rw [← mul_sum, sum_comm]
        refine congrArg _ (sum_congr rfl fun z _ => ?_)
        rw [sum_comm]
        exact sum_congr rfl fun l _ => by rw [sum_div, sum_filter]
    _ ≤ M * ∑ z, w * noiseMean (p z) (φ z) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) hM
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw z)
          (sum_nonneg fun a _ => mul_nonneg (noise_nonneg (h₀ z) (h₁ z) a) (hφ z a)))
        rw [sum_mul]
        refine sum_le_sum fun l _ => ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (sum_coefficient_sq_le (h₀ z) (h₁ z) (hφ z) (hF z l) (hFB z l)) (hβ z l).le
    _ = M * w * ∑ z, noiseMean (p z) (φ z) := by rw [← mul_sum, mul_assoc]

/-- **Small functions glue.** Suppose that every function `φ z` has the same mass for the classes
`0` and `u`, in the setting of `sum_sq_sum_coefficient_le`.  If the sum of their means is large,
then `u` is undecided with positive probability after the further noise. -/
theorem sq_sum_noiseMean_le {G : Type*} [AddCommGroup G] [Fintype G] {d : G →+ (E → ZMod 2)}
    {u : E → ZMod 2} {p r : ι → E → ℝ} {q : E → ℝ} (h₀ : ∀ z e, 0 ≤ p z e)
    (h₁ : ∀ z e, p z e ≤ 1) (hq₀ : ∀ e, 0 ≤ q e) (hq₁ : ∀ e, q e ≤ 1)
    (hq : ∀ z e, q e = p z e * (1 - r z e) + (1 - p z e) * r z e)
    (h : ∀ z e, q e ≠ 1 ∧ (q e = 0 → p z e = 0 ∧ r z e = 0)) {ρ : ℝ}
    (hρ : ∀ z e, p z e ≠ 0 → q e * (1 - q e) * ((1 - 2 * r z e) / (q e * (1 - q e))) ^ 2 ≤
      ρ * (p z e * (1 - p z e))⁻¹)
    {B : ι → Λ → Set E} {β : ι → Λ → ℝ} {M w : ℝ} (hM : 0 ≤ M) (hβ : ∀ z l, 0 < β z l)
    (hB : ∀ T : Finset E, T.Nonempty → ∃ l : ι → Λ, (∀ z, ∀ e ∈ T, e ∉ B z (l z)) ∧
      ρ ^ T.card * ∑ z, β z (l z) ≤ M)
    {φ : ι → (E → ZMod 2) → ℝ}
    (hφ : ∀ z a, 0 ≤ φ z a) {F : ι → Λ → (E → ZMod 2) → ℝ} (hF : ∀ z l a, φ z a ≤ F z l a)
    (hFB : ∀ z l, DependsOn (F z l) (B z l))
    (hw : ∀ z, ∑ l, noiseMean (p z) (F z l) / β z l ≤ w)
    (hφu : ∀ z t, ∑ x, noise (p z) (t + d x) * φ z (t + d x) =
      ∑ x, noise (p z) (t + u + d x) * φ z (t + u + d x)) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∑ z, noiseMean (p z) (φ z)) ^ 2 ≤
      2 * (∑ a with κ * likelihood (noise q) d a ≤ likelihood (noise q) d (a + u), noise q a + κ) *
        ((∑ z, noiseMean (p z) (φ z)) ^ 2 + M * w * ∑ z, noiseMean (p z) (φ z)) := by
  set x : ι → (E → ZMod 2) → ℝ := fun z k => (∏ e, if k e = 0 then 1 else (1 - 2 * r z e) /
    (q e * (1 - q e))) * coefficient (p z) (φ z) k
  set Ψ : (E → ZMod 2) → ℝ := fun t => ∑ k, (∏ e, mode (q e) (k e) (t e)) * ∑ z, x z k with hΨ
  have h₂ : ∀ t, noise q t * Ψ t = ∑ z, ∑ n, noise (r z) n * (noise (p z) (t + n) * φ z (t + n)) :=
    fun t => by
      simp only [hΨ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← noise_mul_sum_coefficient (hq z) (h z), mul_sum]
      exact sum_congr rfl fun k _ => by ring
  have h₃ : ∑ a, noise q a * Ψ a = ∑ z, noiseMean (p z) (φ z) := by
    simp only [h₂]
    rw [sum_comm]
    exact sum_congr rfl fun z _ =>
      (sum_eq_sum_sum (sum_noise (r z)) fun a => noise (p z) a * φ z a).symm
  have h₄ := sq_sum_le_of_balanced (d := d) (u := u) (Ψ := Ψ) (noise_nonneg hq₀ hq₁) (sum_noise q)
    (fun t => ?_) hκ
  · rw [h₃] at h₄
    refine h₄.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two
      (add_nonneg (sum_nonneg fun a _ => noise_nonneg hq₀ hq₁ a) hκ)))
    exact (noiseMean_sq_sum q fun k => ∑ z, x z k).trans_le
      (sum_sq_sum_coefficient_le h₀ h₁ hq₀ hq₁ hρ hM hβ hB hφ hF hFB hw)
  · have h₅ : ∀ s, ∑ y, noise q (s + d y) * Ψ (s + d y) =
        ∑ z, ∑ n, noise (r z) n * ∑ y, noise (p z) (s + n + d y) * φ z (s + n + d y) := fun s => by
      simp only [h₂, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_congr rfl fun y _ => by rw [add_right_comm]
    rw [h₅, h₅]
    refine sum_congr rfl fun z _ => sum_congr rfl fun n _ => ?_
    rw [hφu, add_right_comm]

/-- The further noise `r` that turns the error `x` into `y`, and how it damps a deviation. -/
theorem exists_further_noise {p q x y : ℝ} (hpq : p < q) (hq : q < 1 / 2) (hx : 0 ≤ x)
    (h : x = 0 ∧ y = 0 ∨ x ≤ 1 ∧ y = 1 / 2 ∨ x ≤ p ∧ y = q) :
    ∃ r, y = x * (1 - r) + (1 - x) * r ∧ (y = 0 → x = 0 ∧ r = 0) ∧
      (x ≠ 0 → y * (1 - y) * ((1 - 2 * r) / (y * (1 - y))) ^ 2 ≤
        ((1 - 2 * q) / (1 - 2 * p)) ^ 2 * (x * (1 - x))⁻¹) := by
  rcases h with h | h | h
  · exact ⟨0, by simp [h.1, h.2], fun _ => ⟨h.1, rfl⟩, fun h' => (h' h.1).elim⟩
  · refine ⟨1 / 2, by rw [h.2]; ring, fun h' => by norm_num [h'] at h, fun _ => ?_⟩
    have := mul_nonneg (sq_nonneg ((1 - 2 * q) / (1 - 2 * p)))
      (inv_nonneg.2 (mul_nonneg hx (sub_nonneg.2 h.1)))
    simpa using this
  · have h₁ : 0 < 1 - 2 * x := by linarith
    have h₂ : 1 - 2 * ((q - x) / (1 - 2 * x)) = (1 - 2 * q) / (1 - 2 * x) := by
      rw [eq_div_iff h₁.ne']
      linear_combination -2 * div_mul_cancel₀ (q - x) h₁.ne'
    refine ⟨(q - x) / (1 - 2 * x), ?_, fun h' => by linarith, fun h' => ?_⟩
    · rw [h.2]
      linear_combination -div_mul_cancel₀ (q - x) h₁.ne'
    have h₃ : 0 < x * (1 - x) := mul_pos (hx.lt_of_ne' h') (by linarith)
    have h₄ : x * (1 - x) ≤ q * (1 - q) := by nlinarith
    rw [h₂, h.2]
    calc _ = ((1 - 2 * q) / (1 - 2 * x)) ^ 2 * (q * (1 - q))⁻¹ := by
          rw [div_pow _ (q * (1 - q)), mul_div_left_comm, pow_two (q * (1 - q)),
            div_mul_cancel_left₀ (h₃.trans_le h₄).ne']
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (div_nonneg (by linarith) h₁.le)
          (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)) 2)
            (inv_anti₀ h₃ h₄) (inv_nonneg.2 (h₃.trans_le h₄).le) (sq_nonneg _)

/-- The sum over the scales of `m` places. -/
theorem sum_prod_sqrt_le (m n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∑ j : Fin m → Fin (n + 1), ∏ i, √b ^ (j i : ℕ) * √a ^ (n - j i) ≤
      (√b ^ n * (1 - √a / √b)⁻¹) ^ m := by
  have hb := Real.sqrt_pos.2 (ha.trans hab)
  rw [← Fintype.sum_pow fun j : Fin (n + 1) => √b ^ (j : ℕ) * √a ^ (n - j)]
  refine pow_le_pow_left₀ (sum_nonneg fun j _ => by positivity) ?_ m
  have h₁ : ∑ i ∈ range (n + 1), (√a / √b) ^ i ≤ (1 - √a / √b)⁻¹ := by
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) (by positivity)
      ((div_lt_one hb).2 (Real.sqrt_lt_sqrt ha.le hab))
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hb.le n))
  rw [Fin.sum_univ_eq_sum_range fun j => √b ^ j * √a ^ (n - j),
    ← sum_range_reflect (fun i => (√a / √b) ^ i), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h₂ : √b ^ n = √b ^ j * √b ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hj))]
  rw [Nat.add_sub_cancel, div_pow, h₂]
  field_simp

/-- **Small functions at many places glue.** Every `z` stands for `m` places, and `D z i e` is the
scale of the distance between the place `i` of `z` and the error `e`.  For given errors and scales
`j` there are at most `C * ∏ i, b ^ j i` such `z`, and there are at least `c * (b ^ n) ^ m` in all.
The function `φ z` has the same mass for the classes `0` and `u`, and its mean is at least `f`.  For
all scales `j` it is bounded by a function of the errors that are nearer than `j i` to one of the
places, whose mean is at most `A * f * ∏ i, a ^ (n - j i)`, where `a < b`.  Then `u` is undecided
with positive probability after further noise, however small `f` is. -/
theorem exists_forall_le_sum_noise (m : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1 / 2)
    {a b c A C : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ κ > 0, ∀ (E : Type*) [Fintype E] [DecidableEq E] (G : Type*) [AddCommGroup G] [Fintype G]
      (ι : Type*) [Fintype ι] (d : G →+ (E → ZMod 2)) (u : E → ZMod 2) (P : ι → E → ℝ)
      (Q : E → ℝ) (n : ℕ) (D : ι → Fin m → E → Fin (n + 1)) (f : ℝ) (φ : ι → (E → ZMod 2) → ℝ)
      (F : ι → (Fin m → Fin (n + 1)) → (E → ZMod 2) → ℝ), (∀ z e, 0 ≤ P z e) →
      (∀ z e, P z e = 0 ∧ Q e = 0 ∨ P z e ≤ 1 ∧ Q e = 1 / 2 ∨ P z e ≤ p ∧ Q e = q) →
      (∀ (e : Fin m → E) (j : Fin m → Fin (n + 1)), (#{z | ∀ i, D z i (e i) = j i} : ℝ) ≤
        C * ∏ i, b ^ (j i : ℕ)) →
      c * (b ^ n) ^ m ≤ Fintype.card ι → (∀ z t, 0 ≤ φ z t) → (∀ z j t, φ z t ≤ F z j t) →
      (∀ z j, DependsOn (F z j) {e | ∃ i, D z i e < j i}) →
      (∀ z j, noiseMean (P z) (F z j) ≤ A * f * ∏ i, a ^ (n - j i)) →
      0 < f → (∀ z, f ≤ noiseMean (P z) (φ z)) →
      (∀ z t, ∑ x, noise (P z) (t + d x) * φ z (t + d x) =
        ∑ x, noise (P z) (t + u + d x) * φ z (t + u + d x)) →
      κ ≤ ∑ t with κ * likelihood (noise Q) d t ≤ likelihood (noise Q) d (t + u), noise Q t := by
  have hb : 0 < b := ha.trans hab
  have h2 : 0 < 1 - 2 * p := by linarith
  -- the damping of one mode, and the ratio of the sums over the scales
  set ρ := ((1 - 2 * q) / (1 - 2 * p)) ^ 2 with hρ
  have hρ₀ : 0 ≤ ρ := sq_nonneg _
  have hρ₁ : ρ < 1 := pow_lt_one₀ (div_nonneg (by linarith) h2.le)
    ((div_lt_one h2).2 (by linarith)) two_ne_zero
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one m
    (abs_lt.2 ⟨by linarith, hρ₁⟩)).bddAbove_range
  have hM₁ : ∀ N : ℕ, (N : ℝ) ^ m * ρ ^ N ≤ M := fun N => hM ⟨N, rfl⟩
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ ((0 : ℕ) : ℝ) ^ m * ρ ^ 0).trans (hM₁ 0)
  set s := √a / √b with hs
  have hs₀ : 0 < s := div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hs₁ : s < 1 := (div_lt_one (Real.sqrt_pos.2 hb)).2 (Real.sqrt_lt_sqrt ha.le hab)
  have hs₂ : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hs₁.le)
  set K := M * (C * (1 - s)⁻¹ ^ m) * (A * (1 - s)⁻¹ ^ m) / c with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨(4 * (1 + K))⁻¹, by positivity, fun E _ _ G _ _ ι _ d u P Q n D f φ F hP hPQ hN hι hφ
    hF hFD hw hf hfφ hu => ?_⟩
  -- the further noise of each gate
  choose R hR hQR hRρ using fun z e => exists_further_noise hpq hq (hP z e) (hPQ z e)
  have hP₁ : ∀ z e, P z e ≤ 1 := fun z e => by
    rcases hPQ z e with h | h | h <;> linarith [h.1]
  -- the sums over the scales
  set W := √b ^ n * (1 - s)⁻¹ with hW
  have hWm := sum_prod_sqrt_le m n ha hab
  set β : Fin (n + 1) → ℝ := fun j => √a ^ (n - j) / √b ^ (j : ℕ) with hβ
  have hβ₀ : ∀ j, 0 < β j := fun j => by positivity
  have hβN : ∀ e : Fin m → E, ∑ z, ∏ i, β (D z i (e i)) ≤ C * W ^ m := fun e => by
    rw [← sum_fiberwise univ fun z i => D z i (e i)]
    refine le_trans (sum_le_sum fun j _ => ?_)
      ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hWm hC))
    have h₁ : ∀ j : ℕ, b ^ j = √b ^ j * √b ^ j := fun j => by
      rw [← mul_pow, Real.mul_self_sqrt hb.le]
    have h₂ : ∀ z ∈ ({z | ∀ i, D z i (e i) = j i} : Finset ι),
        ∏ i, β (D z i (e i)) = ∏ i, β (j i) := fun z hz =>
      prod_congr rfl fun i _ => congrArg β ((mem_filter.1 hz).2 i)
    simp only [funext_iff]
    rw [sum_congr rfl h₂, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hN e j) (prod_nonneg fun i _ => (hβ₀ (j i)).le)).trans_eq ?_
    rw [mul_assoc, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [h₁, hβ]
    field_simp
  have hβw : ∀ z, ∑ l, noiseMean (P z) (F z l) / ∏ i, β (l i) ≤ A * f * W ^ m := fun z => by
    refine le_trans (sum_le_sum fun j _ => ?_) ((mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left hWm (mul_nonneg hA hf.le)))
    have h₁ : ∀ j : ℕ, a ^ j = √a ^ j * √a ^ j := fun j => by
      rw [← mul_pow, Real.mul_self_sqrt ha.le]
    refine (div_le_div_of_nonneg_right (hw z j) (prod_nonneg fun i _ => (hβ₀ (j i)).le)).trans_eq ?_
    rw [mul_div_assoc, ← prod_div_distrib]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [h₁, hβ]
    field_simp
  have hcb : 0 < c * (b ^ n) ^ m := by positivity
  have hQ : ∀ e, 0 ≤ Q e ∧ Q e < 1 := fun e => by
    obtain ⟨z⟩ := Fintype.card_pos_iff.1 (Nat.cast_pos.1 (hcb.trans_le hι))
    have := hP z e
    rcases hPQ z e with h | h | h <;> constructor <;> linarith [h.1, h.2]
  have := sq_sum_noiseMean_le (d := d) (u := u) hP hP₁ (fun e => (hQ e).1) (fun e => (hQ e).2.le) hR
    (fun z e => ⟨(hQ e).2.ne, hQR z e⟩) hRρ (Λ := Fin m → Fin (n + 1))
    (β := fun _ l => ∏ i, β (l i)) (B := fun z l => {e | ∃ i, D z i e < l i})
    (M := M * (C * W ^ m)) (w := A * f * W ^ m) ?_ (fun z l => prod_pos fun i _ => hβ₀ (l i))
    (fun T hT => ?_) hφ hF hFD hβw hu (κ := (4 * (1 + K))⁻¹) (by positivity)
  · set V := ∑ t with (4 * (1 + K))⁻¹ * likelihood (noise Q) d t ≤ likelihood (noise Q) d (t + u),
      noise Q t
    set μ := ∑ z, noiseMean (P z) (φ z)
    have hV : 0 ≤ V := sum_nonneg fun t _ =>
      noise_nonneg (fun e => (hQ e).1) (fun e => (hQ e).2.le) t
    have hμ : c * (b ^ n) ^ m * f ≤ μ := by
      refine (mul_le_mul_of_nonneg_right hι hf.le).trans ?_
      rw [← nsmul_eq_mul, ← card_univ]
      exact card_nsmul_le_sum _ _ _ fun z _ => hfφ z
    have hμ₀ : 0 < μ := (mul_pos hcb hf).trans_le hμ
    have hMK : M * (C * W ^ m) * (A * f * W ^ m) ≤ K * μ := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hμ hK₀)
      have h₁ : b ^ n = √b ^ n * √b ^ n := by rw [← mul_pow, Real.mul_self_sqrt hb.le]
      rw [hW, hK, h₁, div_mul_eq_mul_div, eq_div_iff hc.ne']
      simp only [mul_pow]
      ring
    have h₁ : μ ^ 2 ≤ 2 * (V + (4 * (1 + K))⁻¹) * ((1 + K) * μ ^ 2) :=
      this.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h₂ : 1 ≤ 2 * (V + (4 * (1 + K))⁻¹) * (1 + K) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hμ₀ 2)
      rwa [one_mul, mul_assoc]
    have h₃ : (4 * (1 + K))⁻¹ * (1 + K) = 1 / 4 := by field_simp
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 + K)
    linarith
  · positivity
  · choose e he hmin using fun z i => T.exists_min_image (D z i) hT
    refine ⟨fun z i => D z i (e z i), fun z e' he' ⟨i, hi⟩ => (hmin z i e' he').not_gt hi, ?_⟩
    have h₁ : ∑ z, ∏ i, β (D z i (e z i)) ≤ T.card ^ m * (C * W ^ m) := by
      have h₂ : ∀ z, ∏ i, β (D z i (e z i)) ≤ ∑ x : Fin m → T, ∏ i, β (D z i (x i)) := fun z => by
        rw [← Fintype.prod_sum fun i (x : T) => β (D z i x)]
        exact prod_le_prod (fun i _ => (hβ₀ _).le) fun i _ => single_le_sum
          (f := fun x : T => β (D z i x)) (fun x _ => (hβ₀ _).le) (mem_univ ⟨e z i, he z i⟩)
      refine (sum_le_sum fun z _ => h₂ z).trans ?_
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ fun x _ => hβN fun i => x i).trans_eq ?_
      simp [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hρ₀ _)).trans ?_
    rw [← mul_assoc, mul_comm (ρ ^ T.card)]
    exact mul_le_mul_of_nonneg_right (hM₁ T.card) (by positivity)

end Levels

section Gate

variable {A G H : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- The weight of a gate: the odds of the class `g` against the class `0`, cut off at `1`, on the
event `S`. -/
noncomputable def gateOdds (ω : A → ℝ) (d : G →+ A) (g : A) (S : Set A) (a : A) : ℝ :=
  if a ∈ S then min 1 (likelihood ω d (a + g) / likelihood ω d a) else 0

/-- The weight of a gate is not negative. -/
theorem gateOdds_nonneg {ω : A → ℝ} (hω : ∀ a, 0 ≤ ω a) (d : G →+ A) (g : A) (S : Set A) (a : A) :
    0 ≤ gateOdds ω d g S a := by
  rw [gateOdds]
  split_ifs
  exacts [le_min zero_le_one (div_nonneg (likelihood_nonneg hω _) (likelihood_nonneg hω _)), le_rfl]

/-- **A gate is balanced**, also when less is told. -/
theorem sum_mul_gateOdds {ω : A → ℝ} (hω : ∀ a, 0 ≤ ω a) {d : G →+ A} {d' : H →+ A} {g u : A}
    {S : Set A} (hd : ∀ x, ∃ y, d' y = d x) (hu : ∃ y, g = u + d' y) (hg : g + g = 0)
    (hS : ∀ a x, a + d x ∈ S ↔ a ∈ S) (hSg : ∀ a, a + g ∈ S ↔ a ∈ S) (t : A) :
    ∑ y, ω (t + d' y) * gateOdds ω d g S (t + d' y) =
      ∑ y, ω (t + u + d' y) * gateOdds ω d g S (t + u + d' y) := by
  set L := likelihood ω d with hL
  have h₁ : ∀ a, L a * gateOdds ω d g S a = if a ∈ S then min (L a) (L (a + g)) else 0 :=
    fun a => by
      rw [gateOdds, mul_ite, mul_zero]
      refine if_congr Iff.rfl ?_ rfl
      rcases (likelihood_nonneg (d := d) hω a).eq_or_lt with h | h
      · rw [hL, ← h, zero_mul, min_eq_left (likelihood_nonneg hω _)]
      · rw [← hL, mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne']
  have h₂ : ∀ s, (Fintype.card G : ℝ) * ∑ y, ω (s + d' y) * gateOdds ω d g S (s + d' y) =
      ∑ y, L (s + d' y) * gateOdds ω d g S (s + d' y) := fun s => by
    have h₃ : ∀ x, ∑ y, ω (s + d' y + d x) * gateOdds ω d g S (s + d' y) =
        ∑ y, ω (s + d' y) * gateOdds ω d g S (s + d' y) := fun x => by
      obtain ⟨y₀, hy₀⟩ := hd x
      refine Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun y => ?_
      rw [Equiv.coe_addRight, map_add, hy₀, ← add_assoc]
      simp only [gateOdds, hS, add_right_comm _ (d x) g, likelihood_add]
    simp only [hL, likelihood, sum_mul]
    rw [sum_comm, sum_congr rfl fun x _ => h₃ x, sum_const, card_univ, nsmul_eq_mul]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card G : ℝ) ≠ 0) ?_
  rw [h₂, h₂]
  obtain ⟨y₀, hy₀⟩ := hu
  refine Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun y => ?_
  have h₃ : t + u + d' (y + y₀) = t + d' y + g := by rw [hy₀, map_add]; abel
  rw [Equiv.coe_addRight, h₃, h₁, h₁, add_assoc _ g g, hg, add_zero, min_comm]
  exact if_congr (hSg _).symm rfl rfl

/-- The mass of a gate. -/
theorem min_mul_sum_le_sum_mul_gateOdds [Fintype A] {ω : A → ℝ} (hω : ∀ a, 0 ≤ ω a) (d : G →+ A)
    (g : A) (S : Set A) (k : ℝ) :
    min 1 k * ∑ a with a ∈ S ∧ k * likelihood ω d a ≤ likelihood ω d (a + g), ω a ≤
      ∑ a, ω a * gateOdds ω d g S a := by
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h
  · rcases (hω a).eq_or_lt with h₁ | h₁
    · simp [← h₁]
    have h₂ : 0 < likelihood ω d a := h₁.trans_le ((congrArg ω (by simp)).trans_le
      (single_le_sum (f := fun x => ω (a + d x)) (fun x _ => hω _) (mem_univ 0)))
    rw [mul_comm, gateOdds, if_pos h.1]
    exact mul_le_mul_of_nonneg_left (min_le_min_left 1 ((le_div_iff₀ h₂).2 h.2)) h₁.le
  · rw [mul_zero]
    exact mul_nonneg (hω a) (gateOdds_nonneg hω d g S a)

end Gate

/-- **Tuples of gates glue.** The class `u` is to be read off when the spins in `K₀` are told.  At
the gates `z`, which have `m` places, all spins in `K z` are told, and `g z` is the class `u`, up to
spins that are told at the gates only.  The event `T z` does not depend on the spins.  With
probability at least `f` it happens, and the class is undecided all the same.  For the scales and
the constants see `exists_forall_le_sum_noise`. -/
theorem exists_forall_le_sum_noise_of_gate_tuples (m : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q < 1 / 2) {a b c k A C : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hk : 0 < k)
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ κ > 0, ∀ (V E ι : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
      (ends : E → V × V) (K₀ : Set V) (u : E → ZMod 2) (K : ι → Set V) (g : ι → E → ZMod 2)
      (P : ι → E → ℝ) (Q : E → ℝ) (n : ℕ) (D : ι → Fin m → E → Fin (n + 1)) (f : ℝ)
      (T : ι → Set (E → ZMod 2)) (S : ι → (Fin m → Fin (n + 1)) → Set (E → ZMod 2)),
      (∀ z, K₀ ⊆ K z) → (∀ z, ∃ σ, (∀ v ∈ K₀, σ v = 0) ∧ g z = u + cut ends σ) →
      (∀ z e, 0 ≤ P z e) →
      (∀ z e, P z e = 0 ∧ Q e = 0 ∨ P z e ≤ 1 ∧ Q e = 1 / 2 ∨ P z e ≤ p ∧ Q e = q) →
      (∀ (e : Fin m → E) (j : Fin m → Fin (n + 1)), (#{z | ∀ i, D z i (e i) = j i} : ℝ) ≤
        C * ∏ i, b ^ (j i : ℕ)) →
      c * (b ^ n) ^ m ≤ Fintype.card ι → (∀ z j, T z ⊆ S z j) →
      (∀ z j, DependsOn (· ∈ S z j) {e | ∃ i, D z i e < j i}) →
      (∀ z t σ, (∀ v ∈ K z, σ v = 0) → (t + cut ends σ ∈ T z ↔ t ∈ T z)) →
      (∀ z t, t + g z ∈ T z ↔ t ∈ T z) →
      (∀ z j, ∑ t with t ∈ S z j, noise (P z) t ≤ A * f * ∏ i, a ^ (n - j i)) → 0 < f →
      (∀ z, f ≤ ∑ t with t ∈ T z ∧ k * toldWeight ends (P z) (K z) t ≤
        toldWeight ends (P z) (K z) (t + g z), noise (P z) t) →
      κ ≤ ∑ t with κ * toldWeight ends Q K₀ t ≤ toldWeight ends Q K₀ (t + u), noise Q t := by
  have hk₁ : 0 < min 1 k := lt_min one_pos hk
  obtain ⟨κ, hκ, h⟩ := exists_forall_le_sum_noise m hp hpq hq ha hab hc (div_nonneg hA hk₁.le) hC
  refine ⟨κ, hκ, fun V E ι _ _ _ _ _ ends K₀ u K g P Q n D f T S hK hg hP hPQ hN hι hT hSD hTK hTg
    hw hf hfT => ?_⟩
  have hP₁ : ∀ z e, P z e ≤ 1 := fun z e => by
    rcases hPQ z e with h | h | h <;> linarith [h.1]
  have hω := fun z => noise_nonneg (hP z) (hP₁ z)
  refine h E (vanishing K₀) ι ((cut ends).comp (vanishing K₀).subtype) u P Q n D (min 1 k * f)
    (fun z => gateOdds (noise (P z)) ((cut ends).comp (vanishing (K z)).subtype) (g z) (T z))
    (fun z j t => if t ∈ S z j then 1 else 0) hP hPQ hN hι (fun z => gateOdds_nonneg (hω z) _ _ _)
    (fun z j t => ?_) (fun z j t t' ht => if_congr (iff_of_eq (hSD z j ht)) rfl rfl) (fun z j => ?_)
    (mul_pos hk₁ hf) (fun z => (mul_le_mul_of_nonneg_left (hfT z) hk₁.le).trans
      (min_mul_sum_le_sum_mul_gateOdds (hω z) _ _ _ k)) fun z => sum_mul_gateOdds (hω z)
        (fun x => ⟨⟨x, fun v hv => x.2 v (hK z hv)⟩, rfl⟩) ?_
          (funext fun e => CharTwo.add_self_eq_zero _) (fun t x => hTK z t x x.2) (hTg z)
  · rw [gateOdds]
    split_ifs with h₁ h₂
    exacts [min_le_left _ _, absurd (hT z j h₁) h₂, zero_le_one, le_rfl]
  · rw [← mul_assoc, div_mul_cancel₀ _ hk₁.ne']
    simpa only [noiseMean, mul_ite, mul_one, mul_zero, sum_filter] using hw z j
  · obtain ⟨σ, hσ, h₁⟩ := hg z
    exact ⟨⟨σ, hσ⟩, h₁⟩

/-- **The gates of a network glue.** The relative sign of `U₀` and of the other spins in `K₀` is to
be read off.  At the gate `z` all spins in `K z` are told, and `D z e` is the scale of the distance
between the gate and the bond `e`.  The event `S z n` does not depend on the spins.  With
probability at least `f` it happens, and the sign is undecided all the same. -/
theorem exists_forall_le_sum_noise_of_gates {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1 / 2)
    {a b c k A C : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hk : 0 < k) (hA : 0 ≤ A)
    (hC : 0 ≤ C) :
    ∃ κ > 0, ∀ (V E ι : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
      (ends : E → V × V) (K₀ U₀ : Set V) (K U : ι → Set V) (P : ι → E → ℝ) (Q : E → ℝ)
      (D : ι → E → ℕ) (n : ℕ) (f : ℝ) (S : ι → ℕ → Set (E → ZMod 2)),
      (∀ z, K₀ ⊆ K z) → (∀ z, U z ∩ K₀ = U₀) → (∀ z e, 0 ≤ P z e) →
      (∀ z e, P z e = 0 ∧ Q e = 0 ∨ P z e ≤ 1 ∧ Q e = 1 / 2 ∨ P z e ≤ p ∧ Q e = q) →
      (∀ z e, D z e ≤ n) → (∀ e, ∀ j ≤ n, (#{z | D z e = j} : ℝ) ≤ C * b ^ j) →
      c * b ^ n ≤ Fintype.card ι → (∀ z, ∀ j ≤ n, S z n ⊆ S z j) →
      (∀ z, ∀ j ≤ n, DependsOn (· ∈ S z j) {e | D z e < j}) →
      (∀ z t σ, (∀ v ∈ K z, σ v = 0) → (t + cut ends σ ∈ S z n ↔ t ∈ S z n)) →
      (∀ z t, t + border ends (U z) ∈ S z n ↔ t ∈ S z n) →
      (∀ z, ∀ j ≤ n, ∑ t with t ∈ S z j, noise (P z) t ≤ A * f * a ^ (n - j)) → 0 < f →
      (∀ z, f ≤ ∑ t with t ∈ S z n ∧ k * toldWeight ends (P z) (K z) t ≤
        toldWeight ends (P z) (K z) (t + border ends (U z)), noise (P z) t) →
      κ ≤ ∑ t with κ * toldWeight ends Q K₀ t ≤ toldWeight ends Q K₀ (t + border ends U₀),
        noise Q t := by
  obtain ⟨κ, hκ, h⟩ := exists_forall_le_sum_noise_of_gate_tuples 1 hp hpq hq ha hab hc hk hA hC
  refine ⟨κ, hκ, fun V E ι _ _ _ _ _ ends K₀ U₀ K U P Q D n f S hK hU hP hPQ hD hN hι hS hSD hSK hSU
    hw hf hfS => ?_⟩
  refine h V E ι ends K₀ (border ends U₀) K (fun z => border ends (U z)) P Q n
    (fun z _ e => ⟨D z e, Nat.lt_succ_of_le (hD z e)⟩) f (fun z => S z n) (fun z j => S z (j 0)) hK
    (fun z => ?_) hP hPQ (fun e j => ?_) (by rwa [pow_one]) (fun z j => hS z _ (Fin.is_le _))
    (fun z j => ?_) hSK hSU (fun z j => ?_) hf hfS
  · refine ⟨(U z \ K₀).indicator 1, fun v hv => Set.indicator_of_notMem (fun h => h.2 hv) _, ?_⟩
    rw [border, border, ← map_add, ← hU z]
    refine congrArg _ (funext fun v => ?_)
    by_cases h₁ : v ∈ U z <;> by_cases h₂ : v ∈ K₀ <;> simp [h₁, h₂]
  · simpa [Fin.ext_iff] using hN (e 0) (j 0) (Fin.is_le _)
  · simpa [Fin.lt_def] using hSD z (j 0) (Fin.is_le _)
  · simpa using hw z (j 0) (Fin.is_le _)

end ComparisonTheorems.RandomBond
