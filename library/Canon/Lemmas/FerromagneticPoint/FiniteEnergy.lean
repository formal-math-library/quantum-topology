/-
One bond more, a bounded factor more knowledge.
-/
import Canon.Lemmas.FerromagneticPoint.Degradation

/-!
# One bond more, a bounded factor more knowledge

When one bond is told for certain, the mean square of the posterior mean of a relative sign grows at
most by a factor that depends on the noise near this bond only.

## Main results

* `ComparisonTheorems.RandomBond.pairMean_mul_self_le_mul`: one bit of the observation is told without
  error.
* `ComparisonTheorems.RandomBond.one_sub_signError_update_le`: one bond of a network is told.
-/

open Finset

namespace ComparisonTheorems.RandomBond

/-- Two numerators and denominators before and after a mixture. -/
theorem sq_div_add_sq_div_le {a b x y p r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp₀ : 0 ≤ p)
    (hp₁ : p < 1 / 2) (hr : 0 < r) (hxy : r * x ≤ y) (hyx : r * y ≤ x) :
    a ^ 2 / x + b ^ 2 / y ≤ (1 + r) / (r * (1 - 2 * p) ^ 2) *
      (((1 - p) * a + p * b) ^ 2 / ((1 - p) * x + p * y) +
        ((1 - p) * b + p * a) ^ 2 / ((1 - p) * y + p * x)) := by
  rcases hx.eq_or_lt with rfl | hx
  · have : y = 0 := le_antisymm (by nlinarith) hy
    simp [this]
  have hy : 0 < y := (mul_pos hr hx).trans_le hxy
  have hθ : 0 < 1 - 2 * p := by linarith
  have h1 : a ^ 2 / x ≤ (1 + r) / r * (a ^ 2 / (x + y)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hx (by positivity)]
    nlinarith [sq_nonneg a]
  have h2 : b ^ 2 / y ≤ (1 + r) / r * (b ^ 2 / (x + y)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hy (by positivity)]
    nlinarith [sq_nonneg b]
  have h3 : ((1 - p) * a + p * b) ^ 2 / (x + y) ≤
      ((1 - p) * a + p * b) ^ 2 / ((1 - p) * x + p * y) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (by nlinarith)
  have h4 : ((1 - p) * b + p * a) ^ 2 / (x + y) ≤
      ((1 - p) * b + p * a) ^ 2 / ((1 - p) * y + p * x) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (by nlinarith)
  have h5 : (a ^ 2 + b ^ 2) / (x + y) ≤ 1 / (1 - 2 * p) ^ 2 *
      (((1 - p) * a + p * b) ^ 2 / (x + y) + ((1 - p) * b + p * a) ^ 2 / (x + y)) := by
    rw [← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hp₀ (by linarith : 0 ≤ 1 - p)) (sq_nonneg (a + b))]
  calc a ^ 2 / x + b ^ 2 / y ≤ (1 + r) / r * ((a ^ 2 + b ^ 2) / (x + y)) := by
        rw [add_div (a ^ 2), mul_add]
        exact add_le_add h1 h2
    _ ≤ (1 + r) / r * (1 / (1 - 2 * p) ^ 2 * (((1 - p) * a + p * b) ^ 2 / ((1 - p) * x + p * y) +
        ((1 - p) * b + p * a) ^ 2 / ((1 - p) * y + p * x))) := by
        gcongr
        exact h5.trans (by gcongr)
    _ = _ := by rw [← mul_assoc, div_mul_div_comm, mul_one]

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]
  {ω ω' : A → ℝ} {d : G →+ A}

/-- The mean square of a posterior mean is not negative. -/
theorem pairMean_mul_self_nonneg (hω : ∀ a, 0 ≤ ω a) (f : G → ℝ) :
    0 ≤ pairMean ω d fun x s => f x * f s := by
  refine div_nonneg (sum_nonneg fun t _ => div_nonneg ?_ (sum_nonneg fun x _ => hω _))
    (Nat.cast_nonneg _)
  refine (mul_self_nonneg (∑ x, ω (t + d x) * f x)).trans_eq ?_
  rw [sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring

/-- **Finite energy.** An observation is degraded in one bit: with probability `p` it is shifted by
`δ`.  The mean square of the posterior mean of `f` loses a bounded factor at most, if the shift is
not much less likely than its absence, up to a change of the truth. -/
theorem pairMean_mul_self_le_mul (hω' : ∀ a, 0 ≤ ω' a) {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1 / 2)
    (hr : 0 < r) {δ : A} (hδ : δ + δ = 0) (h : ∀ a, ω a = (1 - p) * ω' a + p * ω' (a + δ))
    (y : G) (hy : ∀ a, r * ω' a ≤ ω' (a + (δ + d y))) (f : G → ℝ) :
    pairMean ω' d (fun x s => f x * f s) ≤
      (1 + r) / (r * (1 - 2 * p) ^ 2) * pairMean ω d fun x s => f x * f s := by
  have hsq : ∀ (η : A → ℝ) t, ∑ x, ∑ s, η (t + d x) * η (t + d s) * (f x * f s) =
      (∑ x, η (t + d x) * f x) ^ 2 := fun η t => by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
  have hpair : ∀ F : A → ℝ, 2 * ∑ t, F t = ∑ t, (F t + F (t + δ)) := fun F => by
    rw [sum_add_distrib, two_mul]
    congr 1
    exact (Equiv.sum_comp (Equiv.addRight δ) F).symm
  have hlin : ∀ (g : G → ℝ) t, ∑ x, ω (t + d x) * g x =
      (1 - p) * ∑ x, ω' (t + d x) * g x + p * ∑ x, ω' (t + δ + d x) * g x := fun g t => by
    simp only [h, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [add_right_comm t δ]; ring
  have hlin' : ∀ (g : G → ℝ) t, ∑ x, ω (t + δ + d x) * g x =
      (1 - p) * ∑ x, ω' (t + δ + d x) * g x + p * ∑ x, ω' (t + d x) * g x := fun g t => by
    rw [hlin, add_assoc t, hδ, add_zero]
  have hZ : ∀ t, r * ∑ x, ω' (t + d x) ≤ ∑ x, ω' (t + δ + d x) := fun t => by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight y) fun x => ω' (t + δ + d x)]
    refine sum_le_sum fun x _ => (hy _).trans_eq ?_
    rw [Equiv.coe_addRight, map_add, add_add_add_comm]
  have hZ' : ∀ t, r * ∑ x, ω' (t + δ + d x) ≤ ∑ x, ω' (t + d x) := fun t => by
    simpa only [add_assoc t δ δ, hδ, add_zero] using hZ (t + δ)
  simp only [pairMean, hsq]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (Nat.cast_pos.2 Fintype.card_pos),
    ← mul_le_mul_iff_right₀ two_pos, mul_left_comm, hpair, hpair, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have h1 := hlin (fun _ => 1) t
  have h1' := hlin' (fun _ => 1) t
  simp only [mul_one] at h1 h1'
  rw [hlin, hlin', h1, h1']
  exact sq_div_add_sq_div_le (sum_nonneg fun x _ => hω' _) (sum_nonneg fun x _ => hω' _) hp₀ hp₁ hr
    (hZ t) (hZ' t)

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The noise of a network is that of the network with one bond told, and an error of this bond. -/
theorem noise_eq_update (p : E → ℝ) (e₀ : E) (c : E → ZMod 2) :
    noise p c = (1 - p e₀) * noise (Function.update p e₀ 0) c +
      p e₀ * noise (Function.update p e₀ 0) (c + Pi.single e₀ 1) := by
  simp only [noise, ← mul_prod_erase univ _ (mem_univ e₀)]
  have h : ∀ c' : E → ZMod 2, (∀ e, e ≠ e₀ → c' e = c e) → ∏ e ∈ univ.erase e₀,
      (if c' e = 0 then 1 - Function.update p e₀ 0 e else Function.update p e₀ 0 e) =
        ∏ e ∈ univ.erase e₀, if c e = 0 then 1 - p e else p e := fun c' h' =>
    prod_congr rfl fun e he => by
      rw [Function.update_of_ne (ne_of_mem_erase he), h' e (ne_of_mem_erase he)]
  rw [h c fun _ _ => rfl, h (c + Pi.single e₀ 1) fun e he => by simp [he]]
  have h' : c e₀ = 0 ∨ c e₀ = 1 := by generalize c e₀ = x; revert x; decide
  rcases h' with h' | h' <;> simp [h', CharTwo.add_self_eq_zero]

/-- **Finite energy.** When the bond `e₀` is told, the mean square of a relative sign grows by a
bounded factor at most: the ends of `e₀` can be turned against each other by a configuration `χ`
that has `m` noisy bonds in its cut. -/
theorem one_sub_signError_update_le (ends : E → V × V) {p : E → ℝ} (h₀ : ∀ e, 0 ≤ p e)
    (h₁ : ∀ e, p e ≤ 1 / 2) {q : ℝ} (hq : 0 < q) {e₀ : E} (he₀ : p e₀ ≤ 1 / 2 - q)
    (χ : V → ZMod 2) (hχ : cut ends χ e₀ ≠ 0) (h : ∀ e, cut ends χ e ≠ 0 → q ≤ p e) {m : ℕ}
    (hm : #{e | cut ends χ e ≠ 0} ≤ m) (u v : V) :
    1 - 2 * signError ends (Function.update p e₀ 0) u v ≤
      (q⁻¹) ^ (m + 2) * (1 - 2 * signError ends p u v) := by
  have hq1 : q ≤ 1 := by linarith [h₀ e₀]
  have hr : 0 < q ^ m := pow_pos hq m
  have hp' : ∀ e, 0 ≤ Function.update p e₀ 0 e ∧ Function.update p e₀ 0 e ≤ 1 / 2 := fun e => by
    rcases eq_or_ne e e₀ with rfl | he
    · norm_num
    · rw [Function.update_of_ne he]
      exact ⟨h₀ e, h₁ e⟩
  have key := pairMean_mul_self_le_mul (d := cut ends) (ω := noise p)
    (noise_nonneg (fun e => (hp' e).1) fun e => (hp' e).2.trans (by norm_num)) (h₀ e₀)
    (by linarith) hr (δ := Pi.single e₀ 1) (funext fun e => CharTwo.add_self_eq_zero _)
    (noise_eq_update p e₀) χ (fun c => ?_) fun x => if x u = x v then 1 else -1
  · rw [pairMean_sign, pairMean_sign] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have hθ : 2 * q ≤ 1 - 2 * p e₀ := by linarith
      have hθ' : 0 < 1 - 2 * p e₀ := by linarith
      rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
      have h4 : (2 * q) ^ 2 ≤ (1 - 2 * p e₀) ^ 2 := pow_le_pow_left₀ (by positivity) hθ 2
      have h5 : q ^ m ≤ 1 := pow_le_one₀ hq.le hq1
      nlinarith [mul_le_mul_of_nonneg_left h4 hr.le, mul_le_mul_of_nonneg_right h5
        (mul_pos hr (pow_pos hq 2)).le]
    · rw [← pairMean_sign]
      exact pairMean_mul_self_nonneg
        (noise_nonneg h₀ fun e => (h₁ e).trans (by norm_num)) _
  · have h1 : q ^ m ≤ ∏ e, if cut ends χ e ≠ 0 then q else 1 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact pow_le_pow_of_le_one hq.le hq1 hm
    refine (mul_le_mul_of_nonneg_right h1 (noise_nonneg (fun e => (hp' e).1)
      (fun e => (hp' e).2.trans (by norm_num)) c)).trans ?_
    simp only [noise, ← prod_mul_distrib]
    refine prod_le_prod (fun e _ => ?_) fun e _ => ?_
    · have := hp' e
      split_ifs <;> nlinarith
    · have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases eq_or_ne e e₀ with rfl | he
      · rcases hc (cut ends χ e) with h' | h'
        · exact absurd h' hχ
        rcases hc (c e) with h'' | h'' <;> simp [h', h'', hq1, CharTwo.add_self_eq_zero]
      · have h2 := hp' e
        rw [Function.update_of_ne he] at h2 ⊢
        rcases hc (cut ends χ e) with h' | h'
        · simp [h', he]
        have h3 := h e (by simp [h'])
        rcases hc (c e) with h'' | h'' <;>
          simp [h', h'', he, CharTwo.add_self_eq_zero] <;> nlinarith

end Network

end ComparisonTheorems.RandomBond
