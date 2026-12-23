/-
Further noise makes an uncertain class uncertain almost surely.
-/
import Canon.Lemmas.FerromagneticPoint.Degradation
import Canon.Lemmas.FerromagneticPoint.ReverseHypercontractivity

/-!
# Further noise makes an uncertain class uncertain almost surely

The observation of a point of `G` cannot tell the class `0` from the class `g` when the likelihood
of `g` is comparable with that of `0`.  If this happens with positive probability, then after some
further independent noise it happens with probability close to `1`, by reverse hypercontractivity.
Hence finitely many classes are uncertain for the same observation.

## Main definitions

* `ComparisonTheorems.RandomBond.likelihood`: the likelihood of an observation.

## Main results

* `ComparisonTheorems.RandomBond.sum_likelihood_lt_le`: the further noise leaves the class `g` certain
  with small probability only.
* `ComparisonTheorems.RandomBond.exists_forall_sum_noise_le`: the same for the bonds of a network, with
  constants that do not depend on the network.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype G]

/-- The likelihood of the observation `t`, when a point of `G` is observed with an error of law
`ω`. -/
def likelihood (ω : A → ℝ) (d : G →+ A) (t : A) : ℝ :=
  ∑ x, ω (t + d x)

/-- The likelihood does not depend on the origin of `G`. -/
theorem likelihood_add (ω : A → ℝ) (d : G →+ A) (t : A) (x : G) :
    likelihood ω d (t + d x) = likelihood ω d t := by
  simp only [likelihood, add_assoc, ← map_add]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => rfl

variable [Fintype A] {ω ω' ρ : A → ℝ} {d : G →+ A}

/-- A mean over the errors, when the function does not see the points of `G`. -/
theorem sum_mul_eq_sum_likelihood (ω : A → ℝ) {f : A → ℝ} (hf : ∀ t x, f (t + d x) = f t) :
    ∑ a, ω a * f a = (∑ t, likelihood ω d t * f t) / Fintype.card G := by
  have h : ∀ x : G, ∑ t, ω (t + d x) * f t = ∑ a, ω a * f a := fun x =>
    Fintype.sum_equiv (Equiv.addRight (d x)) _ _ fun t => by simp [hf]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [likelihood, sum_mul]
  rw [sum_comm, sum_congr rfl fun x _ => h x, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Smoothing.** Suppose that the likelihood of the class `g` is at least `c` times that of the
class `0` with probability at least `η`.  After further noise it is at least `c (δ η) ^ N / 2` times
that of the class `0`, except for a probability of at most `2 δ`. -/
theorem sum_likelihood_lt_le (hω : ∀ a, 0 ≤ ω a) (hω1 : ∑ a, ω a = 1) (hρ : ∀ a, 0 ≤ ρ a)
    (hρ1 : ∑ n, ρ n = 1) (h : ∀ t, ω' t = ∑ n, ρ n * ω (t + n)) {N : ℕ} (hN : N ≠ 0)
    (hR : IsReverseHypercontractive N fun a a' => ω a * ρ (a - a')) {g : A} {c η δ : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hg : η ≤ ∑ a with c * likelihood ω d a ≤ likelihood ω d (a + g), ω a) :
    ∑ a with likelihood ω' d (a + g) < c * (δ * η) ^ N / 2 * likelihood ω' d a, ω' a ≤ 2 * δ := by
  -- the observations with an uncertain class, and their share after the further noise
  set f : A → ℝ := fun a => if c * likelihood ω d a ≤ likelihood ω d (a + g) then 1 else 0 with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a => by simp only [hf]; split_ifs <;> norm_num
  have hfd : ∀ a x, f (a + d x) = f a := fun a x => by
    simp only [hf, likelihood_add, add_right_comm a (d x) g]
  set J : A → ℝ := fun a => ∑ n, ρ n * (ω (a + n) * f (a + n)) with hJ
  set B : A → ℝ := fun a => if J a < (δ * η) ^ N * ω' a then 1 else 0 with hB
  have hB0 : ∀ a, 0 ≤ B a := fun a => by simp only [hB]; split_ifs <;> norm_num
  have hω' : ∀ a, 0 ≤ ω' a := fun a => h a ▸ sum_nonneg fun n _ => mul_nonneg (hρ _) (hω _)
  have hJ0 : ∀ a, 0 ≤ J a := fun a =>
    sum_nonneg fun n _ => mul_nonneg (hρ _) (mul_nonneg (hω _) (hf0 _))
  -- few observations have a small share
  have h1 : ∑ a, ω' a * B a ≤ δ := by
    have h2 : ∀ F : A → A → ℝ, ∑ a, ∑ a', ω a * ρ (a - a') * F a a' =
        ∑ a, ∑ n, ρ n * (ω (a + n) * F (a + n) a) := fun F => by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => ?_
      simp only [Equiv.subRight_apply, add_sub_cancel]
      ring
    have h3 := hR f B hf0 hB0
    simp only [h2] at h3
    rw [← sum_eq_sum_sum hρ1 fun a => ω a * f a] at h3
    have h4 : ∀ a, ∑ n, ρ n * (ω (a + n) * B a) = ω' a * B a := fun a => by
      simp only [h, sum_mul, mul_assoc]
    have h5 : ∀ a, ∑ n, ρ n * (ω (a + n) * (f (a + n) * B a) ^ N) ≤ (δ * η) ^ N * (ω' a * B a) :=
      fun a => by
        by_cases ha : J a < (δ * η) ^ N * ω' a
        · have hBa : B a = 1 := if_pos ha
          have : ∀ b, f b ^ N = f b := fun b => by simp only [hf]; split_ifs <;> simp [hN]
          simpa only [hBa, mul_one, this] using ha.le
        · have hBa : B a = 0 := if_neg ha
          simp [hBa, hN]
    have h6 : ∑ a, ω' a * B a ≤ 1 := by
      rw [← hω1, sum_eq_sum_sum hρ1 ω]
      refine sum_le_sum fun a _ => (h a ▸ mul_le_of_le_one_right (hω' a) ?_)
      simp only [hB]
      split_ifs <;> norm_num
    have h7 : η ≤ ∑ a, ω a * f a := by
      simpa only [hf, mul_ite, mul_one, mul_zero, ← sum_filter] using hg
    simp only [h4] at h3
    have hS : 0 ≤ ∑ a, ω' a * B a := sum_nonneg fun a _ => mul_nonneg (hω' a) (hB0 a)
    have h8 : (η * ∑ a, ω' a * B a) ^ N ≤ (δ * η) ^ N :=
      calc _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hη.le hS) (mul_le_mul_of_nonneg_right h7 hS) N
        _ ≤ _ := h3
        _ ≤ _ := sum_le_sum fun a _ => h5 a
        _ = (δ * η) ^ N * ∑ a, ω' a * B a := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_of_le_one_right (pow_nonneg (mul_nonneg hδ hη.le) _) h6
    have h9 := (pow_le_pow_iff_left₀ (mul_nonneg hη.le hS) (mul_nonneg hδ hη.le) hN).1 h8
    exact le_of_mul_le_mul_left (h9.trans_eq (mul_comm _ _)) hη
  -- elsewhere the class is uncertain
  have h2 : ∀ a, c * ((δ * η) ^ N * (likelihood ω' d a - ∑ x, ω' (a + d x) * B (a + d x))) ≤
      likelihood ω' d (a + g) := fun a => by
    have h3 : likelihood ω' d (a + g) = ∑ n, ρ n * likelihood ω d (a + n + g) := by
      simp only [likelihood, h, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_congr rfl fun x _ => by congr 2; abel
    have h4 : ∑ x, J (a + d x) = ∑ n, ρ n * (likelihood ω d (a + n) * f (a + n)) := by
      simp only [hJ, likelihood, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => sum_congr rfl fun x _ => ?_
      rw [add_right_comm a (d x) n, hfd]
    calc _ ≤ c * ∑ x, J (a + d x) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          rw [likelihood, ← sum_sub_distrib, mul_sum]
          refine sum_le_sum fun x _ => ?_
          by_cases hx : J (a + d x) < (δ * η) ^ N * ω' (a + d x)
          · have hBx : B (a + d x) = 1 := if_pos hx
            simpa [hBx] using hJ0 _
          · have hBx : B (a + d x) = 0 := if_neg hx
            simpa [hBx] using hx
      _ ≤ _ := by
          rw [h3, h4, mul_sum]
          refine sum_le_sum fun n _ => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hρ n)
          simp only [hf]
          split_ifs with hn
          · simpa using hn
          · simpa [likelihood] using sum_nonneg fun x _ => hω _
  -- the exceptions
  have h3 : ∀ t, likelihood ω' d t *
      (if likelihood ω' d (t + g) < c * (δ * η) ^ N / 2 * likelihood ω' d t then 1 else 0) ≤
      2 * ∑ x, ω' (t + d x) * B (t + d x) := fun t => by
    have h4 : 0 ≤ ∑ x, ω' (t + d x) * B (t + d x) :=
      sum_nonneg fun x _ => mul_nonneg (hω' _) (hB0 _)
    split_ifs with ht
    · have h5 := (h2 t).trans_lt ht
      have h6 : 0 ≤ c * (δ * η) ^ N := mul_nonneg hc (pow_nonneg (mul_nonneg hδ hη.le) _)
      nlinarith
    · simpa using h4
  have h4 : ∀ F : A → ℝ, ∑ t, ∑ x : G, F (t + d x) = Fintype.card G * ∑ a, F a := fun F => by
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight (d x)) _ _ fun t => rfl
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  calc _ = ∑ a, ω' a *
        (if likelihood ω' d (a + g) < c * (δ * η) ^ N / 2 * likelihood ω' d a then 1 else 0) := by
        simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    _ ≤ (2 * (Fintype.card G * ∑ a, ω' a * B a)) / Fintype.card G := by
        rw [sum_mul_eq_sum_likelihood (d := d) ω' fun t x => by
          simp only [likelihood_add, add_right_comm t (d x) g], ← h4, mul_sum]
        exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => h3 t) hG.le
    _ = 2 * ∑ a, ω' a * B a := by field_simp
    _ ≤ _ := by linarith

section Noise

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The errors on the bonds before and after further noise are reverse hypercontractive, with an
exponent that does not depend on the number of bonds, if every bond is known for certain before and
after, or erased by the further noise, or both rounds of noise have a rate of at least `m`. -/
theorem isReverseHypercontractive_noise {m : ℝ} (hm : 0 < m) {k : ℕ} (hk : 8 ≤ k * (m * m) ^ 3)
    {p r : E → ℝ} (h : ∀ e, p e = 0 ∧ r e = 0 ∨ (0 ≤ p e ∧ p e ≤ 1) ∧ r e = 1 / 2 ∨
      (m ≤ p e ∧ p e ≤ 1 - m) ∧ m ≤ r e ∧ r e ≤ 1 - m) :
    IsReverseHypercontractive (2 * k) fun a a' => noise p a * noise r (a - a') := by
  have hp : ∀ e, (0 ≤ p e ∧ p e ≤ 1) ∧ 0 ≤ r e ∧ r e ≤ 1 := fun e => by
    rcases h e with h | h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
  have key := IsReverseHypercontractive.pi (N := 2 * k) (α := ZMod 2) (β := ZMod 2)
    (w := fun e a a' => (if a = 0 then 1 - p e else p e) * if a - a' = 0 then 1 - r e else r e)
    (fun e a a' => mul_nonneg (by split_ifs <;> linarith [(hp e).1])
      (by split_ifs <;> linarith [(hp e).2])) fun e => ?_
  · simpa only [prod_mul_distrib, noise, Pi.sub_apply] using key
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h e with ⟨h₀, h₁⟩ | ⟨-, h₁⟩ | ⟨h₀, h₁⟩
  · -- the bond is known
    have := isReverseHypercontractive_mul (2 * k) (μ := fun a : ZMod 2 => if a = 0 then 1 else 0)
      (ν := fun a : ZMod 2 => if a = 0 then 1 else 0) (fun a => by split_ifs <;> norm_num)
      (fun a => by split_ifs <;> norm_num) (by simp) (by simp)
    refine (congrArg _ (funext fun a => funext fun a' => ?_)).mp this
    rcases h01 a with rfl | rfl <;> rcases h01 a' with rfl | rfl <;> simp [h₀, h₁]
  · -- the bond is erased
    have := isReverseHypercontractive_mul (2 * k)
      (μ := fun a : ZMod 2 => if a = 0 then 1 - p e else p e) (ν := fun a : ZMod 2 => 1 / 2)
      (fun a => by split_ifs <;> linarith [(hp e).1]) (fun a => by norm_num)
      (by simp [sum_zmod_two]) (by simp)
    refine (congrArg _ (funext fun a => funext fun a' => ?_)).mp this
    norm_num [h₁]
  · -- the bond is noisy
    refine isReverseHypercontractive_of_le (mul_pos hm hm)
      (fun a a' => mul_le_mul ?_ ?_ hm.le ?_) ?_ hk
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · simp only [sum_zmod_two]
      norm_num
      ring

/-- **Smoothing of a network.** Let the noise grow from `p` to `q`, on networks of any size, whose
bonds may also be known for certain or erased.  If the class `g` is uncertain with positive
probability before, then it is uncertain almost surely after. -/
theorem exists_forall_sum_noise_le {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    {c η δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ (E : Type*) [Fintype E] [DecidableEq E] (G : Type*) [AddCommGroup G] [Fintype G]
      (d : G →+ (E → ZMod 2)) (P Q : E → ℝ) (g : E → ZMod 2),
      (∀ e, P e = 0 ∧ Q e = 0 ∨ (0 ≤ P e ∧ P e ≤ 1) ∧ Q e = 1 / 2 ∨ P e = p ∧ Q e = q) →
      η ≤ ∑ a with c * likelihood (noise P) d a ≤ likelihood (noise P) d (a + g), noise P a →
      ∑ a with likelihood (noise Q) d (a + g) < κ * likelihood (noise Q) d a, noise Q a ≤ δ := by
  have h2 : 0 < 1 - 2 * p := by linarith
  set r := (q - p) / (1 - 2 * p) with hr
  have hr0 : 0 < r := div_pos (by linarith) h2
  have hr1 : r < 1 / 2 := (div_lt_iff₀ h2).2 (by linarith)
  have hrq : q = p * (1 - r) + (1 - p) * r := by
    linear_combination -div_mul_cancel₀ (q - p) h2.ne'
  set m := min p r with hm
  have hm0 : 0 < m := lt_min hp hr0
  obtain ⟨k, hk⟩ := exists_nat_ge (8 / (m * m) ^ 3)
  rw [div_le_iff₀ (by positivity)] at hk
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  refine ⟨c * (δ / 2 * η) ^ (2 * k) / 2, by positivity, fun E _ _ G _ _ d P Q g h hg => ?_⟩
  have hR : ∀ e, ∃ R, (P e = 0 ∧ R = 0 ∨ (0 ≤ P e ∧ P e ≤ 1) ∧ R = 1 / 2 ∨
      (m ≤ P e ∧ P e ≤ 1 - m) ∧ m ≤ R ∧ R ≤ 1 - m) ∧ Q e = P e * (1 - R) + (1 - P e) * R :=
    fun e => by
      rcases h e with h | h | h
      · exact ⟨0, .inl ⟨h.1, rfl⟩, by rw [h.1, h.2]; ring⟩
      · exact ⟨1 / 2, .inr (.inl ⟨h.1, rfl⟩), by rw [h.2]; ring⟩
      · have h3 := min_le_left p r
        have h4 := min_le_right p r
        exact ⟨r, .inr (.inr (by rw [h.1]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)),
          by rw [h.1, h.2, hrq]⟩
  choose R hR hQ using hR
  have hPR : ∀ e, (0 ≤ P e ∧ P e ≤ 1) ∧ 0 ≤ R e ∧ R e ≤ 1 := fun e => by
    rcases hR e with h | h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
  have := sum_likelihood_lt_le (d := d) (noise_nonneg (fun e => (hPR e).1.1) fun e => (hPR e).1.2)
    (sum_noise P) (noise_nonneg (fun e => (hPR e).2.1) fun e => (hPR e).2.2) (sum_noise R)
    (noise_eq_sum hQ) (mul_ne_zero two_ne_zero hk0) (isReverseHypercontractive_noise hm0 hk hR)
    hc.le hη (half_pos hδ).le hg
  linarith

end Noise

end ComparisonTheorems.RandomBond
