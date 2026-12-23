/-
Reverse hypercontractivity on a finite product.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reverse hypercontractivity on a finite product

Two functions of independent pairs of variables cannot live on disjoint sets, unless some of the
pairs are rigid: if every pair takes each of its values with probability at least `m`, then
`E (f (X) g (Y)) ≥ (E (f (X)) E (g (Y))) ^ N` for all functions with values in `[0, 1]`, where `N`
depends on `m` only and not on the number of pairs.

## Main definitions

* `ComparisonTheorems.RandomBond.IsReverseHypercontractive`: the inequality for one pair.

## Main results

* `ComparisonTheorems.RandomBond.isReverseHypercontractive_of_le`: it holds for a pair without small
  probabilities.
* `ComparisonTheorems.RandomBond.isReverseHypercontractive_mul`: it holds for an independent pair.
* `ComparisonTheorems.RandomBond.IsReverseHypercontractive.pi`: it passes to products.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The joint law `w` of a pair `(X, Y)` is **reverse hypercontractive** with the exponent `N`: for
all functions `f` and `g` that are not negative, `(E (f (X)) E (g (Y))) ^ N` is at most the mean of
`(f (X) g (Y)) ^ N`. -/
def IsReverseHypercontractive (N : ℕ) (w : α → β → ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), (∀ a, 0 ≤ f a) → (∀ b, 0 ≤ g b) →
    ((∑ a, ∑ b, w a b * f a) * ∑ a, ∑ b, w a b * g b) ^ N ≤ ∑ a, ∑ b, w a b * (f a * g b) ^ N

/-- An even power lies above its tangent at `1`, and the square of the deviation of the root fits in
between. -/
theorem one_add_add_sq_le_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + 2 * k * (x - 1) + (x ^ k - 1) ^ 2 ≤ x ^ (2 * k) := by
  have := one_add_mul_le_pow (a := x - 1) (by linarith) k
  rw [add_sub_cancel] at this
  rw [mul_comm 2 k, pow_mul]
  nlinarith

/-- The main step for one pair of means `1`, when the largest deviation from `1` is found at
`a₀`. -/
theorem one_le_sum_pow {w : α → β → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ a b, m ≤ w a b)
    (h1 : ∑ a, ∑ b, w a b = 1) {k : ℕ} (hk : 8 ≤ k * m ^ 3) {u : α → ℝ} {v : β → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hu1 : ∑ a, ∑ b, w a b * u a = 1)
    (hv1 : ∑ a, ∑ b, w a b * v b = 1) {a₀ : α} (ha : ∀ a, |u a - 1| ≤ |u a₀ - 1|)
    (hb : ∀ b, |v b - 1| ≤ |u a₀ - 1|) :
    1 ≤ ∑ a, ∑ b, w a b * (u a * v b) ^ (2 * k) := by
  simp only [← Fintype.sum_prod_type'] at h1 hu1 hv1 ⊢
  have hw0 : ∀ z : α × β, 0 ≤ w z.1 z.2 := fun z => hm.le.trans (hw _ _)
  set D := |u a₀ - 1| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  -- some values of `v` lie on either side of `1`
  have hlow : ∃ b, v b ≤ 1 := by
    by_contra! h
    obtain ⟨z, -, hz⟩ := exists_le_of_sum_le (s := (univ : Finset (α × β)))
      (f := fun z => w z.1 z.2 * v z.2) (g := fun z => w z.1 z.2) (by
        by_contra! h'
        simp [h'] at h1) (by rw [hv1, h1])
    nlinarith [h z.2, hw z.1 z.2]
  have hhigh : ∃ b, 1 ≤ v b := by
    by_contra! h
    obtain ⟨z, -, hz⟩ := exists_le_of_sum_le (s := (univ : Finset (α × β)))
      (f := fun z => w z.1 z.2) (g := fun z => w z.1 z.2 * v z.2) (by
        by_contra! h'
        simp [h'] at h1) (by rw [hv1, h1])
    nlinarith [h z.2, hw z.1 z.2]
  have hm1 : m ≤ 1 := by
    obtain ⟨b, -⟩ := hlow
    exact (hw a₀ b).trans (h1 ▸ single_le_sum (fun z _ => hw0 z) (mem_univ (a₀, b)))
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hkm : 8 ≤ k * m := hk.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg m]) hk0)
  -- what is gained at one place
  have key : ∀ γ b, 0 ≤ γ → 1 + 2 * k * (u a₀ * v b - 1) + γ ≤ (u a₀ * v b) ^ (2 * k) →
      1 - 2 * k * D ^ 2 + m * γ ≤ ∑ z : α × β, w z.1 z.2 * (u z.1 * v z.2) ^ (2 * k) := by
    intro γ b hγ hb'
    have h2 : m * γ ≤ ∑ z : α × β, w z.1 z.2 *
        ((u z.1 * v z.2) ^ (2 * k) - (1 + 2 * k * (u z.1 * v z.2 - 1))) := by
      refine le_trans ?_ (single_le_sum (fun z _ => mul_nonneg (hw0 z) ?_) (mem_univ (a₀, b)))
      · exact mul_le_mul (hw _ _) (by linarith) hγ (hw0 (a₀, b))
      · nlinarith [one_add_add_sq_le_pow (mul_nonneg (hu z.1) (hv z.2)) k,
          sq_nonneg ((u z.1 * v z.2) ^ k - 1)]
    have h3 : -D ^ 2 ≤ ∑ z : α × β, w z.1 z.2 * ((u z.1 - 1) * (v z.2 - 1)) := by
      have h4 : ∑ z : α × β, w z.1 z.2 * -D ^ 2 = -D ^ 2 := by rw [← sum_mul, h1, one_mul]
      refine h4.symm.trans_le (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw0 z))
      have := abs_mul (u z.1 - 1) (v z.2 - 1) ▸ neg_abs_le ((u z.1 - 1) * (v z.2 - 1))
      nlinarith [mul_le_mul (ha z.1) (hb z.2) (abs_nonneg _) hD0]
    have h4 : ∑ z : α × β, w z.1 z.2 * (u z.1 * v z.2) ^ (2 * k) =
        ∑ z : α × β, w z.1 z.2 *
          ((u z.1 * v z.2) ^ (2 * k) - (1 + 2 * k * (u z.1 * v z.2 - 1))) +
        2 * k * ∑ z : α × β, w z.1 z.2 * ((u z.1 - 1) * (v z.2 - 1)) +
        (1 - 4 * k) * ∑ z : α × β, w z.1 z.2 + 2 * k * ∑ z : α × β, w z.1 z.2 * u z.1 +
        2 * k * ∑ z : α × β, w z.1 z.2 * v z.2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [h4, h1, hu1, hv1]
    nlinarith
  rcases le_total 1 (u a₀) with h | h
  · obtain ⟨b, hb'⟩ := hhigh
    have hDu : D = u a₀ - 1 := abs_of_nonneg (by linarith)
    have h2 : 1 + D ≤ u a₀ * v b := by nlinarith
    have h3 := one_add_mul_le_pow (a := u a₀ * v b - 1) (by linarith) k
    rw [add_sub_cancel] at h3
    have h4 : k * D ≤ (u a₀ * v b) ^ k - 1 := by nlinarith
    refine le_trans ?_ (key ((k * D) ^ 2) b (sq_nonneg _) ?_)
    · nlinarith [mul_nonneg (mul_nonneg hk0 (sq_nonneg D)) (sub_nonneg.2 hkm)]
    · nlinarith [one_add_add_sq_le_pow (mul_nonneg (hu a₀) (hv b)) k, mul_nonneg hk0 hD0]
  have hDu : D = 1 - u a₀ := by rw [hD, abs_of_nonpos (by linarith)]; ring
  have hD1 : D ≤ 1 := by linarith [hu a₀]
  obtain ⟨b, hb'⟩ := hlow
  have h2 : u a₀ * v b ≤ 1 - D := by nlinarith [hu a₀]
  have h20 := mul_nonneg (hu a₀) (hv b)
  rcases le_total (k * D) 1 with h3 | h3
  · -- a small deviation
    have h4 : (u a₀ * v b) ^ k * (1 + k * D) ≤ 1 := by
      calc _ ≤ (1 - D) ^ k * (1 + D) ^ k := by
            gcongr
            exact one_add_mul_le_pow (by linarith) k
        _ = (1 - D ^ 2) ^ k := by rw [← mul_pow]; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    have h5 : k * D / 2 ≤ 1 - (u a₀ * v b) ^ k := by
      have := pow_nonneg h20 k
      nlinarith [mul_nonneg hk0 hD0]
    refine le_trans ?_ (key ((k * D / 2) ^ 2) b (sq_nonneg _) ?_)
    · nlinarith [mul_nonneg (mul_nonneg hk0 (sq_nonneg D)) (sub_nonneg.2 hkm)]
    · nlinarith [one_add_add_sq_le_pow h20 k, mul_nonneg hk0 hD0]
  rcases le_total D (m / 2) with h4 | h4
  · -- a middling deviation
    refine le_trans ?_ (key (k * D) b (mul_nonneg hk0 hD0) ?_)
    · nlinarith [mul_nonneg hk0 hD0]
    · nlinarith [pow_nonneg h20 (2 * k)]
  -- a large deviation
  obtain ⟨a, ha'⟩ : ∃ a, 1 + m * D ≤ u a := by
    by_contra! h'
    have h5 : ∑ z : α × β, w z.1 z.2 * (1 + m * D - u z.1) = m * D := by
      calc _ = (1 + m * D) * (∑ z : α × β, w z.1 z.2) - ∑ z : α × β, w z.1 z.2 * u z.1 := by
            rw [mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun z _ => by ring
        _ = m * D := by rw [h1, hu1]; ring
    have h6 := single_le_sum (f := fun z : α × β => w z.1 z.2 * (1 + m * D - u z.1))
      (fun z _ => mul_nonneg (hw0 z) (by linarith [h' z.1])) (mem_univ (a₀, b))
    simp only [h5] at h6
    nlinarith [hw a₀ b, mul_pos hm (by linarith : 0 < D)]
  obtain ⟨b', hb''⟩ := hhigh
  have h5 : 1 + m * D ≤ u a * v b' := by nlinarith [hu a]
  have h6 := one_add_mul_le_pow (a := u a * v b' - 1) (by nlinarith) (2 * k)
  rw [add_sub_cancel] at h6
  push_cast at h6
  refine le_trans ?_ (single_le_sum (f := fun z : α × β => w z.1 z.2 * (u z.1 * v z.2) ^ (2 * k))
    (fun z _ => mul_nonneg (hw0 z) (pow_nonneg (mul_nonneg (hu _) (hv _)) _)) (mem_univ (a, b')))
  have h7 : k * m ^ 2 ≤ (u a * v b') ^ (2 * k) := by nlinarith [mul_nonneg hk0 hm.le]
  calc 1 ≤ m * (k * m ^ 2) := by nlinarith
    _ ≤ _ := mul_le_mul (hw _ _) h7 (by positivity) (hw0 (a, b'))

/-- **One pair.** A pair that takes each of its values with probability at least `m` is reverse
hypercontractive, with an exponent that depends on `m` only. -/
theorem isReverseHypercontractive_of_le {w : α → β → ℝ} {m : ℝ} (hm : 0 < m)
    (hw : ∀ a b, m ≤ w a b) (h1 : ∑ a, ∑ b, w a b = 1) {k : ℕ} (hk : 8 ≤ k * m ^ 3) :
    IsReverseHypercontractive (2 * k) w := by
  intro f g hf hg
  have hk0 : 2 * k ≠ 0 := by
    rintro h
    rw [show k = 0 by omega] at hk
    norm_num at hk
  have hf' : 0 ≤ ∑ a, ∑ b, w a b * f a :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hm.le.trans (hw a b)) (hf a)
  have hg' : 0 ≤ ∑ a, ∑ b, w a b * g b :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hm.le.trans (hw a b)) (hg b)
  have hfg : 0 ≤ ∑ a, ∑ b, w a b * (f a * g b) ^ (2 * k) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (hm.le.trans (hw a b)) (pow_nonneg (mul_nonneg (hf a) (hg b)) _)
  rcases hf'.eq_or_lt with hA | hA
  · rwa [← hA, zero_mul, zero_pow hk0]
  rcases hg'.eq_or_lt with hB | hB
  · rwa [← hB, mul_zero, zero_pow hk0]
  set A := ∑ a, ∑ b, w a b * f a
  set B := ∑ a, ∑ b, w a b * g b
  have : Nonempty α := not_isEmpty_iff.1 fun _ => by simp at h1
  have : Nonempty β := not_isEmpty_iff.1 fun _ => by simp at h1
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => |f a / A - 1|
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => |g b / B - 1|
  have hu1 : ∑ a, ∑ b, w a b * (f a / A) = 1 := by
    simp only [← mul_div_assoc, ← sum_div]
    exact div_self hA.ne'
  have hv1 : ∑ a, ∑ b, w a b * (g b / B) = 1 := by
    simp only [← mul_div_assoc, ← sum_div]
    exact div_self hB.ne'
  have key : 1 ≤ ∑ a, ∑ b, w a b * (f a / A * (g b / B)) ^ (2 * k) := by
    rcases le_total |g b / B - 1| |f a / A - 1| with h | h
    · exact one_le_sum_pow hm hw h1 hk (fun a => div_nonneg (hf a) hf')
        (fun b => div_nonneg (hg b) hg') hu1 hv1 ha fun b' => (hb b').trans h
    · rw [sum_comm] at h1 hu1 hv1 ⊢
      simpa only [mul_comm (g _ / B)] using one_le_sum_pow hm (fun b a => hw a b) h1 hk
        (fun b => div_nonneg (hg b) hg') (fun a => div_nonneg (hf a) hf') hv1 hu1 hb
        fun a' => (ha a').trans h
  have h2 : ∀ a b, w a b * (f a / A * (g b / B)) ^ (2 * k) =
      w a b * (f a * g b) ^ (2 * k) / (A * B) ^ (2 * k) := fun a b => by
    rw [div_mul_div_comm, div_pow, mul_div_assoc]
  simp only [h2, ← sum_div] at key
  exact (one_le_div (pow_pos (mul_pos hA hB) _)).1 key

/-- **An independent pair** is reverse hypercontractive with every exponent. -/
theorem isReverseHypercontractive_mul (N : ℕ) {μ : α → ℝ} {ν : β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hν : ∀ b, 0 ≤ ν b) (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ b, ν b = 1) :
    IsReverseHypercontractive N fun a b => μ a * ν b := by
  intro f g hf hg
  have h1 : ∑ a, ∑ b, μ a * ν b * f a = ∑ a, μ a * f a := sum_congr rfl fun a _ => by
    rw [← one_mul (μ a * f a), ← hν1, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, μ a * ν b * g b = ∑ b, ν b * g b := by
    rw [← one_mul (∑ b, ν b * g b), ← hμ1, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h3 : ∑ a, ∑ b, μ a * ν b * (f a * g b) ^ N = (∑ a, μ a * f a ^ N) * ∑ b, ν b * g b ^ N := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h1, h2, h3, mul_pow]
  exact mul_le_mul (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun a _ => hμ a) hμ1
    (fun a _ => hf a) N) (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun b _ => hν b) hν1
    (fun b _ => hg b) N) (pow_nonneg (sum_nonneg fun b _ => mul_nonneg (hν b) (hg b)) _)
    (sum_nonneg fun a _ => mul_nonneg (hμ a) (pow_nonneg (hf a) _))

/-- Reverse hypercontractivity passes to pairs of pairs. -/
theorem IsReverseHypercontractive.prod {α' β' : Type*} [Fintype α'] [Fintype β'] {N : ℕ}
    {w : α → β → ℝ} {w' : α' → β' → ℝ} (hw : ∀ a b, 0 ≤ w a b) (hw' : ∀ a b, 0 ≤ w' a b)
    (h : IsReverseHypercontractive N w) (h' : IsReverseHypercontractive N w') :
    IsReverseHypercontractive N fun (a : α × α') (b : β × β') => w a.1 b.1 * w' a.2 b.2 := by
  intro f g hf hg
  have hsum : ∀ F : α × α' → β × β' → ℝ, ∑ a, ∑ b, w a.1 b.1 * w' a.2 b.2 * F a b =
      ∑ a, ∑ b, w a b * ∑ a', ∑ b', w' a' b' * F (a, a') (b, b') := fun F => by
    simp only [Fintype.sum_prod_type, mul_sum, ← mul_assoc]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
  rw [hsum fun a _ => f a, hsum fun _ b => g b, hsum fun a b => (f a * g b) ^ N]
  refine (h (fun a => ∑ a', ∑ b', w' a' b' * f (a, a')) (fun b => ∑ a', ∑ b', w' a' b' * g (b, b'))
    (fun a => ?_) fun b => ?_).trans ?_
  · exact sum_nonneg fun a' _ => sum_nonneg fun b' _ => mul_nonneg (hw' _ _) (hf _)
  · exact sum_nonneg fun a' _ => sum_nonneg fun b' _ => mul_nonneg (hw' _ _) (hg _)
  · exact sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (h' _ _ (fun a' => hf (a, a')) fun b' => hg (b, b')) (hw a b)

/-- Reverse hypercontractivity passes along renamings of the values. -/
theorem IsReverseHypercontractive.of_equiv {α' β' : Type*} [Fintype α'] [Fintype β'] {N : ℕ}
    {w : α → β → ℝ} {w' : α' → β' → ℝ} (h : IsReverseHypercontractive N w) (φ : α ≃ α')
    (ψ : β ≃ β') (hφ : ∀ a b, w' (φ a) (ψ b) = w a b) : IsReverseHypercontractive N w' := by
  intro f g hf hg
  have := h (f ∘ φ) (g ∘ ψ) (fun a => hf _) fun b => hg _
  simpa only [← φ.sum_comp, ← ψ.sum_comp, hφ, Function.comp_apply] using this

/-- **Tensorisation.** Reverse hypercontractivity passes to any finite number of independent pairs,
with the same exponent. -/
theorem IsReverseHypercontractive.pi {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    {w : E → α → β → ℝ} (hw : ∀ e a b, 0 ≤ w e a b) (h : ∀ e, IsReverseHypercontractive N (w e)) :
    IsReverseHypercontractive N fun (x : E → α) (y : E → β) => ∏ e, w e (x e) (y e) := by
  classical
  suffices ∀ E : Type _, ∀ [Finite E], ∀ [Fintype E] [DecidableEq E] (w : E → α → β → ℝ),
      (∀ e a b, 0 ≤ w e a b) → (∀ e, IsReverseHypercontractive N (w e)) →
      IsReverseHypercontractive N fun (x : E → α) (y : E → β) => ∏ e, w e (x e) (y e) from
    this E w hw h
  intro E _
  induction E using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro _ _ w hw h
    have := Fintype.ofEquiv _ e.symm
    refine (ih (fun i => w (e i)) (fun _ => hw _) fun _ => h _).of_equiv
      (Equiv.piCongrLeft (fun _ => α) e) (Equiv.piCongrLeft (fun _ => β) e) fun x y => ?_
    rw [← e.prod_comp]
    simp [Equiv.piCongrLeft_apply_apply]
  | h_empty =>
    intro _ _ w hw h f g hf hg
    simp [mul_pow]
  | @h_option E' _ ih =>
    intro inst _ w hw h
    obtain rfl : inst = instFintypeOption := Subsingleton.elim _ _
    refine ((h none).prod (hw none) (fun _ _ => prod_nonneg fun _ _ => hw _ _ _)
      (ih (fun i => w (some i)) (fun _ => hw _) fun _ => h _)).of_equiv
      (Equiv.piOptionEquivProd (β := fun _ => α)).symm
      (Equiv.piOptionEquivProd (β := fun _ => β)).symm fun x y => ?_
    rw [Fintype.prod_option]
    simp

end ComparisonTheorems.RandomBond
