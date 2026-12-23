import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Polyrith

/-!
# Expansions on a growing window

A function `G η t` is `O(η ^ K)` on the window `η t ^ 4 ≤ 1` when, for small `η > 0`, it is bounded
there by `C η ^ K (1 + |t|) ^ D`.  It has an expansion of order `K` when, up to such an error, it
is `∑_{i < K} η ^ i Q_i(t)` with polynomials `Q_i` of the parity of `i`.  These are the expansions of
Laplace's method: they are closed under sums, products and exponentials of bounded small functions,
and the parity makes the Gaussian integrals of the odd coefficients vanish.

## Main results

* `GaussianWindow.HasExpansion.mul`, `GaussianWindow.HasExpansion.exp`: the closure properties.
-/

noncomputable section

namespace GaussianWindow

open Finset Polynomial
open scoped Nat

/-- `G η t` is `O(η ^ K (1 + |t|) ^ D)` for some `D` on the window `η t ^ 4 ≤ 1`, `η` small. -/
def IsBound (K : ℕ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (D : ℕ) (η₀ : ℝ), 0 ≤ C ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
    ∀ η t : ℝ, 0 < η → η < η₀ → η * t ^ 4 ≤ 1 → |G η t| ≤ C * η ^ K * (1 + |t|) ^ D

/-- `G η t` has an expansion of order `K` with polynomial coefficients of the parity of their
index. -/
def HasExpansion (K : ℕ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ Q : ℕ → ℝ[X], (∀ i t, (Q i).eval (-t) = (-1) ^ i * (Q i).eval t) ∧
    IsBound K fun η t => G η t - ∑ i ∈ range K, η ^ i * (Q i).eval t

/-- `1 ≤ 1 + |t|`. -/
theorem one_le_one_add_abs (t : ℝ) : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]

namespace IsBound

variable {K L : ℕ} {G H : ℝ → ℝ → ℝ}

/-- A bound follows from a pointwise bound with `η₀` and `C` of any sign. -/
theorem of_le {C η₀ : ℝ} {D : ℕ} (hη₀ : 0 < η₀)
    (h : ∀ η t : ℝ, 0 < η → η < η₀ → η * t ^ 4 ≤ 1 → |G η t| ≤ C * η ^ K * (1 + |t|) ^ D) :
    IsBound K G := by
  refine ⟨max C 0, D, min η₀ 1, le_max_right _ _, lt_min hη₀ one_pos, min_le_right _ _,
    fun η t h0 h1 h2 => (h η t h0 (h1.trans_le (min_le_left _ _)) h2).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- Functions that agree on the window have the same bounds. -/
theorem congr {η₁ : ℝ} (hG : IsBound K G) (hη₁ : 0 < η₁)
    (h : ∀ η t : ℝ, 0 < η → η < η₁ → η * t ^ 4 ≤ 1 → G η t = H η t) : IsBound K H := by
  obtain ⟨C, D, η₀, -, hη₀, -, hb⟩ := hG
  refine of_le (C := C) (D := D) (lt_min hη₀ hη₁) fun η t h0 h1 h2 => ?_
  rw [← h η t h0 (h1.trans_le (min_le_right _ _)) h2]
  exact hb η t h0 (h1.trans_le (min_le_left _ _)) h2

/-- A lower order is a weaker bound. -/
theorem mono (hG : IsBound K G) (h : L ≤ K) : IsBound L G := by
  obtain ⟨C, D, η₀, hC, hη₀, hη₁, hb⟩ := hG
  refine ⟨C, D, η₀, hC, hη₀, hη₁, fun η t h0 h1 h2 => (hb η t h0 h1 h2).trans ?_⟩
  gcongr ?_ * (1 + |t|) ^ D
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le (h1.le.trans hη₁) h) hC

/-- Sums of bounded functions are bounded. -/
theorem add (hG : IsBound K G) (hH : IsBound K H) : IsBound K fun η t => G η t + H η t := by
  obtain ⟨C, D, η₀, hC, hη₀, -, hb⟩ := hG
  obtain ⟨C', D', η₀', hC', hη₀', -, hb'⟩ := hH
  refine of_le (C := C + C') (D := D + D') (lt_min hη₀ hη₀') fun η t h0 h1 h2 => ?_
  have ht := one_le_one_add_abs t
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, add_mul]
  refine add_le_add ((hb η t h0 (h1.trans_le (min_le_left _ _)) h2).trans ?_)
    ((hb' η t h0 (h1.trans_le (min_le_right _ _)) h2).trans ?_) <;>
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) ?_
    positivity

/-- A constant multiple of a bounded function is bounded. -/
theorem const_mul (hG : IsBound K G) (c : ℝ) : IsBound K fun η t => c * G η t := by
  obtain ⟨C, D, η₀, hC, hη₀, -, hb⟩ := hG
  refine of_le (C := |c| * C) (D := D) hη₀ fun η t h0 h1 h2 => ?_
  rw [abs_mul, mul_assoc |c|, mul_assoc |c|]
  exact mul_le_mul_of_nonneg_left (hb η t h0 h1 h2) (abs_nonneg _)

/-- The orders of bounds add under multiplication. -/
theorem mul (hG : IsBound K G) (hH : IsBound L H) :
    IsBound (K + L) fun η t => G η t * H η t := by
  obtain ⟨C, D, η₀, hC, hη₀, -, hb⟩ := hG
  obtain ⟨C', D', η₀', hC', hη₀', -, hb'⟩ := hH
  refine of_le (C := C * C') (D := D + D') (lt_min hη₀ hη₀') fun η t h0 h1 h2 => ?_
  rw [abs_mul]
  calc |G η t| * |H η t| ≤ (C * η ^ K * (1 + |t|) ^ D) * (C' * η ^ L * (1 + |t|) ^ D') :=
        mul_le_mul (hb η t h0 (h1.trans_le (min_le_left _ _)) h2)
          (hb' η t h0 (h1.trans_le (min_le_right _ _)) h2) (abs_nonneg _) (by positivity)
    _ = C * C' * η ^ (K + L) * (1 + |t|) ^ (D + D') := by ring

/-- The zero function is bounded of every order. -/
theorem zero (K : ℕ) : IsBound K fun _ _ => 0 :=
  of_le (C := 0) (D := 0) one_pos fun _ _ _ _ _ => by simp

/-- A finite sum of bounded functions is bounded. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ} (h : ∀ i ∈ s, IsBound K (F i)) :
    IsBound K fun η t => ∑ i ∈ s, F i η t := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero K
  | cons i s hi ih =>
    simp only [sum_cons]
    exact (h i (mem_cons_self _ _)).add (ih fun j hj => h j (mem_cons_of_mem hj))

/-- A monomial `η ^ i q(t)` is bounded of order `i`. -/
theorem monomial (i : ℕ) (q : ℝ[X]) : IsBound i fun η t => η ^ i * q.eval t := by
  refine of_le (C := ∑ j ∈ range (q.natDegree + 1), |q.coeff j|) (D := q.natDegree) one_pos
    fun η t h0 _ _ => ?_
  rw [abs_mul, abs_pow, abs_of_pos h0, eval_eq_sum_range, mul_comm _ (η ^ i), mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
    (by positivity)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg t) (by linarith) j).trans
    (pow_le_pow_right₀ (one_le_one_add_abs t) (by have := mem_range.1 hj; omega))) (abs_nonneg _)

end IsBound

namespace HasExpansion

variable {K : ℕ} {G H : ℝ → ℝ → ℝ}

/-- A bounded function of order `K` has the zero expansion. -/
theorem of_isBound (h : IsBound K G) : HasExpansion K G :=
  ⟨fun _ => 0, by simp, by simpa using h⟩

/-- An expansion is unchanged by an error of order `K`. -/
theorem congr (hG : HasExpansion K G) (h : IsBound K fun η t => H η t - G η t) :
    HasExpansion K H := by
  obtain ⟨Q, hQ, hb⟩ := hG
  exact ⟨Q, hQ, (h.add hb).congr one_pos fun η t _ _ _ => by ring⟩

/-- Functions that agree on the window have the same expansions. -/
theorem congr_eq (hG : HasExpansion K G)
    (h : ∀ η t : ℝ, 0 < η → η < 1 → η * t ^ 4 ≤ 1 → G η t = H η t) : HasExpansion K H :=
  hG.congr ((IsBound.zero K).congr one_pos fun η t h0 h1 h2 => by rw [h η t h0 h1 h2, sub_self])

/-- Expansions add. -/
theorem add (hG : HasExpansion K G) (hH : HasExpansion K H) :
    HasExpansion K fun η t => G η t + H η t := by
  obtain ⟨Q, hQ, hb⟩ := hG
  obtain ⟨R, hR, hb'⟩ := hH
  refine ⟨fun i => Q i + R i, fun i t => by simp [hQ, hR]; ring,
    (hb.add hb').congr one_pos fun η t _ _ _ => ?_⟩
  simp only [eval_add, mul_add, sum_add_distrib]
  ring

/-- Expansions of constant multiples. -/
theorem const_mul (hG : HasExpansion K G) (c : ℝ) : HasExpansion K fun η t => c * G η t := by
  obtain ⟨Q, hQ, hb⟩ := hG
  refine ⟨fun i => C c * Q i, fun i t => by simp [hQ]; ring,
    (hb.const_mul c).congr one_pos fun η t _ _ _ => ?_⟩
  simp only [eval_mul, eval_C, mul_sub, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- Finite sums of expansions. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ s, HasExpansion K (F i)) : HasExpansion K fun η t => ∑ i ∈ s, F i η t := by
  induction s using Finset.cons_induction with
  | empty => simpa using of_isBound (IsBound.zero K)
  | cons i s hi ih =>
    simp only [sum_cons]
    exact (h i (mem_cons_self _ _)).add (ih fun j hj => h j (mem_cons_of_mem hj))

/-- A monomial `η ^ i q(t)`, with `q` of the parity of `i`, has an expansion. -/
theorem monomial (i : ℕ) (q : ℝ[X]) (hq : ∀ t, q.eval (-t) = (-1) ^ i * q.eval t) :
    HasExpansion K fun η t => η ^ i * q.eval t := by
  rcases lt_or_ge i K with h | h
  · refine ⟨fun j => if j = i then q else 0, fun j t => ?_,
      (IsBound.zero K).congr one_pos fun η t _ _ _ => ?_⟩
    · dsimp only
      split_ifs with hj
      · rw [hj]; exact hq t
      · simp
    · dsimp only
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (fun hi => (hi (mem_range.2 h)).elim),
        if_pos rfl, sub_self]
  · exact of_isBound ((IsBound.monomial i q).mono h)

/-- A monomial `η ^ a t ^ b`, `a` and `b` of one parity, has an expansion. -/
theorem pow_mul_pow {a b : ℕ} (h : Even (a + b)) :
    HasExpansion K fun η t => η ^ a * t ^ b := by
  have h1 : ∀ t : ℝ, (X ^ b : ℝ[X]).eval (-t) = (-1) ^ a * (X ^ b : ℝ[X]).eval t := by
    intro t
    rw [eval_pow, eval_pow, eval_X, eval_X, neg_pow,
      neg_one_pow_congr (Nat.even_add.1 h).symm]
  simpa using monomial (K := K) a (X ^ b) h1

/-- A monomial `η ^ k (t + η) ^ i`, `k` and `i` of one parity, has an expansion. -/
theorem pow_mul_add_pow {k i : ℕ} (h : Even (k + i)) :
    HasExpansion K fun η t => η ^ k * (t + η) ^ i := by
  refine (sum (range (i + 1)) (F := fun l η t =>
    (i.choose l : ℝ) * (η ^ (k + (i - l)) * t ^ l)) fun l hl => ?_).congr_eq fun η t _ _ _ => ?_
  · refine (pow_mul_pow ?_).const_mul _
    rwa [show k + (i - l) + l = k + i by have := mem_range.1 hl; omega]
  · rw [add_pow, mul_sum]
    exact sum_congr rfl fun l _ => by rw [pow_add]; ring

/-- Expansions multiply. -/
theorem mul (hG : HasExpansion K G) (hH : HasExpansion K H) :
    HasExpansion K fun η t => G η t * H η t := by
  obtain ⟨Q, hQ, hb⟩ := hG
  obtain ⟨R, hR, hb'⟩ := hH
  have hQ0 : IsBound 0 fun η t => ∑ i ∈ range K, η ^ i * (Q i).eval t :=
    IsBound.sum _ fun i _ => (IsBound.monomial i (Q i)).mono (Nat.zero_le _)
  have hR0 : IsBound 0 fun η t => ∑ i ∈ range K, η ^ i * (R i).eval t :=
    IsBound.sum _ fun i _ => (IsBound.monomial i (R i)).mono (Nat.zero_le _)
  have hH0 : IsBound 0 H :=
    ((hb'.mono (Nat.zero_le _)).add hR0).congr one_pos fun η t _ _ _ => by ring
  refine (sum (range K) (F := fun i η t => ∑ j ∈ range K,
    η ^ (i + j) * (Q i * R j).eval t) fun i _ => sum _ fun j _ =>
      monomial (i + j) _ fun t => by simp [hQ, hR, pow_add]; ring).congr ?_
  have h1 : IsBound K fun η t => (G η t - ∑ i ∈ range K, η ^ i * (Q i).eval t) * H η t :=
    hb.mul hH0
  have h2 : IsBound K fun η t => (H η t - ∑ i ∈ range K, η ^ i * (R i).eval t) *
      ∑ i ∈ range K, η ^ i * (Q i).eval t := hb'.mul hQ0
  refine (h1.add h2).congr one_pos fun η t _ _ _ => ?_
  have h3 : ∑ i ∈ range K, ∑ j ∈ range K, η ^ (i + j) * (Q i * R j).eval t =
      (∑ i ∈ range K, η ^ i * (Q i).eval t) * ∑ j ∈ range K, η ^ j * (R j).eval t := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [eval_mul, pow_add]; ring
  rw [h3]
  ring

/-- The constant `1` has an expansion. -/
theorem one (K : ℕ) : HasExpansion K fun _ _ => 1 := by
  simpa using pow_mul_pow (K := K) (a := 0) (b := 0) ⟨0, rfl⟩

/-- Powers of an expansion. -/
theorem pow (hG : HasExpansion K G) : ∀ l : ℕ, HasExpansion K fun η t => G η t ^ l
  | 0 => by simpa using one K
  | l + 1 => ((pow hG l).mul hG).congr_eq fun η t _ _ _ => by ring

/-- The exponential of a bounded expansion of order at least one has an expansion. -/
theorem exp (hG : HasExpansion K G) (h1 : IsBound 1 G) {B η₁ : ℝ} (hη₁ : 0 < η₁)
    (hB : ∀ η t : ℝ, 0 < η → η < η₁ → η * t ^ 4 ≤ 1 → |G η t| ≤ B) :
    HasExpansion K fun η t => Real.exp (G η t) := by
  refine (sum (range K) (F := fun l η t => 1 / (l ! : ℝ) * G η t ^ l) fun l _ =>
    (hG.pow l).const_mul _).congr ?_
  have hpow : ∀ l : ℕ, IsBound l fun η t => G η t ^ l := by
    intro l
    induction l with
    | zero => exact (IsBound.monomial 0 1).congr one_pos fun η t _ _ _ => by simp
    | succ l ih => exact (ih.mul h1).congr one_pos fun η t _ _ _ => by ring
  obtain ⟨C, D, η₀, -, hη₀, -, hb⟩ := hpow K
  refine IsBound.of_le (C := Real.exp B * C) (D := D) (lt_min hη₀ hη₁) fun η t h0 h2 h3 => ?_
  have key : |Real.exp (G η t) - ∑ l ∈ range K, G η t ^ l / (l ! : ℝ)| ≤
      Real.exp |G η t| * |G η t| ^ K := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (G η t : ℂ) K
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.norm_real]
    push_cast at this ⊢
    linarith [mul_comm (‖(G η t : ℂ)‖ ^ K) (Real.exp ‖(G η t : ℂ)‖)]
  have e : ∀ l ∈ range K, (1 / (l ! : ℝ)) * G η t ^ l = G η t ^ l / l ! := fun l _ => by ring
  rw [sum_congr rfl e]
  refine key.trans ?_
  rw [← abs_pow, mul_assoc (Real.exp B), mul_assoc (Real.exp B)]
  exact mul_le_mul (Real.exp_le_exp.2 (hB η t h0 (h2.trans_le (min_le_right _ _)) h3))
    (hb η t h0 (h2.trans_le (min_le_left _ _)) h3) (abs_nonneg _) (Real.exp_nonneg _)

end HasExpansion

end GaussianWindow
