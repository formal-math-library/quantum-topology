import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Generators of the first kernel of a complete tower

Let `K n` be the kernels of a tower of quotients of a ring which is complete for it, such that
`K n` is congruent to `K 0 ^ (n + 1)` modulo every later kernel. Finitely many elements that
generate `K 0` modulo `K 1` generate it: successive approximations converge.

## Main result

* `Ideal.eq_span_range_of_tower`
-/

open Finset

namespace Ideal

variable {R : Type*} [CommRing R] (K : ℕ → Ideal R)

/-- Elements that generate `K 0` modulo `K 1` generate it modulo every `K n`. -/
theorem le_span_range_sup_of_tower (hpow : ∀ m n, m ≤ n → K m ≤ K 0 ^ (m + 1) ⊔ K n)
    (hle : ∀ n, K 0 ^ (n + 1) ≤ K n) {ι : Type*} (g : ι → R)
    (hg : K 0 ≤ span (Set.range g) ⊔ K 1) (n : ℕ) : K 0 ≤ span (Set.range g) ⊔ K n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_sup_right
  have h1 : K 0 ≤ span (Set.range g) ⊔ (K 0 * K 0 ⊔ K n) :=
    hg.trans (sup_le_sup_left ((hpow 1 n hn).trans (le_of_eq (by rw [pow_two]))) _)
  have h2 : ∀ i, K 0 ≤ span (Set.range g) ⊔ (K 0 ^ (i + 1) ⊔ K n) := by
    intro i
    induction i with
    | zero => exact le_sup_of_le_right (le_sup_of_le_left (pow_one (K 0)).ge)
    | succ i ih =>
      refine ih.trans (sup_le le_sup_left (sup_le ?_ (le_sup_of_le_right le_sup_right)))
      calc K 0 ^ (i + 1) = K 0 ^ i * K 0 := pow_succ _ _
        _ ≤ K 0 ^ i * (span (Set.range g) ⊔ (K 0 * K 0 ⊔ K n)) := Ideal.mul_mono_right h1
        _ ≤ _ := by
          simp only [Ideal.mul_sup]
          refine sup_le_sup Ideal.mul_le_right (sup_le_sup ?_ Ideal.mul_le_right)
          rw [← mul_assoc, ← pow_succ, ← pow_succ]
  exact (h2 n).trans (sup_le le_sup_left (sup_le ((hle n).trans le_sup_right) le_sup_right))

/-- In a ring complete for the tower, elements of `K 0` that generate it modulo `K 1` generate
it. -/
theorem eq_span_range_of_tower (hanti : Antitone K) (hsep : ∀ r, (∀ n, r ∈ K n) → r = 0)
    (hcomp : ∀ s : ℕ → R, (∀ n, s (n + 1) - s n ∈ K n) → ∃ C, ∀ n, C - s n ∈ K n)
    (hpow : ∀ m n, m ≤ n → K m ≤ K 0 ^ (m + 1) ⊔ K n) (hle : ∀ n, K 0 ^ (n + 1) ≤ K n)
    {ι : Type*} [Fintype ι] (g : ι → R) (hg0 : ∀ i, g i ∈ K 0)
    (hg : K 0 ≤ span (Set.range g) ⊔ K 1) : K 0 = span (Set.range g) := by
  classical
  refine le_antisymm (fun h hh => ?_) (span_le.2 (Set.range_subset_iff.2 hg0))
  have hgen := le_span_range_sup_of_tower K hpow hle g hg
  let L : ℕ → Ideal R := fun n => match n with
    | 0 => ⊤
    | n + 1 => K n
  have hstep : ∀ (n : ℕ) (r : R), r ∈ K n →
      ∃ c : ι → R, (∀ i, c i ∈ L n) ∧ r - ∑ i, c i * g i ∈ K (n + 1) := by
    intro n r hr
    have h : K n ≤ L n * span (Set.range g) ⊔ K (n + 1) := by
      refine (hpow n (n + 1) n.le_succ).trans (sup_le ?_ le_sup_right)
      rw [pow_succ]
      refine (Ideal.mul_mono_right (hgen (n + 1))).trans ?_
      rw [Ideal.mul_sup]
      refine sup_le_sup (Ideal.mul_mono_left ?_) Ideal.mul_le_right
      cases n with
      | zero => simp [L]
      | succ n => exact hle n
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hr)
    rw [← smul_eq_mul, show span (Set.range g) = Submodule.span R (Set.range g) from rfl,
      Submodule.mem_ideal_smul_span_iff_exists_sum] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    refine ⟨c, hc, ?_⟩
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [add_sub_cancel_left] using hb
  choose c hc hrem using hstep
  let r : (n : ℕ) → {r : R // r ∈ K n} := fun n => n.rec ⟨h, hh⟩ fun n p =>
    ⟨p.1 - ∑ i, c n p.1 p.2 i * g i, hrem n p.1 p.2⟩
  let s : ι → ℕ → R := fun i n => ∑ m ∈ range (n + 1), c m (r m).1 (r m).2 i
  have hs : ∀ i n, s i (n + 1) - s i n ∈ K n := fun i n => by
    simp only [s, sum_range_succ _ (n + 1), add_sub_cancel_left]
    exact hc (n + 1) _ _ i
  choose C hC using fun i => hcomp (s i) (hs i)
  have htel : ∀ n, h - ∑ i, s i n * g i = (r (n + 1)).1 := by
    intro n
    induction n with
    | zero => simp [s, r]
    | succ n ih =>
      simp only [s, sum_range_succ _ (n + 1), add_mul, sum_add_distrib, ← sub_sub]
      rw [show (∑ i, (∑ m ∈ range (n + 1), c m (r m).1 (r m).2 i) * g i) = ∑ i, s i n * g i
        from rfl, ih]
  have hsum : h = ∑ i, C i * g i := by
    refine sub_eq_zero.1 (hsep _ fun n => ?_)
    have e : h - ∑ i, C i * g i = (r (n + 1)).1 - ∑ i, (C i - s i n) * g i := by
      rw [← htel n]
      simp only [sub_mul, sum_sub_distrib]
      abel
    rw [e]
    exact sub_mem (hanti n.le_succ (r (n + 1)).2)
      (sum_mem fun i _ => mul_mem_right _ _ (hC i n))
  rw [hsum]
  exact sum_mem fun i _ => mul_mem_left _ _ (subset_span ⟨i, rfl⟩)

end Ideal
