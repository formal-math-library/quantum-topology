/-
Massey products of classes of degree one are single classes when the shorter ones vanish.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.MasseyProduct
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-!
# Massey products of length `n` when the shorter ones vanish

`AlgebraicTopology.IsMasseyProduct` says that a class belongs to the Massey product of `n` classes
of degree one. In a space in which all Massey products of length less than `n` vanish, the
products of length `n` have the properties that make them an invariant of the space:

* the Massey product of any `n` classes is one class
  (`Checks.MasseyProduct.existsUnique_isMasseyProduct`);
* they are cyclic: `u 0 ⌣ ⟨u 1, …, u n⟩ = ⟨u 0, …, u (n - 1)⟩ ⌣ u n` for any `n + 1` classes
  (`Checks.MasseyProduct.cup_eq_cup`).

The first part of the file is about defining systems in general: `δ` stands for the coboundary of
1-cochains, `μ` for the product of two of them, and a defining system is a family `a i j` with
`δ (a i j) = ∑ l, μ (a i l) (a l j)`, the sum over `i < l < j`. Two defining systems `a` and `b` of
the same classes are compared through the difference `d = a - b`, which solves the linear equation
`δ (d i j) = ∑ l, (μ (b i l) (d l j) + μ (d i l) (a l j))`: a solution with a single entry of least
length, which exists since the shorter products vanish, is subtracted for each such entry of `d`.
-/

open Finset AlgebraicTopology

namespace Checks.MasseyProduct

universe u v

/-- A sum over the pairs `0 < j < l < n + 1`, taken column by column and row by row, without the
pairs that belong to the first row and to the last column. -/
theorem sum_triangle {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 < n) (f : ℕ → ℕ → M) :
    ∑ l ∈ Ioo 1 n, ∑ j ∈ Ioo 0 l, f j l + ∑ j ∈ Ioo 0 n, f j n =
      ∑ l ∈ Ioo 1 (n + 1), f 1 l + ∑ j ∈ Ioo 1 n, ∑ l ∈ Ioo j (n + 1), f j l := by
  have h₁ : ∑ l ∈ Ioo 0 (n + 1), ∑ j ∈ Ioo 0 l, f j l =
      ∑ l ∈ Ioo 1 n, ∑ j ∈ Ioo 0 l, f j l + ∑ j ∈ Ioo 0 n, f j n := by
    have hn' : n ∈ Ioo 0 (n + 1) := Finset.mem_Ioo.2 ⟨by omega, n.lt_succ_self⟩
    rw [← Finset.sum_erase_add _ _ hn']
    refine congrArg (· + _) (Finset.sum_subset (fun l hl => ?_) fun l hl hl' => ?_).symm
    · rw [Finset.mem_Ioo] at hl
      rw [Finset.mem_erase, Finset.mem_Ioo]
      omega
    · rw [Finset.mem_erase, Finset.mem_Ioo] at hl
      rw [Finset.mem_Ioo] at hl'
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      omega
  have h₂ : ∑ j ∈ Ioo 0 (n + 1), ∑ l ∈ Ioo j (n + 1), f j l =
      ∑ l ∈ Ioo 1 (n + 1), f 1 l + ∑ j ∈ Ioo 1 n, ∑ l ∈ Ioo j (n + 1), f j l := by
    have h₁' : 1 ∈ Ioo 0 (n + 1) := Finset.mem_Ioo.2 ⟨one_pos, by omega⟩
    rw [← Finset.add_sum_erase _ _ h₁']
    refine congrArg (_ + ·) (Finset.sum_subset (fun l hl => ?_) fun l hl hl' => ?_).symm
    · rw [Finset.mem_Ioo] at hl
      rw [Finset.mem_erase, Finset.mem_Ioo]
      omega
    · rw [Finset.mem_erase, Finset.mem_Ioo] at hl
      rw [Finset.mem_Ioo] at hl'
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      omega
  rw [← h₁, ← h₂]
  refine Finset.sum_comm' fun l j => ?_
  simp only [Finset.mem_Ioo]
  omega

section Systems

variable {R C D : Type*} [CommRing R] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (δ : C →ₗ[R] D) (μ : C →ₗ[R] C →ₗ[R] D)

/-- If the last equation of a defining system of `k` classes can be solved for every `k` with
`1 < k < n`, it can also be solved for a system whose indices start at `p`. -/
theorem exists_primitive {n : ℕ}
    (hV : ∀ (a : ℕ → ℕ → C) (k : ℕ), 1 < k → k < n →
      (∀ i j, i < j → j ≤ k → ¬(i = 0 ∧ j = k) →
        δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j)) →
      ∃ x, δ x = ∑ l ∈ Ioo 0 k, μ (a 0 l) (a l k))
    (a : ℕ → ℕ → C) {p k : ℕ} (hk : 1 < k) (hkn : k < n)
    (h : ∀ i j, p ≤ i → i < j → j ≤ p + k → j < i + k →
      δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j)) :
    ∃ x, δ x = ∑ l ∈ Ioo p (p + k), μ (a p l) (a l (p + k)) := by
  have hs : ∀ (i j : ℕ) (f : ℕ → D), ∑ l ∈ Ioo (p + i) (p + j), f l = ∑ l ∈ Ioo i j, f (p + l) := by
    intro i j f
    rw [← Finset.map_add_left_Ioo, Finset.sum_map]
    rfl
  obtain ⟨x, hx⟩ := hV (fun i j => a (p + i) (p + j)) k hk hkn fun i j hij hj hne => by
    rw [h (p + i) (p + j) (by omega) (by omega) (by omega) (by omega), hs]
  exact ⟨x, hx.trans (hs 0 k fun l => μ (a p l) (a l (p + k))).symm⟩

/-- Extension of a defining system: if the last equation of a defining system of `k` classes can
be solved for every `k` with `1 < k < n`, then a solution `a₀` of the equations on a set `S` of
pairs `i < j ≤ N`, which contains all pairs `(i, i + 1)` and with a pair all pairs inside it,
extends to a solution for all pairs `i < j ≤ N` with `j < i + n`. -/
theorem exists_extension {n : ℕ}
    (hV : ∀ (a : ℕ → ℕ → C) (k : ℕ), 1 < k → k < n →
      (∀ i j, i < j → j ≤ k → ¬(i = 0 ∧ j = k) →
        δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j)) →
      ∃ x, δ x = ∑ l ∈ Ioo 0 k, μ (a 0 l) (a l k))
    (N : ℕ) (S : ℕ → ℕ → Prop) (a₀ : ℕ → ℕ → C)
    (hS : ∀ i j i' j', S i j → i ≤ i' → i' < j' → j' ≤ j → S i' j')
    (hadj : ∀ i, i < N → S i (i + 1))
    (h₀ : ∀ i j, i < j → j ≤ N → S i j → δ (a₀ i j) = ∑ l ∈ Ioo i j, μ (a₀ i l) (a₀ l j)) :
    ∃ a : ℕ → ℕ → C, (∀ i j, i < j → j ≤ N → S i j → a i j = a₀ i j) ∧
      ∀ i j, i < j → j ≤ N → j < i + n → δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j) := by
  classical
  suffices h : ∀ L, L < n → ∃ a : ℕ → ℕ → C,
      (∀ i j, i < j → j ≤ N → S i j → a i j = a₀ i j) ∧
      ∀ i j, i < j → j ≤ N → j ≤ i + L → δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j) by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact ⟨a₀, fun _ _ _ _ _ => rfl, fun i j h1 h2 h3 => absurd h3 (by omega)⟩
    · obtain ⟨a, h1, h2⟩ := h (n - 1) (by omega)
      exact ⟨a, h1, fun i j hij hj hn' => h2 i j hij hj (by omega)⟩
  intro L
  induction L with
  | zero => exact fun _ => ⟨a₀, fun _ _ _ _ _ => rfl, fun i j h1 _ h3 => absurd h3 (by omega)⟩
  | succ L ih =>
    intro hL
    obtain ⟨a, ha₀, ha⟩ := ih (by omega)
    have hx : ∀ i, ∃ x, 0 < L → i + (L + 1) ≤ N →
        δ x = ∑ l ∈ Ioo i (i + (L + 1)), μ (a i l) (a l (i + (L + 1))) := by
      intro i
      by_cases hc : 0 < L ∧ i + (L + 1) ≤ N
      · obtain ⟨x, hx⟩ := exists_primitive δ μ hV a (p := i) (k := L + 1) (by omega) hL
          fun p q h1 h2 h3 h4 => ha p q h2 (by omega) (by omega)
        exact ⟨x, fun _ _ => hx⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    choose x hx using hx
    refine ⟨fun i j => if j = i + (L + 1) ∧ ¬S i j then x i else a i j, fun i j h1 h2 h3 => ?_,
      fun i j h1 h2 h3 => ?_⟩
    · simp only [h3, not_true_eq_false, and_false, if_false]
      exact ha₀ i j h1 h2 h3
    · have hsum : ∑ l ∈ Ioo i j, μ (if l = i + (L + 1) ∧ ¬S i l then x i else a i l)
          (if j = l + (L + 1) ∧ ¬S l j then x l else a l j) =
          ∑ l ∈ Ioo i j, μ (a i l) (a l j) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ioo] at hl
        rw [if_neg (fun h => by omega), if_neg (fun h => by omega)]
      simp only [hsum]
      by_cases hj : j = i + (L + 1)
      · by_cases hSij : S i j
        · rw [if_neg (fun h => h.2 hSij), ha₀ i j h1 h2 hSij, h₀ i j h1 h2 hSij]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_Ioo] at hl
          rw [ha₀ i l hl.1 (by omega) (hS i j i l hSij le_rfl hl.1 (by omega)),
            ha₀ l j hl.2 h2 (hS i j l j hSij (by omega) hl.2 le_rfl)]
        · rw [if_pos ⟨hj, hSij⟩, hj]
          refine hx i ?_ (by omega)
          by_contra h0
          obtain rfl : L = 0 := by omega
          exact hSij (by simpa [hj] using hadj i (by omega))
      · rw [if_neg (fun h => hj h.1)]
        exact ha i j h1 h2 (by omega)

/-- Two defining systems `a` and `b` of `n` classes and a cocycle `z` at a pair of length at least
two, not the longest one: the linear equation of the differences of defining systems has a solution
with entry `z` at this pair and no other entry except at the pairs around it. It is a part of a
defining system of fewer classes: those of `a` before the pair, the class of `z`, and those of `b`
after the pair. -/
theorem exists_jump {n : ℕ}
    (hV : ∀ (a : ℕ → ℕ → C) (k : ℕ), 1 < k → k < n →
      (∀ i j, i < j → j ≤ k → ¬(i = 0 ∧ j = k) →
        δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j)) →
      ∃ x, δ x = ∑ l ∈ Ioo 0 k, μ (a 0 l) (a l k))
    (a b : ℕ → ℕ → C)
    (ha : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) →
      δ (a i j) = ∑ l ∈ Ioo i j, μ (a i l) (a l j))
    (hb : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) →
      δ (b i j) = ∑ l ∈ Ioo i j, μ (b i l) (b l j))
    {i k : ℕ} (hk : 0 < k) (hik : i + (k + 1) ≤ n) (hc : ¬(i = 0 ∧ i + (k + 1) = n)) {z : C}
    (hz : δ z = 0) :
    ∃ e : ℕ → ℕ → C, e i (i + (k + 1)) = z ∧
      (∀ p q, ¬(p ≤ i ∧ i + (k + 1) ≤ q) → e p q = 0) ∧
      ∀ p q, p < q → q ≤ n →
        δ (e p q) = ∑ l ∈ Ioo p q, (μ (a p l) (e l q) + μ (e p l) (b l q)) := by
  classical
  obtain ⟨c, hc₀, hc₁⟩ := exists_extension δ μ hV (n - k)
    (fun p q => q ≤ i ∨ i < p ∨ p = i ∧ q = i + 1)
    (fun p q => if q ≤ i then a p q else if i < p then b (p + k) (q + k) else z)
    (fun p q p' q' h1 h2 h3 h4 => by omega) (fun p hp => by omega) (fun p q hpq hq h => by
      rcases h with h | h | ⟨rfl, rfl⟩
      · simp only [if_pos h]
        rw [ha p q hpq (by omega) (by omega)]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ioo] at hl
        rw [if_pos (by omega)]
      · simp only [if_neg (show ¬q ≤ i by omega), if_pos h]
        rw [hb (p + k) (q + k) (by omega) (by omega) (by omega), ← Finset.map_add_right_Ioo,
          Finset.sum_map]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ioo] at hl
        rw [if_neg (by omega), if_pos (by omega)]
        rfl
      · simp only [lt_irrefl, if_false, show ¬p + 1 ≤ p by omega]
        rw [hz]
        refine (Finset.sum_eq_zero fun l hl => ?_).symm
        rw [Finset.mem_Ioo] at hl
        omega)
  refine ⟨fun p q => if p ≤ i ∧ i + (k + 1) ≤ q then c p (q - k) else 0, ?_, fun p q h => if_neg h,
    fun p q hpq hq => ?_⟩
  · beta_reduce
    rw [if_pos (by omega), show i + (k + 1) - k = i + 1 by omega,
      hc₀ i (i + 1) (by omega) (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  · beta_reduce
    by_cases h : p ≤ i ∧ i + (k + 1) ≤ q
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + k := ⟨q - k, by omega⟩
      rw [if_pos h, Nat.add_sub_cancel, hc₁ p r (by omega) (by omega) (by omega),
        Finset.sum_add_distrib]
      have h1 : ∑ l ∈ Ioc p i, μ (c p l) (c l r) = ∑ l ∈ Ioo p (r + k),
          μ (a p l) (if l ≤ i ∧ i + (k + 1) ≤ r + k then c l r else 0) := by
        refine Finset.sum_subset_zero_on_sdiff (fun l hl => ?_) (fun l hl => ?_) fun l hl => ?_
        · rw [Finset.mem_Ioc] at hl
          rw [Finset.mem_Ioo]
          omega
        · rw [Finset.mem_sdiff, Finset.mem_Ioo, Finset.mem_Ioc] at hl
          rw [if_neg (by omega), map_zero]
        · rw [Finset.mem_Ioc] at hl
          rw [if_pos (by omega), hc₀ p l (by omega) (by omega) (by omega), if_pos hl.2]
      have h2 : ∑ l ∈ Ioo i r, μ (c p l) (c l r) = ∑ l ∈ Ioo p (r + k),
          μ (if p ≤ i ∧ i + (k + 1) ≤ l then c p (l - k) else 0) (b l (r + k)) := by
        have h3 : ∑ l ∈ Ioo i r, μ (c p l) (c l r) =
            ∑ l ∈ Ioo (i + k) (r + k), μ (c p (l - k)) (b l (r + k)) := by
          rw [← Finset.map_add_right_Ioo, Finset.sum_map]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_Ioo] at hl
          rw [hc₀ l r (by omega) (by omega) (by omega), if_neg (by omega), if_pos (by omega)]
          simp
        rw [h3]
        refine Finset.sum_subset_zero_on_sdiff (fun l hl => ?_) (fun l hl => ?_) fun l hl => ?_
        · rw [Finset.mem_Ioo] at hl ⊢
          omega
        · rw [Finset.mem_sdiff, Finset.mem_Ioo, Finset.mem_Ioo] at hl
          rw [if_neg (by omega), map_zero, LinearMap.zero_apply]
        · rw [Finset.mem_Ioo] at hl
          rw [if_pos (by omega)]
      rw [← h1, ← h2, ← Finset.sum_union]
      · refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
        rw [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc, Finset.mem_Ioo]
        omega
      · rw [Finset.disjoint_left]
        intro l hl
        rw [Finset.mem_Ioc] at hl
        rw [Finset.mem_Ioo]
        omega
    · rw [if_neg h, map_zero]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      rw [Finset.mem_Ioo] at hl
      rw [if_neg (by omega), if_neg (by omega), map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- A solution `d` of the linear equation of the differences of defining systems for all pairs but
the longest, whose entries at the pairs `(i, i + 1)` lie in `B`, can be completed: the equation of
the longest pair has a solution. This holds if there are solutions with a single entry of least
length (`hjump`). -/
theorem exists_primitive_of_linear {n : ℕ} (hn : 0 < n) (B : Submodule R C) (a b : ℕ → ℕ → C)
    (hjump : ∀ i k, 0 < k → k < n → i + k ≤ n → ∀ z, δ z = 0 → (k = 1 → z ∈ B) →
      ∃ e : ℕ → ℕ → C, e i (i + k) = z ∧ (∀ p q, ¬(p ≤ i ∧ i + k ≤ q) → e p q = 0) ∧
        ∀ p q, p < q → q ≤ n →
          δ (e p q) = ∑ l ∈ Ioo p q, (μ (a p l) (e l q) + μ (e p l) (b l q)))
    (d : ℕ → ℕ → C) (hB : ∀ i, i < n → d i (i + 1) ∈ B)
    (hd : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) →
      δ (d i j) = ∑ l ∈ Ioo i j, (μ (a i l) (d l j) + μ (d i l) (b l j))) :
    ∃ x, δ x = ∑ l ∈ Ioo 0 n, (μ (a 0 l) (d l n) + μ (d 0 l) (b l n)) := by
  classical
  suffices h : ∀ t k, 0 < k → k + t = n → ∀ d : ℕ → ℕ → C, (∀ i, i < n → d i (i + 1) ∈ B) →
      (∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) →
        δ (d i j) = ∑ l ∈ Ioo i j, (μ (a i l) (d l j) + μ (d i l) (b l j))) →
      (∀ i j, i < j → j < i + k → j ≤ n → d i j = 0) →
      ∃ x, δ x = ∑ l ∈ Ioo 0 n, (μ (a 0 l) (d l n) + μ (d 0 l) (b l n)) from
    h (n - 1) 1 one_pos (by omega) d hB hd fun i j h1 h2 => absurd h1 (by omega)
  intro t
  induction t with
  | zero =>
    intro k hk hkn d hB hd h0
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine (Finset.sum_eq_zero fun l hl => ?_).symm
    rw [Finset.mem_Ioo] at hl
    rw [h0 l n hl.2 (by omega) le_rfl, h0 0 l hl.1 (by omega) hl.2.le, map_zero, map_zero,
      LinearMap.zero_apply, add_zero]
  | succ t ih =>
    intro k hk hkn d hB hd h0
    have hz : ∀ i, i + k ≤ n → δ (d i (i + k)) = 0 := by
      intro i hi
      rw [hd i (i + k) (by omega) hi (by omega)]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Ioo] at hl
      rw [h0 l (i + k) hl.2 (by omega) hi, h0 i l hl.1 (by omega) (by omega), map_zero, map_zero,
        LinearMap.zero_apply, add_zero]
    have he : ∀ i, ∃ e : ℕ → ℕ → C, (i + k ≤ n → e i (i + k) = d i (i + k)) ∧
        (∀ p q, ¬(p ≤ i ∧ i + k ≤ q) → e p q = 0) ∧ ∀ p q, p < q → q ≤ n →
          δ (e p q) = ∑ l ∈ Ioo p q, (μ (a p l) (e l q) + μ (e p l) (b l q)) := by
      intro i
      by_cases hi : i + k ≤ n
      · obtain ⟨e, h1, h2, h3⟩ := hjump i k hk (by omega) hi _ (hz i hi)
          fun h => by subst h; exact hB i (by omega)
        exact ⟨e, fun _ => h1, h2, h3⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hi, fun _ _ _ => rfl, by simp⟩
    choose e he₁ he₂ he₃ using he
    have hdiag : ∀ p q, p < q → q < p + (k + 1) → q ≤ n → d p q - ∑ i ∈ range n, e i p q = 0 := by
      intro p q h1 h2 h3
      by_cases hq : q = p + k
      · subst hq
        rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.2 (by omega))
          fun i _ hi => he₂ i _ _ (by omega), he₁ p h3, sub_self]
      · rw [h0 p q h1 (by omega) h3, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ => he₂ i _ _ (by omega)
    have hlin : ∀ p q, ∑ i ∈ range n, ∑ l ∈ Ioo p q, (μ (a p l) (e i l q) + μ (e i p l) (b l q)) =
        ∑ l ∈ Ioo p q, (μ (a p l) (∑ i ∈ range n, e i l q) +
          μ (∑ i ∈ range n, e i p l) (b l q)) := by
      intro p q
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_add_distrib, map_sum, map_sum, LinearMap.sum_apply]
    have hsub : ∀ p q, ∑ l ∈ Ioo p q, (μ (a p l) (d l q - ∑ i ∈ range n, e i l q) +
        μ (d p l - ∑ i ∈ range n, e i p l) (b l q)) =
        ∑ l ∈ Ioo p q, (μ (a p l) (d l q) + μ (d p l) (b l q)) -
          ∑ i ∈ range n, ∑ l ∈ Ioo p q, (μ (a p l) (e i l q) + μ (e i p l) (b l q)) := by
      intro p q
      rw [hlin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, map_sub, LinearMap.sub_apply]
      abel
    obtain ⟨x, hx⟩ := ih (k + 1) (by omega) (by omega)
      (fun p q => d p q - ∑ i ∈ range n, e i p q)
      (fun i hi => by
        rw [hdiag i (i + 1) (by omega) (by omega) (by omega)]
        exact B.zero_mem)
      (fun p q h1 h2 h3 => by
        rw [hsub, map_sub, map_sum, hd p q h1 h2 h3]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => he₃ i p q h1 h2)) hdiag
    refine ⟨x + ∑ i ∈ range n, e i 0 n, ?_⟩
    rw [map_add, hx, hsub, map_sum]
    rw [Finset.sum_congr rfl fun i _ => he₃ i 0 n hn le_rfl, sub_add_cancel]

end Systems

section Singular

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The coboundary of the product of two 1-cochains. -/
theorem coboundary_cup_one_one (x y : singularCochain X R 1) :
    singularCoboundary R X R 2 (cochainCup (LinearMap.mul R R) 1 1 x y) =
      cochainCup (LinearMap.mul R R) 2 1 (singularCoboundary R X R 1 x) y -
        cochainCup (LinearMap.mul R R) 1 2 x (singularCoboundary R X R 1 y) := by
  have h := singularCoboundary_cochainCupAux (LinearMap.mul R R) 1 1 x y
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- The coboundary of the product of a 0-cochain and a 1-cochain. -/
theorem coboundary_cup_zero_one (c : singularCochain X R 0) (y : singularCochain X R 1) :
    singularCoboundary R X R 1 (cochainCup (LinearMap.mul R R) 0 1 c y) =
      cochainCup (LinearMap.mul R R) 1 1 (singularCoboundary R X R 0 c) y +
        cochainCup (LinearMap.mul R R) 0 2 c (singularCoboundary R X R 1 y) := by
  have h := singularCoboundary_cochainCupAux (LinearMap.mul R R) 0 1 c y
  rw [pow_zero, one_smul] at h
  exact h

/-- The coboundary of the product of a 1-cochain and a 0-cochain. -/
theorem coboundary_cup_one_zero (x : singularCochain X R 1) (c : singularCochain X R 0) :
    singularCoboundary R X R 1 (cochainCup (LinearMap.mul R R) 1 0 x c) =
      cochainCup (LinearMap.mul R R) 2 0 (singularCoboundary R X R 1 x) c -
        cochainCup (LinearMap.mul R R) 1 1 x (singularCoboundary R X R 0 c) := by
  have h := singularCoboundary_cochainCupAux (LinearMap.mul R R) 1 0 x c
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- Associativity for three 1-cochains. -/
theorem cup_assoc_one_one_one (x y z : singularCochain X R 1) :
    cochainCup (LinearMap.mul R R) 2 1 (cochainCup (LinearMap.mul R R) 1 1 x y) z =
      cochainCup (LinearMap.mul R R) 1 2 x (cochainCup (LinearMap.mul R R) 1 1 y z) :=
  funext fun s => cochainCup_assoc _ _ _ _ (fun a b c => mul_assoc a b c) 1 1 1 x y z s

/-- Associativity for a 0-cochain and two 1-cochains after it. -/
theorem cup_assoc_zero_one_one (c : singularCochain X R 0) (y z : singularCochain X R 1) :
    cochainCup (LinearMap.mul R R) 1 1 (cochainCup (LinearMap.mul R R) 0 1 c y) z =
      cochainCup (LinearMap.mul R R) 0 2 c (cochainCup (LinearMap.mul R R) 1 1 y z) :=
  funext fun s => cochainCup_assoc _ _ _ _ (fun a b c => mul_assoc a b c) 0 1 1 c y z s

/-- Associativity for a 0-cochain between two 1-cochains. -/
theorem cup_assoc_one_zero_one (x : singularCochain X R 1) (c : singularCochain X R 0)
    (z : singularCochain X R 1) :
    cochainCup (LinearMap.mul R R) 1 1 (cochainCup (LinearMap.mul R R) 1 0 x c) z =
      cochainCup (LinearMap.mul R R) 1 1 x (cochainCup (LinearMap.mul R R) 0 1 c z) :=
  funext fun s => cochainCup_assoc _ _ _ _ (fun a b c => mul_assoc a b c) 1 0 1 x c z s

/-- Associativity for two 1-cochains and a 0-cochain after them. -/
theorem cup_assoc_one_one_zero (x y : singularCochain X R 1) (c : singularCochain X R 0) :
    cochainCup (LinearMap.mul R R) 2 0 (cochainCup (LinearMap.mul R R) 1 1 x y) c =
      cochainCup (LinearMap.mul R R) 1 1 x (cochainCup (LinearMap.mul R R) 1 0 y c) :=
  funext fun s => cochainCup_assoc _ _ _ _ (fun a b c => mul_assoc a b c) 1 1 0 x y c s

/-- The cochain that represents the Massey product of a defining system is a cocycle. -/
theorem coboundary_corner {k : ℕ} {a : ℕ → ℕ → singularCochain X R 1}
    (ha : ∀ i j, i < j → j ≤ k → ¬(i = 0 ∧ j = k) → singularCoboundary R X R 1 (a i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j)) :
    singularCoboundary R X R 2
      (∑ l ∈ Ioo 0 k, cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l k)) = 0 := by
  rw [map_sum]
  have h : ∀ l ∈ Ioo 0 k, singularCoboundary R X R 2
      (cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l k)) =
      ∑ j ∈ Ioo 0 l, cochainCup (LinearMap.mul R R) 1 2 (a 0 j)
        (cochainCup (LinearMap.mul R R) 1 1 (a j l) (a l k)) -
      ∑ j ∈ Ioo l k, cochainCup (LinearMap.mul R R) 1 2 (a 0 l)
        (cochainCup (LinearMap.mul R R) 1 1 (a l j) (a j k)) := by
    intro l hl
    rw [Finset.mem_Ioo] at hl
    rw [coboundary_cup_one_one, ha 0 l hl.1 hl.2.le (by omega), ha l k hl.2 le_rfl (by omega),
      map_sum, map_sum, LinearMap.sum_apply]
    simp only [cup_assoc_one_one_one]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_comm' fun l j => ?_
  simp only [Finset.mem_Ioo]
  omega

/-- If the Massey products of length less than `n` vanish, the last equation of a defining system of
fewer than `n` classes can be solved. -/
theorem exists_coboundary_eq_corner {n : ℕ}
    (hX : ∀ k, 1 < k → k < n → ∀ (v : Fin k → singularCohomologyB R X R 1) m,
      IsMasseyProduct v m → m = 0)
    (a : ℕ → ℕ → singularCochain X R 1) (k : ℕ) (hk : 1 < k) (hkn : k < n)
    (ha : ∀ i j, i < j → j ≤ k → ¬(i = 0 ∧ j = k) → singularCoboundary R X R 1 (a i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j)) :
    ∃ x, singularCoboundary R X R 1 x =
      ∑ l ∈ Ioo 0 k, cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l k) := by
  have hz : ∀ i : Fin k, a i (i + 1) ∈ singularCocyclesB R X R 1 := by
    intro i
    rw [mem_singularCocycles, ha i (i + 1) (by omega) (by omega) (by omega)]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_Ioo] at hl
    omega
  have h := hX k hk hkn (fun i => Submodule.Quotient.mk ⟨a i (i + 1), hz i⟩) (Submodule.Quotient.mk
    ⟨_, mem_singularCocycles.2 (coboundary_corner ha)⟩)
    ⟨a, fun i => ⟨⟨_, hz i⟩, rfl, rfl⟩, fun i j h1 => ha i j (by omega), _, rfl, rfl⟩
  exact mem_singularCoboundaries_succ.1 (singularCohomologyB.mk_eq_zero_iff.1 h)

/-- Two defining systems `a` and `b` of `n` classes and a 0-cochain `c`: the linear equation of the
differences of defining systems has a solution with entry `δ c` at the pair `(i, i + 1)` and no
other entry except at the pairs around it. -/
theorem exists_jump_one {n : ℕ} (a b : ℕ → ℕ → singularCochain X R 1)
    (ha : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) → singularCoboundary R X R 1 (a i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j))
    (hb : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) → singularCoboundary R X R 1 (b i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (b i l) (b l j))
    {i : ℕ} (hi : i + 1 ≤ n) (c : singularCochain X R 0) :
    ∃ e : ℕ → ℕ → singularCochain X R 1, e i (i + 1) = singularCoboundary R X R 0 c ∧
      (∀ p q, ¬(p ≤ i ∧ i + 1 ≤ q) → e p q = 0) ∧
      ∀ p q, p < q → q ≤ n → singularCoboundary R X R 1 (e p q) =
        ∑ l ∈ Ioo p q, (cochainCup (LinearMap.mul R R) 1 1 (a p l) (e l q) +
          cochainCup (LinearMap.mul R R) 1 1 (e p l) (b l q)) := by
  classical
  obtain ⟨e, he₀, he₁, he₂, he₃, he₄⟩ : ∃ e : ℕ → ℕ → singularCochain X R 1,
      (∀ p q, ¬(p ≤ i ∧ i + 1 ≤ q) → e p q = 0) ∧
      e i (i + 1) = singularCoboundary R X R 0 c ∧
      (∀ q, i + 1 < q → e i q = cochainCup (LinearMap.mul R R) 0 1 c (b (i + 1) q)) ∧
      (∀ p, p < i → e p (i + 1) = -cochainCup (LinearMap.mul R R) 1 0 (a p i) c) ∧
      ∀ p q, p < i → i + 1 < q → e p q = 0 := by
    refine ⟨fun p q => if p = i then (if q = i + 1 then singularCoboundary R X R 0 c else
      if i + 1 < q then cochainCup (LinearMap.mul R R) 0 1 c (b (i + 1) q) else 0) else
      if p < i ∧ q = i + 1 then -cochainCup (LinearMap.mul R R) 1 0 (a p i) c else 0,
      fun p q h => ?_, by simp, fun q h => ?_, fun p h => ?_, fun p q h h' => ?_⟩
    · beta_reduce
      split_ifs <;> first | rfl | omega
    · beta_reduce
      rw [if_pos rfl, if_neg (by omega), if_pos h]
    · beta_reduce
      rw [if_neg (by omega), if_pos (by omega)]
    · beta_reduce
      rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨e, he₁, he₀, fun p q hpq hq => ?_⟩
  by_cases h : p ≤ i ∧ i + 1 ≤ q
  · obtain rfl | hp := h.1.eq_or_lt
    · obtain rfl | hq' := h.2.eq_or_lt
      · rw [he₁, singularCoboundary_singularCoboundary]
        refine (Finset.sum_eq_zero fun l hl => ?_).symm
        rw [Finset.mem_Ioo] at hl
        omega
      · rw [he₂ q hq', coboundary_cup_zero_one, hb (p + 1) q hq' hq (by omega), map_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_Ioo.2 ⟨p.lt_succ_self, hq'⟩)]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr (Finset.ext fun l => ?_) fun l hl => ?_)
        · rw [he₀ (p + 1) q (by omega), he₁, map_zero]
          exact (zero_add _).symm
        · rw [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_Ioo]
          omega
        · rw [Finset.mem_erase, Finset.mem_Ioo] at hl
          rw [he₀ l q (by omega), he₂ l (by omega), map_zero, cup_assoc_zero_one_one]
          exact (zero_add _).symm
    · obtain rfl | hq' := h.2.eq_or_lt
      · rw [he₃ p hp, map_neg, coboundary_cup_one_zero, ha p i hp (by omega) (by omega), map_sum,
          LinearMap.sum_apply, neg_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib,
          ← Finset.add_sum_erase _ _ (Finset.mem_Ioo.2 ⟨hp, i.lt_succ_self⟩)]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr (Finset.ext fun l => ?_) fun l hl => ?_)
        · rw [he₁, he₀ p i (by omega), map_zero, LinearMap.zero_apply]
          exact (add_zero _).symm
        · rw [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_Ioo]
          omega
        · rw [Finset.mem_erase, Finset.mem_Ioo] at hl
          rw [he₃ l (by omega), he₀ p l (by omega), map_zero, LinearMap.zero_apply, map_neg,
            cup_assoc_one_one_zero]
          exact (add_zero _).symm
      · rw [he₄ p q hp hq', map_zero, Finset.sum_eq_add_of_mem i (i + 1)
          (Finset.mem_Ioo.2 ⟨hp, by omega⟩) (Finset.mem_Ioo.2 ⟨by omega, hq'⟩) (by omega)
          fun l hl hne => ?_]
        · rw [he₂ q hq', he₀ p i (by omega), he₀ (i + 1) q (by omega), he₃ p hp, map_zero,
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, cup_assoc_one_zero_one]
          abel
        · rw [Finset.mem_Ioo] at hl
          have h1 : e l q = 0 := by
            by_cases hl' : l < i
            · exact he₄ l q hl' hq'
            · exact he₀ l q (by omega)
          have h2 : e p l = 0 := by
            by_cases hl' : l ≤ i
            · exact he₀ p l (by omega)
            · exact he₄ p l hp (by omega)
          rw [h1, h2, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  · rw [he₀ p q h, map_zero]
    refine (Finset.sum_eq_zero fun l hl => ?_).symm
    rw [Finset.mem_Ioo] at hl
    rw [he₀ l q (by omega), he₀ p l (by omega), map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- If the Massey products of length less than `n` vanish, at most one class belongs to the Massey
product of `n` classes. -/
theorem eq_of_isMasseyProduct {n : ℕ} (hn : 1 < n)
    (hX : ∀ k, 1 < k → k < n → ∀ (v : Fin k → singularCohomologyB R X R 1) m,
      IsMasseyProduct v m → m = 0)
    {u : Fin n → singularCohomologyB R X R 1} {m m' : singularCohomologyB R X R 2}
    (hm : IsMasseyProduct u m) (hm' : IsMasseyProduct u m') : m = m' := by
  obtain ⟨a, ha₁, ha, s, hs, rfl⟩ := hm
  obtain ⟨b, hb₁, hb, t, ht, rfl⟩ := hm'
  have hc : ∀ c : ℕ → ℕ → singularCochain X R 1, (∀ i : Fin n, ∃ γ : singularCocyclesB R X R 1,
      (γ : singularCochain X R 1) = c i (i + 1) ∧ Submodule.Quotient.mk γ = u i) →
      (∀ i j, i + 1 < j → j ≤ n → ¬(i = 0 ∧ j = n) → singularCoboundary R X R 1 (c i j) =
        ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (c i l) (c l j)) →
      ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) → singularCoboundary R X R 1 (c i j) =
        ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (c i l) (c l j) := by
    intro c hc₁ hc i j hij hj hne
    obtain rfl | h := (Nat.succ_le_of_lt hij).eq_or_lt
    · obtain ⟨γ, hγ, -⟩ := hc₁ ⟨i, by omega⟩
      rw [← hγ, mem_singularCocycles.1 γ.2]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      rw [Finset.mem_Ioo] at hl
      omega
    · exact hc i j h hj hne
  replace ha := hc a ha₁ ha
  replace hb := hc b hb₁ hb
  have hdiff : ∀ i j, ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j) -
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (b i l) (b l j) =
      ∑ l ∈ Ioo i j, (cochainCup (LinearMap.mul R R) 1 1 (b i l) (a l j - b l j) +
        cochainCup (LinearMap.mul R R) 1 1 (a i l - b i l) (a l j)) := by
    intro i j
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  obtain ⟨x, hx⟩ := exists_primitive_of_linear (singularCoboundary R X R 1)
    (cochainCup (LinearMap.mul R R) 1 1) (n := n) (by omega) (singularCoboundariesB R X R 1) b a
    (fun i k h1 h2 h3 z hz hB => by
      obtain rfl | h := (Nat.succ_le_of_lt h1).eq_or_lt
      · obtain ⟨c, rfl⟩ := mem_singularCoboundaries_succ.1 (hB rfl)
        exact exists_jump_one b a hb ha h3 c
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact exists_jump _ _ (exists_coboundary_eq_corner hX) b a hb ha (by omega) h3
          (by omega) hz)
    (fun i j => a i j - b i j) (fun i hi => by
      obtain ⟨α, hα, hαu⟩ := ha₁ ⟨i, hi⟩
      obtain ⟨β, hβ, hβu⟩ := hb₁ ⟨i, hi⟩
      have := singularCohomologyB.mk_eq_mk_iff.1 (hαu.trans hβu.symm)
      rwa [hα, hβ] at this) fun i j h1 h2 h3 => by
      rw [map_sub, ha i j h1 h2 h3, hb i j h1 h2 h3, hdiff]
  refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ.2 ⟨x, ?_⟩)
  rw [hx, hs, ht, hdiff]

/-- If the Massey products of length less than `n` vanish, then for any number of classes there are
cochains that solve the equations of a defining system for all pairs `i < j < i + n`. -/
theorem exists_system {n N : ℕ}
    (hX : ∀ k, 1 < k → k < n → ∀ (v : Fin k → singularCohomologyB R X R 1) m,
      IsMasseyProduct v m → m = 0)
    (u : Fin N → singularCohomologyB R X R 1) :
    ∃ a : ℕ → ℕ → singularCochain X R 1,
      (∀ i : Fin N, ∃ α : singularCocyclesB R X R 1,
        (α : singularCochain X R 1) = a i (i + 1) ∧ Submodule.Quotient.mk α = u i) ∧
      ∀ i j, i < j → j ≤ N → j < i + n → singularCoboundary R X R 1 (a i j) =
        ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j) := by
  classical
  choose α hα using fun i => singularCohomologyB.exists_mk_eq (u i)
  obtain ⟨a, ha₁, ha⟩ := exists_extension _ _ (exists_coboundary_eq_corner hX) N
    (fun i j => j = i + 1) (fun i _ => if h : i < N then (α ⟨i, h⟩).1 else 0)
    (fun i j i' j' h1 h2 h3 h4 => by omega) (fun _ _ => rfl) (fun i j h1 h2 h3 => by
      subst h3
      rw [dif_pos (by omega), mem_singularCocycles.1 (α ⟨i, by omega⟩).2]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      rw [Finset.mem_Ioo] at hl
      omega)
  refine ⟨a, fun i => ⟨α i, ?_, hα i⟩, ha⟩
  rw [ha₁ i (i + 1) (by omega) (by omega) rfl, dif_pos i.2]

/-- If the Massey products of length less than `n` vanish, the Massey product of any `n` classes of
degree one is defined and is a single class. -/
theorem existsUnique_isMasseyProduct {n : ℕ} (hn : 1 < n)
    (hX : ∀ k, 1 < k → k < n → ∀ (v : Fin k → singularCohomologyB R X R 1) m,
      IsMasseyProduct v m → m = 0)
    (u : Fin n → singularCohomologyB R X R 1) : ∃! m, IsMasseyProduct u m := by
  obtain ⟨a, ha₁, ha⟩ := exists_system hX u
  replace ha : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) → singularCoboundary R X R 1 (a i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j) :=
    fun i j h1 h2 h3 => ha i j h1 h2 (by omega)
  exact ⟨Submodule.Quotient.mk ⟨_, mem_singularCocycles.2 (coboundary_corner ha)⟩,
    ⟨a, ha₁, fun i j h => ha i j (by omega), _, rfl, rfl⟩,
    fun m hm => eq_of_isMasseyProduct hn hX hm
      ⟨a, ha₁, fun i j h => ha i j (by omega), _, rfl, rfl⟩⟩

/-- The cochain whose coboundary is the difference of `a 0 1 ⌣ ⟨a 1 2, …, a n (n + 1)⟩` and
`⟨a 0 1, …, a (n - 1) n⟩ ⌣ a n (n + 1)`, for cochains that solve the equations of a defining system
for all pairs `i < j < i + n`. -/
theorem coboundary_sum_eq {n : ℕ} (hn : 1 < n) {a : ℕ → ℕ → singularCochain X R 1}
    (ha : ∀ i j, i < j → j ≤ n + 1 → j < i + n → singularCoboundary R X R 1 (a i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j)) :
    singularCoboundary R X R 2
        (∑ l ∈ Ioo 1 n, cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l (n + 1))) =
      cochainCup (LinearMap.mul R R) 1 2 (a 0 1)
          (∑ l ∈ Ioo 1 (n + 1), cochainCup (LinearMap.mul R R) 1 1 (a 1 l) (a l (n + 1))) -
        cochainCup (LinearMap.mul R R) 2 1
          (∑ l ∈ Ioo 0 n, cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l n)) (a n (n + 1)) := by
  have h : ∀ l ∈ Ioo 1 n, singularCoboundary R X R 2
      (cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l (n + 1))) =
      ∑ j ∈ Ioo 0 l, cochainCup (LinearMap.mul R R) 1 2 (a 0 j)
        (cochainCup (LinearMap.mul R R) 1 1 (a j l) (a l (n + 1))) -
      ∑ j ∈ Ioo l (n + 1), cochainCup (LinearMap.mul R R) 1 2 (a 0 l)
        (cochainCup (LinearMap.mul R R) 1 1 (a l j) (a j (n + 1))) := by
    intro l hl
    rw [Finset.mem_Ioo] at hl
    rw [coboundary_cup_one_one, ha 0 l (by omega) (by omega) (by omega),
      ha l (n + 1) (by omega) le_rfl (by omega), map_sum, map_sum, LinearMap.sum_apply]
    simp only [cup_assoc_one_one_one]
  rw [map_sum, Finset.sum_congr rfl h, Finset.sum_sub_distrib, map_sum, map_sum,
    LinearMap.sum_apply, sub_eq_sub_iff_add_eq_add]
  simp only [cup_assoc_one_one_one]
  exact sum_triangle hn fun j l => cochainCup (LinearMap.mul R R) 1 2 (a 0 j)
    (cochainCup (LinearMap.mul R R) 1 1 (a j l) (a l (n + 1)))

/-- Massey products are cyclic: if the Massey products of length less than `n` vanish, then
`u 0 ⌣ ⟨u 1, …, u n⟩ = ⟨u 0, …, u (n - 1)⟩ ⌣ u n` for any `n + 1` classes of degree one. -/
theorem cup_eq_cup {n : ℕ} (hn : 1 < n)
    (hX : ∀ k, 1 < k → k < n → ∀ (v : Fin k → singularCohomologyB R X R 1) m,
      IsMasseyProduct v m → m = 0)
    (u : Fin (n + 1) → singularCohomologyB R X R 1) {m m' : singularCohomologyB R X R 2}
    (hm : IsMasseyProduct (fun i : Fin n => u i.castSucc) m)
    (hm' : IsMasseyProduct (fun i : Fin n => u i.succ) m') :
    cupProductB (LinearMap.mul R R) (u 0) m' =
      cupProductB (LinearMap.mul R R) m (u (Fin.last n)) := by
  obtain ⟨a, ha₁, ha⟩ := exists_system hX u
  have h₁ : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) → singularCoboundary R X R 1 (a i j) =
      ∑ l ∈ Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j) :=
    fun i j h1 h2 h3 => ha i j h1 (by omega) (by omega)
  have hs : ∀ i j, ∑ l ∈ Ioo (i + 1) (j + 1),
      cochainCup (LinearMap.mul R R) 1 1 (a (i + 1) l) (a l (j + 1)) =
      ∑ l ∈ Ioo i j,
        cochainCup (LinearMap.mul R R) 1 1 (a (i + 1) (l + 1)) (a (l + 1) (j + 1)) := by
    intro i j
    rw [← Finset.map_add_right_Ioo, Finset.sum_map]
    rfl
  have h₂ : ∀ i j, i < j → j ≤ n → ¬(i = 0 ∧ j = n) →
      singularCoboundary R X R 1 (a (i + 1) (j + 1)) = ∑ l ∈ Ioo i j,
        cochainCup (LinearMap.mul R R) 1 1 (a (i + 1) (l + 1)) (a (l + 1) (j + 1)) :=
    fun i j h1 h2 h3 => (ha (i + 1) (j + 1) (by omega) (by omega) (by omega)).trans (hs i j)
  obtain rfl := eq_of_isMasseyProduct hn hX hm
    ⟨a, fun i => ha₁ i.castSucc, fun i j h => h₁ i j (by omega),
      ⟨_, mem_singularCocycles.2 (coboundary_corner h₁)⟩, rfl, rfl⟩
  obtain rfl := eq_of_isMasseyProduct hn hX hm'
    ⟨fun i j => a (i + 1) (j + 1), fun i => ha₁ i.succ, fun i j h => h₂ i j (by omega),
      ⟨_, mem_singularCocycles.2 (coboundary_corner h₂)⟩, rfl, rfl⟩
  obtain ⟨α, hα, hαu⟩ := ha₁ 0
  obtain ⟨β, hβ, hβu⟩ := ha₁ (Fin.last n)
  rw [← hαu, ← hβu]
  refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ.2 ⟨_,
    (coboundary_sum_eq hn ha).trans ?_⟩)
  rw [show a 0 1 = α from hα.symm, show a n (n + 1) = β from hβ.symm, hs 0 n]

end Singular

end Checks.MasseyProduct
