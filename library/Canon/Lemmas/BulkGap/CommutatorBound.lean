/-
A bound on iterated commutators with a Hamiltonian of short range that is uniform in the volume.
-/
import Canon.Lemmas.BulkGap.CommutatorSeries
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Mathlib.Data.Nat.Choose.Sum

/-!
# Iterated commutators with short-range Hamiltonians

An interaction has short range here when its terms live on a bounded number of sites and a bounded
number of them meets each site.  Every commutator with the Hamiltonian of a volume then adds a
bounded number of sites to a local element, so the `n`-th commutator has norm at most `C K ^ n n!`,
with `K` independent of the element and both constants independent of the volume.

* `ComparisonTheorems.BulkGap.IsShortRange`: interactions of short range.
* `ComparisonTheorems.BulkGap.exists_isShortRange`: finite range in a metric with bounded balls.
* `ComparisonTheorems.BulkGap.norm_commutatorMap_pow_le`: the bound.
-/

open Quantum.Lattice Finset
open scoped Nat

namespace ComparisonTheorems.BulkGap

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Φ : ∀ X : Finset V, VolumeOp d X} {N : ℕ}

/-- The terms of `Φ` are on at most `N` sites, and at most `N` of them meet each site. -/
structure IsShortRange (Φ : ∀ X : Finset V, VolumeOp d X) (N : ℕ) : Prop where
  /-- The terms are on few sites. -/
  card_le : ∀ X, Φ X ≠ 0 → X.card ≤ N
  /-- Few terms meet a site. -/
  card_terms_le : ∀ (x : V) (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ Φ X ≠ 0) → S.card ≤ N

/-- An interaction of finite range has short range when the balls of each radius have a bounded
number of points. -/
theorem exists_isShortRange {V : Type*} [PseudoMetricSpace V] [DecidableEq V] {d : V → ℕ}
    {Φ : ∀ X : Finset V, VolumeOp d X}
    (hV : ∀ r : ℝ, ∃ N : ℕ, ∀ (x : V) (S : Finset V), (∀ y ∈ S, dist x y ≤ r) → S.card ≤ N)
    (hrange : ∃ R : ℝ, ∀ X : Finset V, (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ X = 0) :
    ∃ N, IsShortRange Φ N := by
  obtain ⟨R, hR⟩ := hrange
  obtain ⟨N, hN⟩ := hV R
  have hdist : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ R := fun X hX x hx y hy =>
    not_lt.1 fun h => hX (hR X ⟨x, hx, y, hy, h⟩)
  refine ⟨2 ^ N, fun X hX => ?_, fun x S hS => ?_⟩
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exact (hN x X (hdist X hX x hx)).trans Nat.lt_two_pow_self.le
  · calc S.card ≤ (S.biUnion id).powerset.card := card_le_card fun X hX =>
          mem_powerset.2 (subset_biUnion_of_mem id hX)
      _ = 2 ^ (S.biUnion id).card := card_powerset _
      _ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos (hN x _ fun y hy => by
          obtain ⟨X, hX, hy⟩ := mem_biUnion.1 hy
          exact hdist X (hS X hX).2 x (hS X hX).1 y hy)

/-- A product of growing factors, bounded by a factorial. -/
theorem prod_range_le {C : ℝ} (hC : 0 ≤ C) (m n : ℕ) :
    ∏ k ∈ range n, C * (m + k * N : ℝ) ≤ 2 ^ m * n ! * (2 * C * (N + 1)) ^ n := by
  calc ∏ k ∈ range n, C * (m + k * N : ℝ) ≤ ∏ k ∈ range n, (C * (N + 1)) * ((m + k : ℕ) : ℝ) := by
        refine prod_le_prod (fun k _ => by positivity) fun k _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC
        push_cast
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
          (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
            (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    _ = (C * (N + 1)) ^ n * (m.ascFactorial n : ℝ) := by
        rw [prod_mul_distrib, prod_const, card_range, Nat.ascFactorial_eq_prod_range]
        push_cast
        rfl
    _ ≤ (C * (N + 1)) ^ n * (n ! * 2 ^ (m + n) : ℕ) := by
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by positivity)
        rw [Nat.ascFactorial_eq_factorial_mul_choose']
        exact Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
    _ = 2 ^ m * n ! * (2 * C * (N + 1)) ^ n := by
        rw [mul_assoc 2 C, mul_pow 2]
        push_cast
        ring

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The commutator of a local element with the Hamiltonian of a volume is a sum of few terms. -/
theorem exists_commutatorMap_eq_sum (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N)
    (Λ X : Finset V) {a : A} (ha : a ∈ localRange ι X) :
    ∃ S : Finset (Finset V), S.card ≤ X.card * N ∧ (∀ Z ∈ S, Φ Z ≠ 0) ∧
      commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) a = ∑ Z ∈ S, commutatorMap (ι Z (Φ Z)) a := by
  classical
  refine ⟨Λ.powerset.filter fun Z => Φ Z ≠ 0 ∧ ¬ Disjoint Z X, ?_, fun Z hZ =>
    (mem_filter.1 hZ).2.1, ?_⟩
  · refine (card_le_card fun Z hZ => ?_).trans (card_biUnion_le_card_mul X
      (fun x => Λ.powerset.filter fun Z => x ∈ Z ∧ Φ Z ≠ 0) N fun x _ =>
        hΦ.card_terms_le x _ fun Z hZ => (mem_filter.1 hZ).2)
    obtain ⟨hΛ, h0, hd⟩ := mem_filter.1 hZ
    obtain ⟨x, hxZ, hxX⟩ := not_disjoint_iff.1 hd
    exact mem_biUnion.2 ⟨x, hxX, mem_filter.2 ⟨hΛ, hxZ, h0⟩⟩
  · obtain ⟨a, rfl⟩ := ha
    rw [sum_filter_of_ne fun Z _ hZ => ⟨fun h => hZ (by simp [h, commutatorMap_apply]),
      fun h => hZ (sub_eq_zero.2 (hι.commute_apply h _ _).eq)⟩]
    simp [hι.apply_volumeHamiltonian, commutatorMap_apply, sum_mul, mul_sum]

/-- **Iterated commutators.** The constant `K = 4 M N (N + 1)` of the bound `C K ^ n n!` depends on
the interaction alone, and `C` on the number of sites and the norm of the element. -/
theorem norm_commutatorMap_pow_le (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N) {M : ℝ}
    (hM : ∀ X, ‖Φ X‖ ≤ M) (Λ X : Finset V) {a : A} (ha : a ∈ localRange ι X) (n : ℕ) :
    ‖(commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) ^ n) a‖ ≤
      2 ^ X.card * n ! * (4 * M * N * (N + 1)) ^ n * ‖a‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  have h : ∀ (n m : ℕ) (X : Finset V) (a : A), a ∈ localRange ι X → X.card ≤ m →
      ‖(commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) ^ n) a‖ ≤
        (∏ k ∈ range n, 2 * M * N * (m + k * N : ℝ)) * ‖a‖ := by
    intro n
    induction n with
    | zero => intro m X a _ _; simp
    | succ n ih =>
      intro m X a ha hm
      obtain ⟨S, hS, hS0, hsum⟩ := exists_commutatorMap_eq_sum hι hΦ Λ X ha
      rw [pow_succ, mul_apply_eq_comp, hsum, map_sum]
      have hterm : ∀ Z ∈ S, ‖(commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) ^ n)
          (commutatorMap (ι Z (Φ Z)) a)‖ ≤
            (∏ k ∈ range n, 2 * M * N * ((m + N : ℕ) + k * N : ℝ)) * (2 * M * ‖a‖) := fun Z hZ => by
        refine (ih (m + N) (X ∪ Z) _ ?_ ((card_union_le X Z).trans
          (add_le_add hm (hΦ.card_le Z (hS0 Z hZ))))).trans
            (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => by positivity))
        · have h1 := hι.monotone_localRange (subset_union_left (s₁ := X) (s₂ := Z)) ha
          have h2 := hι.monotone_localRange (subset_union_right (s₁ := X) (s₂ := Z))
            (apply_mem_localRange Z (Φ Z))
          exact sub_mem (mul_mem h2 h1) (mul_mem h1 h2)
        · rw [commutatorMap_apply]
          have h3 : ‖ι Z (Φ Z)‖ ≤ M := (hι.norm_apply Z _).trans_le (hM Z)
          calc ‖ι Z (Φ Z) * a - a * ι Z (Φ Z)‖ ≤ ‖ι Z (Φ Z)‖ * ‖a‖ + ‖a‖ * ‖ι Z (Φ Z)‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            _ ≤ M * ‖a‖ + ‖a‖ * M := by gcongr
            _ = 2 * M * ‖a‖ := by ring
      refine (norm_sum_le_of_le S hterm).trans ?_
      have hcard : (S.card : ℝ) ≤ m * N := by exact_mod_cast hS.trans (Nat.mul_le_mul_right N hm)
      have hprod : ∏ k ∈ range n, 2 * M * N * (m + (k + 1 : ℕ) * N : ℝ) =
          ∏ k ∈ range n, 2 * M * N * ((m + N : ℕ) + k * N : ℝ) :=
        prod_congr rfl fun k _ => by push_cast; ring
      rw [sum_const, nsmul_eq_mul, prod_range_succ', hprod]
      calc _ ≤ (m * N : ℝ) * _ := mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (prod_nonneg fun k _ => by positivity) (by positivity))
        _ = _ := by push_cast; ring
  refine (h n _ X a ha le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg a))
  refine (prod_range_le (by positivity) _ n).trans (le_of_eq ?_)
  ring

end ComparisonTheorems.BulkGap
