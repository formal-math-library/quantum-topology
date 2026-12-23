/-
The exponential of a locally nilpotent endomorphism.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The exponential of a locally nilpotent endomorphism

An endomorphism `D` of a vector space over a field of characteristic zero such that every vector is
killed by a power of `D` has an exponential, an automorphism.  If a bilinear map `B` intertwines
three endomorphisms by the Leibniz rule then the truncated exponentials intertwine it up to the
terms of high total degree.

## Main definitions

* `Module.End.truncExp`: the truncated exponential.
* `Module.End.locExp`: the exponential of a locally nilpotent endomorphism.

## Main results

* `Module.End.truncExp_bilin_sub_mem`: the truncated exponentials and a Leibniz rule.
* `Module.End.locExpEquiv`: the exponential is an automorphism.
-/

open Finset

noncomputable section

/-- The sum over the square `[0, I) × [0, I)` and the sum over the triangle `i + j < I` differ by
terms with `I ≤ i + j`. -/
theorem Finset.sum_range_sum_range_sub_mem {R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    (S : Submodule R W) (F : ℕ → ℕ → W) (I : ℕ)
    (h : ∀ i j, i < I → j < I → I ≤ i + j → F i j ∈ S) :
    (∑ i ∈ range I, ∑ j ∈ range I, F i j) -
      ∑ n ∈ range I, ∑ ij ∈ antidiagonal n, F ij.1 ij.2 ∈ S := by
  have h1 : ∑ n ∈ range I, ∑ ij ∈ antidiagonal n, F ij.1 ij.2 =
      ∑ p ∈ (range I ×ˢ range I).filter (fun p => p.1 + p.2 < I), F p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      fun _ _ => rfl
    · rintro ⟨n, i, j⟩ hx
      simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
      simp only [mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨i, j⟩ hp
      simp only [mem_filter, mem_product, mem_range] at hp
      simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal, and_true]
      omega
    · rintro ⟨n, i, j⟩ hx
      simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨-, rfl⟩ := hx
      rfl
  rw [← Finset.sum_product', h1, ← Finset.sum_filter_add_sum_filter_not (range I ×ˢ range I)
    (fun p => p.1 + p.2 < I), add_sub_cancel_left]
  refine sum_mem fun p hp => ?_
  simp only [mem_filter, mem_product, mem_range, not_lt] at hp
  exact h _ _ hp.1.1 hp.1.2 hp.2

namespace Module.End

variable {k V A W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W]

/-- The iterates of the Leibniz rule for a bilinear map. -/
theorem pow_bilin (B : A →ₗ[k] V →ₗ[k] W) {DA : Module.End k A} {DV : Module.End k V}
    {DW : Module.End k W} (h : ∀ a v, DW (B a v) = B (DA a) v + B a (DV v)) (a : A) (v : V) :
    ∀ n, (DW ^ n) (B a v) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • B ((DA ^ ij.1) a) ((DV ^ ij.2) v) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => B ((DA ^ i) a) ((DV ^ j) v)) n, pow_succ', Module.End.mul_apply, ih, map_sum]
    simp only [map_nsmul, h, nsmul_add, Finset.sum_add_distrib, pow_succ', Module.End.mul_apply]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add (hij.symm.trans rfl)]

/-- The exponential of an endomorphism truncated before the power `I`. -/
def truncExp (D : Module.End k V) (I : ℕ) : Module.End k V :=
  ∑ n ∈ range I, (n.factorial : k)⁻¹ • D ^ n

/-- The value of a truncated exponential. -/
theorem truncExp_apply (D : Module.End k V) (I : ℕ) (v : V) :
    truncExp D I v = ∑ n ∈ range I, (n.factorial : k)⁻¹ • (D ^ n) v := by
  simp [truncExp, LinearMap.sum_apply]

variable [CharZero k]

/-- The binomial coefficient in terms of inverse factorials. -/
theorem inv_factorial_mul_choose {n i j : ℕ} (h : i + j = n) :
    (n.factorial : k)⁻¹ * (n.choose i : k) = (i.factorial : k)⁻¹ * (j.factorial : k)⁻¹ := by
  subst h
  have h1 : ((i + j).choose i : k) * i.factorial * j.factorial = (i + j).factorial := by
    have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [add_tsub_cancel_left] at h0
    exact_mod_cast h0
  have h2 := fun m : ℕ => (Nat.cast_ne_zero (R := k)).2 (Nat.factorial_ne_zero m)
  field_simp [h2]
  linear_combination h1

/-- Truncated exponentials intertwine a bilinear map with the Leibniz rule up to the terms of
high total degree. -/
theorem truncExp_bilin_sub_mem (B : A →ₗ[k] V →ₗ[k] W) {DA : Module.End k A}
    {DV : Module.End k V} {DW : Module.End k W}
    (h : ∀ a v, DW (B a v) = B (DA a) v + B a (DV v)) (a : A) (v : V) (S : Submodule k W)
    (I : ℕ) (hS : ∀ i j, I ≤ i + j → B ((DA ^ i) a) ((DV ^ j) v) ∈ S) :
    B (truncExp DA I a) (truncExp DV I v) - truncExp DW I (B a v) ∈ S := by
  have h2 : truncExp DW I (B a v) = ∑ n ∈ range I, ∑ ij ∈ antidiagonal n,
      ((ij.1.factorial : k)⁻¹ * (ij.2.factorial : k)⁻¹) •
        B ((DA ^ ij.1) a) ((DV ^ ij.2) v) := by
    rw [truncExp_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_bilin B h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_factorial_mul_choose (HasAntidiagonal.mem_antidiagonal.1 hij)]
  have h3 : B (truncExp DA I a) (truncExp DV I v) = ∑ i ∈ range I, ∑ j ∈ range I,
      ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) • B ((DA ^ i) a) ((DV ^ j) v) := by
    simp only [truncExp_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  rw [h2, h3]
  exact Finset.sum_range_sum_range_sub_mem S _ I fun i j _ _ hij => S.smul_mem _ (hS i j hij)

variable {D : Module.End k V}

/-- The exponential of a locally nilpotent endomorphism. -/
def locExp (D : Module.End k V) (hD : ∀ v, ∃ n, (D ^ n) v = 0) : Module.End k V where
  toFun v := ∑ᶠ n : ℕ, (n.factorial : k)⁻¹ • (D ^ n) v
  map_add' v w := by
    have hfin : ∀ u, (Function.support fun n : ℕ => (n.factorial : k)⁻¹ • (D ^ n) u).Finite :=
      fun u => by
        obtain ⟨N, hN⟩ := hD u
        refine (Set.finite_Iio N).subset fun n hn => Set.mem_Iio.2 (lt_of_not_ge fun h => hn ?_)
        simp [pow_map_zero_of_le h hN]
    rw [← finsum_add_distrib (hfin v) (hfin w)]
    simp
  map_smul' c v := by
    rw [RingHom.id_apply, smul_finsum]
    exact finsum_congr fun n => by rw [map_smul, smul_comm]

omit [CharZero k] in
/-- The exponential is a truncated exponential on each vector. -/
theorem locExp_apply_eq_truncExp (hD : ∀ v, ∃ n, (D ^ n) v = 0) {v : V} {N I : ℕ}
    (h : (D ^ N) v = 0) (hI : N ≤ I) : locExp D hD v = truncExp D I v := by
  rw [truncExp_apply]
  refine finsum_eq_sum_of_support_subset _ fun n hn => Finset.mem_range.2 ?_
  refine lt_of_not_ge fun hIn => hn ?_
  simp [pow_map_zero_of_le (hI.trans hIn) h]

omit [CharZero k] in
/-- The opposite of a locally nilpotent endomorphism is locally nilpotent. -/
theorem exists_neg_pow_apply_eq_zero (hD : ∀ v, ∃ n, (D ^ n) v = 0) (v : V) :
    ∃ n, ((-D) ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := hD v
  exact ⟨n, by rw [neg_pow, Module.End.mul_apply, hn, map_zero]⟩

/-- The exponentials of opposite endomorphisms are inverse. -/
theorem locExp_locExp_neg (hD : ∀ v, ∃ n, (D ^ n) v = 0)
    (hD' : ∀ v, ∃ n, ((-D) ^ n) v = 0) (v : V) :
    locExp D hD (locExp (-D) hD' v) = v := by
  obtain ⟨N, hN⟩ := hD v
  set I := N + 1
  have hN' : ((-D) ^ N) v = 0 := by rw [neg_pow, Module.End.mul_apply, hN, map_zero]
  have hDneg : ∀ j, ((-D) ^ j) v = (-1 : k) ^ j • (D ^ j) v := fun j => by
    rw [← neg_one_smul k D, smul_pow, LinearMap.smul_apply]
  have hw : (D ^ N) (truncExp (-D) I v) = 0 := by
    rw [truncExp_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, hDneg, map_smul, ← Module.End.mul_apply, ← pow_add,
      pow_map_zero_of_le (Nat.le_add_right _ _) hN, smul_zero, smul_zero]
  rw [locExp_apply_eq_truncExp hD' hN' (Nat.le_succ N),
    locExp_apply_eq_truncExp hD hw (Nat.le_succ N)]
  have hd : truncExp D I (truncExp (-D) I v) = ∑ i ∈ range I, ∑ j ∈ range I,
      ((i.factorial : k)⁻¹ * ((j.factorial : k)⁻¹ * (-1) ^ j)) • (D ^ (i + j)) v := by
    simp only [truncExp_apply, map_sum, map_smul, hDneg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [pow_add, Module.End.mul_apply]; congr 1; ring
  rw [hd]
  rw [eq_of_sub_eq_zero ((Submodule.mem_bot k).1 (Finset.sum_range_sum_range_sub_mem ⊥
    (fun i j => ((i.factorial : k)⁻¹ * ((j.factorial : k)⁻¹ * (-1) ^ j)) • (D ^ (i + j)) v) I
    fun i j _ _ hij => by simp [pow_map_zero_of_le (le_trans (Nat.le_succ N) hij) hN]))]
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => ?_]
  · simp
  · rw [Finset.sum_congr rfl fun ij hij => by
      rw [HasAntidiagonal.mem_antidiagonal.1 hij, ← mul_assoc,
        ← inv_factorial_mul_choose (HasAntidiagonal.mem_antidiagonal.1 hij), mul_assoc],
      ← Finset.sum_smul, ← Finset.mul_sum]
    have h0 := (Commute.one_left (-1 : k)).add_pow' (n + 1)
    simp only [one_pow, one_mul, nsmul_eq_mul, add_neg_cancel, zero_pow (Nat.succ_ne_zero n)] at h0
    rw [← h0, mul_zero, zero_smul]

/-- The exponential of a locally nilpotent endomorphism is an automorphism. -/
def locExpEquiv (D : Module.End k V) (hD : ∀ v, ∃ n, (D ^ n) v = 0) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (locExp D hD) (locExp (-D) (exists_neg_pow_apply_eq_zero hD))
    (LinearMap.ext fun v => locExp_locExp_neg hD _ v)
    (LinearMap.ext fun v => by
      have h := locExp_locExp_neg (D := -D) (exists_neg_pow_apply_eq_zero hD)
        (by simpa only [neg_neg] using hD) v
      simpa only [neg_neg, LinearMap.comp_apply, LinearMap.id_apply] using h)

end Module.End
