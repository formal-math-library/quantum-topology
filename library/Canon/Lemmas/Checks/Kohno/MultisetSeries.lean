import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The generating series of the multisets of a given degree

For indices with positive degrees, `w d` of them in degree `d`, the numbers of multisets of a given
degree have the generating series `∏ (1 - X ^ d) ^ (-w d)`.

* `Checks.MultisetSeries.X_pow_dvd_mul_prod_sub_one`
-/

namespace Checks.MultisetSeries

open PowerSeries

variable {I : Type*} {deg : I → ℕ}

/-- The multisets of degree `n` with members in a finite set. -/
def multisets (deg : I → ℕ) (J : Finset I) (n : ℕ) : Set (Multiset I) :=
  {s | (∀ i ∈ s, i ∈ J) ∧ (s.map deg).sum = n}

/-- There are finitely many such multisets. -/
theorem finite_multisets {J : Finset I} (hJ : ∀ i ∈ J, deg i ≠ 0) (n : ℕ) :
    (multisets deg J n).Finite := by
  classical
  refine (Set.finite_Icc 0 (n • J.val)).subset fun s hs => ⟨bot_le, ?_⟩
  have hc : s.card ≤ n := by
    rw [← hs.2]
    calc s.card = (s.map fun _ => 1).sum := by simp
      _ ≤ (s.map deg).sum := Multiset.sum_map_le_sum_map _ _ fun i hi =>
          Nat.one_le_iff_ne_zero.mpr (hJ i (hs.1 i hi))
  refine Multiset.le_iff_count.mpr fun i => ?_
  by_cases hi : i ∈ s
  · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem J.nodup (hs.1 i hi), mul_one]
    exact (Multiset.count_le_card i s).trans hc
  · rw [Multiset.count_eq_zero_of_notMem hi]
    exact Nat.zero_le _

/-- A multiset with members in the larger set does not contain the new index, or it is the new index
together with a smaller multiset. -/
theorem ncard_multisets_insert [DecidableEq I] {i : I} {J : Finset I} (hi : i ∉ J)
    (hJ : ∀ j ∈ insert i J, deg j ≠ 0) (n : ℕ) :
    (multisets deg (insert i J) n).ncard = (multisets deg J n).ncard +
      if deg i ≤ n then (multisets deg (insert i J) (n - deg i)).ncard else 0 := by
  have h1 : multisets deg (insert i J) n = multisets deg J n ∪
      (i ::ₘ ·) '' {s | (∀ j ∈ s, j ∈ insert i J) ∧ deg i + (s.map deg).sum = n} := by
    ext s
    constructor
    · rintro ⟨hs, hn⟩
      by_cases his : i ∈ s
      · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem his
        exact .inr ⟨t, ⟨fun j hj => hs j (Multiset.mem_cons_of_mem hj), by simpa using hn⟩, rfl⟩
      · exact .inl ⟨fun j hj => (Finset.mem_insert.mp (hs j hj)).resolve_left
          fun h => his (h ▸ hj), hn⟩
    · rintro (⟨hs, hn⟩ | ⟨t, ⟨ht, hn⟩, rfl⟩)
      · exact ⟨fun j hj => Finset.mem_insert_of_mem (hs j hj), hn⟩
      · refine ⟨fun j hj => ?_, by simpa using hn⟩
        rcases Multiset.mem_cons.mp hj with rfl | hj
        · exact Finset.mem_insert_self _ _
        · exact ht j hj
  have h2 : {s | (∀ j ∈ s, j ∈ insert i J) ∧ deg i + (s.map deg).sum = n} =
      if deg i ≤ n then multisets deg (insert i J) (n - deg i) else ∅ := by
    split_ifs with h
    · ext s
      refine and_congr_right fun _ => ?_
      omega
    · refine Set.eq_empty_of_forall_notMem fun s hs => h ?_
      have := hs.2
      omega
  have h3 : ((i ::ₘ ·) ''
      {s | (∀ j ∈ s, j ∈ insert i J) ∧ deg i + (s.map deg).sum = n}).Finite := by
    rw [h2]
    split_ifs
    · exact (finite_multisets hJ _).image _
    · simp
  rw [h1, Set.ncard_union_eq ?_
    (finite_multisets (fun j hj => hJ j (Finset.mem_insert_of_mem hj)) n) h3,
    Set.ncard_image_of_injective _ fun _ _ => (Multiset.cons_inj_right i).mp, h2]
  · split_ifs <;> simp
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨hs, -⟩ ⟨t, -, rfl⟩
    exact hi (hs i (Multiset.mem_cons_self i t))

/-- The generating series of the multisets with members in a finite set. -/
theorem mk_ncard_mul_prod (J : Finset I) (hJ : ∀ i ∈ J, deg i ≠ 0) :
    (PowerSeries.mk fun n => ((multisets deg J n).ncard : ℤ)) * ∏ i ∈ J, (1 - X ^ deg i) = 1 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    ext n
    rw [Finset.prod_empty, mul_one, coeff_mk, coeff_one]
    split_ifs with h
    · rw [show multisets deg (∅ : Finset I) n = {0} from ?_, Set.ncard_singleton, Nat.cast_one]
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨by simp, by simp [h]⟩, fun s hs => ?_⟩
      exact Multiset.eq_zero_of_forall_notMem fun i hi => absurd (hs.1 i hi) (Finset.notMem_empty i)
    · rw [show multisets deg (∅ : Finset I) n = ∅ from ?_, Set.ncard_empty, Nat.cast_zero]
      refine Set.eq_empty_of_forall_notMem fun s hs => h ?_
      rw [← hs.2, Multiset.eq_zero_of_forall_notMem fun i hi =>
        absurd (hs.1 i hi) (Finset.notMem_empty i), Multiset.map_zero, Multiset.sum_zero]
  | insert i J hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    convert ih fun j hj => hJ j (Finset.mem_insert_of_mem hj) using 2
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_mk, coeff_mk,
      ncard_multisets_insert hi hJ]
    split_ifs <;> simp

/-- **The generating series of the multisets.** With `w d` indices in each degree `d > 0`, the
numbers of multisets of the degrees `0, 1, 2, …` are the coefficients of `∏ (1 - X ^ d) ^ (-w d)`,
up to every order. -/
theorem X_pow_dvd_mul_prod_sub_one {w : ℕ → ℕ} (h0 : w 0 = 0) (m : ℕ) :
    X ^ (m + 1) ∣ (PowerSeries.mk fun n =>
      (Nat.card {s : Multiset (Σ d, Fin (w d)) // (s.map Sigma.fst).sum = n} : ℤ)) *
        ∏ d ∈ Finset.Icc 1 m, (1 - X ^ d) ^ w d - 1 := by
  let J : Finset (Σ d, Fin (w d)) := (Finset.Icc 1 m).sigma fun _ => Finset.univ
  have hdeg : ∀ i : Σ d, Fin (w d), i.1 ≠ 0 := fun i h => (h0 ▸ h ▸ i.2 : Fin 0).elim0
  have h1 := mk_ncard_mul_prod J fun i _ => hdeg i
  rw [Finset.prod_sigma] at h1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  suffices h2 : X ^ (m + 1) ∣ (PowerSeries.mk fun n =>
      (Nat.card {s : Multiset (Σ d, Fin (w d)) // (s.map Sigma.fst).sum = n} : ℤ)) -
        PowerSeries.mk fun n => ((multisets Sigma.fst J n).ncard : ℤ) by
    have h3 := h2.mul_right (∏ d ∈ Finset.Icc 1 m, (1 - X ^ d) ^ w d)
    rwa [sub_mul, h1] at h3
  refine X_pow_dvd_iff.mpr fun n hn => ?_
  rw [map_sub, coeff_mk, coeff_mk, sub_eq_zero, Nat.cast_inj]
  refine congrArg Set.ncard (Set.ext fun s => ?_ : {s : Multiset (Σ d, Fin (w d)) |
    (s.map Sigma.fst).sum = n} = multisets Sigma.fst J n)
  refine ⟨fun h => ⟨fun i hi => ?_, h⟩, fun h => h.2⟩
  have h3 := Multiset.single_le_sum (s := s.map Sigma.fst) (fun _ _ => Nat.zero_le _) i.1
    (Multiset.mem_map_of_mem _ hi)
  have h4 : (s.map Sigma.fst).sum = n := h
  have h5 := hdeg i
  simp only [J, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

end Checks.MultisetSeries
