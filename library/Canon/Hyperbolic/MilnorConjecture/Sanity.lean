import Canon.Hyperbolic.MilnorConjecture
import Canon.Hyperbolic.MilnorRelations.Sanity
import Canon.Lemmas.Hyperbolic.KubertRelations.Generation
import Canon.Lemmas.Hyperbolic.KubertRelations.Independence
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for Milnor's conjecture on the values of the Lobachevsky function

The families `MilnorConjectureB.values N` are computed for `N = 3, 4, 5, 6`; for `N = 3, 4, 6`
they consist of one non-zero number, so that the conjecture is known for these integers, and the
conjecture is about `N = 5` and `N ≥ 7`.  For `N < 3` the family is empty.  The conjecture says
that no non-trivial rational combination of the values vanishes; for `N = 5` this fails with real
coefficients in place of rational ones, it implies that `Λ(π/5) / Λ(2π/5)` is irrational, which is
the first open case, and for `N = 8` it says that `Λ(π/8)` and `Λ(3π/8)` are independent.  For every
`N ≥ 3` it is equivalent to the first form `MilnorConjectureA N` of Milnor's conjecture.
-/

namespace Hyperbolic.MilnorConjectureSanity

open Real Hyperbolic Finsupp

/-! ### The families for small denominators -/

/-- `Λ(π/3)` is positive. -/
theorem lobachevsky_pi_div_three_pos : 0 < lobachevsky (π / 3) :=
  lt_trans (by norm_num) lobachevsky_pi_div_three_bounds.1

/-- `Λ(π/4)` is positive. -/
theorem lobachevsky_pi_div_four_pos : 0 < lobachevsky (π / 4) := by
  have h0 : 0 < π / 4 := by positivity
  have h1 : π / 4 ≤ 1 := by linarith [pi_le_four]
  have hb := (lobachevsky_bounds h0 h1).1
  have hlog : log (2 * (π / 4)) < 1 := by
    rw [show (1 : ℝ) = log (exp 1) from (log_exp 1).symm]
    refine log_lt_log (by positivity) ?_
    have := add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith [pi_lt_d2]
  have h5 : (π / 4) ^ 7 ≤ (π / 4) ^ 5 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have h3 : 0 < (π / 4) ^ 3 := by positivity
  have h5' : 0 < (π / 4) ^ 5 := by positivity
  nlinarith [mul_pos h0 (sub_pos.2 hlog)]

/-- For `N = 3` the family consists of the single number `Λ(π/3)`. -/
theorem range_values_three : Set.range (MilnorConjectureB.values 3) = {lobachevsky (π / 3)} := by
  ext x
  constructor
  · rintro ⟨⟨j, hj0, hj, -⟩, rfl⟩
    obtain rfl : j = 1 := by omega
    simp [MilnorConjectureB.values]
  · rintro rfl
    exact ⟨⟨1, by norm_num, by norm_num, by norm_num⟩, by simp [MilnorConjectureB.values]⟩

/-- For `N = 4` the family consists of the single number `Λ(π/4)`. -/
theorem range_values_four : Set.range (MilnorConjectureB.values 4) = {lobachevsky (π / 4)} := by
  ext x
  constructor
  · rintro ⟨⟨j, hj0, hj, -⟩, rfl⟩
    obtain rfl : j = 1 := by omega
    simp [MilnorConjectureB.values]
  · rintro rfl
    exact ⟨⟨1, by norm_num, by norm_num, by norm_num⟩, by simp [MilnorConjectureB.values]⟩

/-- For `N = 6` the family consists of the single number `Λ(π/6)`: the index `2` is left out,
as it is not prime to `6`. -/
theorem range_values_six : Set.range (MilnorConjectureB.values 6) = {lobachevsky (π / 6)} := by
  ext x
  constructor
  · rintro ⟨⟨j, hj0, hj, hc⟩, rfl⟩
    have hj2 : j ≠ 2 := by
      rintro rfl
      exact absurd hc (by decide)
    obtain rfl : j = 1 := by omega
    simp [MilnorConjectureB.values]
  · rintro rfl
    exact ⟨⟨1, by norm_num, by norm_num, by norm_num⟩, by simp [MilnorConjectureB.values]⟩

/-- For `N = 5` the family consists of the two numbers `Λ(π/5)` and `Λ(2π/5)`. -/
theorem range_values_five :
    Set.range (MilnorConjectureB.values 5) = {lobachevsky (π / 5), lobachevsky (2 * π / 5)} := by
  ext x
  constructor
  · rintro ⟨⟨j, hj0, hj, -⟩, rfl⟩
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · left
      simp [MilnorConjectureB.values]
    · right
      simp [MilnorConjectureB.values, mul_comm]
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by norm_num, by norm_num, by norm_num⟩,
        by simp [MilnorConjectureB.values]⟩
    · exact ⟨⟨2, by norm_num, by norm_num, by norm_num⟩,
        by simp [MilnorConjectureB.values, mul_comm]⟩

/-- A family of real numbers with at most one member is linearly independent over the rational
numbers as soon as its members are not zero. -/
theorem linearIndependent_of_range_eq_singleton {ι : Type*} {v : ι → ℝ} {a : ℝ}
    (hι : ∀ i j : ι, i = j) (hv : Set.range v = {a}) (ha : a ≠ 0) :
    LinearIndependent ℚ v := by
  have : Subsingleton ι := ⟨hι⟩
  refine (linearIndependent_subsingleton_index_iff v).2 fun i => ?_
  have : v i ∈ ({a} : Set ℝ) := hv ▸ Set.mem_range_self i
  rw [Set.mem_singleton_iff.1 this]
  exact ha

/-- The case `N = 3` of the conjecture holds: `Λ(π/3)` is not zero. -/
theorem linearIndependent_values_three :
    LinearIndependent ℚ (MilnorConjectureB.values 3) :=
  linearIndependent_of_range_eq_singleton
    (fun i j => Subtype.ext (by have := i.2; have := j.2; omega)) range_values_three
    lobachevsky_pi_div_three_pos.ne'

/-- The case `N = 4` of the conjecture holds: `Λ(π/4)` is not zero. -/
theorem linearIndependent_values_four :
    LinearIndependent ℚ (MilnorConjectureB.values 4) :=
  linearIndependent_of_range_eq_singleton
    (fun i j => Subtype.ext (by have := i.2; have := j.2; omega)) range_values_four
    lobachevsky_pi_div_four_pos.ne'

/-- The case `N = 6` of the conjecture holds: `Λ(π/6) = (3/2) Λ(π/3)` is not zero. -/
theorem linearIndependent_values_six :
    LinearIndependent ℚ (MilnorConjectureB.values 6) := by
  refine linearIndependent_of_range_eq_singleton (fun i j => Subtype.ext ?_)
    range_values_six ?_
  · have hi := i.2
    have hj := j.2
    have hi2 : i.1 ≠ 2 := fun h => absurd (h ▸ hi.2.2) (by decide)
    have hj2 : j.1 ≠ 2 := fun h => absurd (h ▸ hj.2.2) (by decide)
    omega
  · rw [lobachevsky_pi_div_six]
    exact (mul_pos (by norm_num) lobachevsky_pi_div_three_pos).ne'

/-! ### The conjecture -/

/-- The conjecture says what the source says: a combination with rational coefficients of the
numbers `Λ(πj/N)`, `0 < j < N/2` prime to `N`, vanishes only if all its coefficients vanish. -/
theorem milnorConjectureB_iff (N : ℕ) :
    MilnorConjectureB N ↔
      ∀ (s : Finset (MilnorConjectureB.Index N)) (c : MilnorConjectureB.Index N → ℚ),
        ∑ j ∈ s, (c j : ℝ) * lobachevsky (π * j.1 / N) = 0 → ∀ j ∈ s, c j = 0 := by
  simp only [MilnorConjectureB, linearIndependent_iff', MilnorConjectureB.values, Rat.smul_def]

/-- For `N < 3` the family is empty, so that nothing is asserted. -/
theorem isEmpty_index_of_lt_three {N : ℕ} (hN : N < 3) : IsEmpty (MilnorConjectureB.Index N) :=
  ⟨fun j => by have := j.2; omega⟩

/-- The conjecture is known for `N = 3`, `N = 4` and `N = 6`, because `Λ(π/3)`, `Λ(π/4)` and
`Λ(π/6)` are not zero. -/
theorem milnorConjectureB_three_four_six :
    MilnorConjectureB 3 ∧ MilnorConjectureB 4 ∧ MilnorConjectureB 6 :=
  ⟨linearIndependent_values_three, linearIndependent_values_four, linearIndependent_values_six⟩

/-- Two members with different indices of a linearly independent family are linearly
independent. -/
theorem LinearIndependent.pair_of_ne {K ι : Type*} [Field K] [Module K ℝ] {v : ι → ℝ}
    (hv : LinearIndependent K v) {a b : ι} (hab : a ≠ b) :
    ∀ s t : K, s • v a + t • v b = 0 → s = 0 ∧ t = 0 := by
  have hinj : Function.Injective ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hcomp : v ∘ ![a, b] = ![v a, v b] := by
    ext i
    fin_cases i <;> rfl
  have h := hv.comp ![a, b] hinj
  rwa [hcomp, LinearIndependent.pair_iff] at h

/-- The coefficients of the conjecture are rational: with real coefficients the family for
`N = 5` is linearly dependent, its two members being proportional over the real numbers. -/
theorem not_linearIndependent_real_values_five :
    ¬LinearIndependent ℝ (MilnorConjectureB.values 5) := by
  intro h5
  let a : MilnorConjectureB.Index 5 := ⟨1, by norm_num, by norm_num, by norm_num⟩
  let b : MilnorConjectureB.Index 5 := ⟨2, by norm_num, by norm_num, by norm_num⟩
  have hab : a ≠ b := fun hab => absurd (congrArg Subtype.val hab) (by norm_num [a, b])
  have hpair' := LinearIndependent.pair_of_ne h5 hab
  obtain ⟨hb0, ha0⟩ := hpair' (MilnorConjectureB.values 5 b) (-MilnorConjectureB.values 5 a)
    (by simp only [smul_eq_mul]; ring)
  obtain ⟨h10, -⟩ := hpair' 1 0 (by rw [neg_eq_zero.1 ha0]; simp)
  exact one_ne_zero h10

/-- The first open case: by the conjecture the quotient of `Λ(π/5)` by `Λ(2π/5)` is
irrational. -/
theorem irrational_five (h : MilnorConjectureB 5) :
    Irrational (lobachevsky (π / 5) / lobachevsky (2 * π / 5)) := by
  have h5 : LinearIndependent ℚ (MilnorConjectureB.values 5) := h
  let a : MilnorConjectureB.Index 5 := ⟨1, by norm_num, by norm_num, by norm_num⟩
  let b : MilnorConjectureB.Index 5 := ⟨2, by norm_num, by norm_num, by norm_num⟩
  have hva : MilnorConjectureB.values 5 a = lobachevsky (π / 5) := by
    simp [MilnorConjectureB.values, a]
  have hvb : MilnorConjectureB.values 5 b = lobachevsky (2 * π / 5) := by
    simp [MilnorConjectureB.values, b, mul_comm]
  have hb0 : lobachevsky (2 * π / 5) ≠ 0 := hvb ▸ h5.ne_zero b
  rintro ⟨q, hq⟩
  have hx : lobachevsky (π / 5) = q * lobachevsky (2 * π / 5) := by
    rw [hq, div_mul_cancel₀ _ hb0]
  have hab : a ≠ b := fun hab => absurd (congrArg Subtype.val hab) (by norm_num [a, b])
  have hpair := LinearIndependent.pair_of_ne h5 hab
  refine one_ne_zero (hpair 1 (-q) ?_).1
  rw [hva, hvb, Rat.smul_def, Rat.smul_def, hx]
  push_cast
  ring

/-- For `N = 8` the conjecture gives that `Λ(π/8)` and `Λ(3π/8)` are linearly independent over
the rational numbers; the index `2` is left out, as it is not prime to `8`. -/
theorem linearIndependent_eight (h : MilnorConjectureB 8) :
    LinearIndependent ℚ ![lobachevsky (π / 8), lobachevsky (3 * π / 8)] := by
  have h8 : LinearIndependent ℚ (MilnorConjectureB.values 8) := h
  let a : MilnorConjectureB.Index 8 := ⟨1, by norm_num, by norm_num, by norm_num⟩
  let b : MilnorConjectureB.Index 8 := ⟨3, by norm_num, by norm_num, by norm_num⟩
  have hva : MilnorConjectureB.values 8 a = lobachevsky (π / 8) := by
    simp [MilnorConjectureB.values, a]
  have hvb : MilnorConjectureB.values 8 b = lobachevsky (3 * π / 8) := by
    simp [MilnorConjectureB.values, b, mul_comm]
  have hab : a ≠ b := fun hab => absurd (congrArg Subtype.val hab) (by norm_num [a, b])
  rw [LinearIndependent.pair_iff, ← hva, ← hvb]
  exact LinearIndependent.pair_of_ne h8 hab

/-- The value `Λ(2π/8)`, which the family for `N = 8` leaves out, is a combination with
integral coefficients of the two members of the family, by the duplication formula. -/
theorem lobachevsky_two_mul_pi_div_eight :
    lobachevsky (2 * π / 8) = 2 * lobachevsky (π / 8) - 2 * lobachevsky (3 * π / 8) := by
  have h := lobachevsky_two_mul (π / 8)
  have h1 : 2 * (π / 8) = 2 * π / 8 := by ring
  have h2 : π / 8 + π / 2 = -(3 * π / 8) + π := by ring
  rw [h1, h2, lobachevsky_add_pi, lobachevsky_neg] at h
  linarith

/-! ### The first form of the conjecture -/

/-- For every denominator `N ≥ 3` the conjecture is equivalent to the first form (A) of Milnor's
conjecture for the same denominator: the formal relations express every symbol `[q]` whose
denominator divides `N` through the symbols `[j/N]` with `0 < j < N/2` prime to `N`, and leave these
independent. -/
theorem milnorConjectureA_iff_milnorConjectureB {N : ℕ} (hN : 3 ≤ N) :
    MilnorConjectureA N ↔ MilnorConjectureB N := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hval : ∀ j : MilnorConjectureB.Index N,
      MilnorConjectureA.eval (single ((j : ℚ) / N) 1) = MilnorConjectureB.values N j := fun j => by
    rw [MilnorRelationsSanity.eval_single, MilnorConjectureB.values, Rat.cast_one, one_mul]
    push_cast
    rw [mul_div_assoc]
  constructor
  · intro hA
    refine linearIndependent_iff'.2 fun s g hg => ?_
    have hx := hA (∑ j ∈ s, g j • single ((j : ℚ) / N) 1) (fun q hq => ?_) (by
      simpa only [map_sum, map_smul, hval] using hg)
    · have hind := KubertRelations.linearIndependent_mkQ_single
        (S := MilnorConjectureA.relations) (fun x hx => ?_) N
      · refine linearIndependent_iff'.1 hind s g ?_
        rw [← (Submodule.Quotient.mk_eq_zero _).2 hx, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul]
      · rcases hx with (hx | hx) | hx
        exacts [Or.inl hx, Or.inr (Or.inl hx), Or.inr (Or.inr hx)]
    · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by simpa only [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] using hq)
      have hjq : (j : ℚ) / N = q := by
        by_contra hne
        exact hj (by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero])
      have := Rat.den_dvd j N
      rw [← hjq]
      exact_mod_cast this
  · intro hB x hx hx0
    have hmem : x ∈ Submodule.span ℚ MilnorConjectureA.relations ⊔ Submodule.span ℚ
        (Set.range fun j : MilnorConjectureB.Index N => single ((j : ℚ) / N) (1 : ℚ)) := by
      rw [← x.sum_single]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [← mul_one (x q), ← smul_eq_mul, ← smul_single]
      refine Submodule.smul_mem _ _ ?_
      have hle : Submodule.span ℚ {y : ℚ →₀ ℚ | ∃ j : ℕ, 0 < j ∧ 2 * j < N ∧ j.Coprime N ∧
            y = single ((j : ℚ) / N) 1} ≤ Submodule.span ℚ
          (Set.range fun j : MilnorConjectureB.Index N => single ((j : ℚ) / N) (1 : ℚ)) :=
        Submodule.span_mono fun y ⟨j, h1, h2, h3, hy⟩ => ⟨⟨j, h1, h2, h3⟩, hy.symm⟩
      refine SetLike.le_def.1 (sup_le_sup_left hle _) (KubertRelations.single_mem_sup_span
        (fun q => Submodule.subset_span (Or.inl (Or.inl ⟨q, rfl⟩)))
        (fun q => Submodule.subset_span (Or.inl (Or.inr ⟨q, rfl⟩)))
        (fun n q hn => Submodule.subset_span (Or.inr ⟨n, q, by exact_mod_cast hn, by simp⟩))
        hN (hx q hq))
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
    have hy0 : MilnorConjectureA.eval y = 0 := MilnorRelationsSanity.span_relations_le_ker hy
    have hc : c = 0 := by
      refine linearIndependent_iff.1 hB c ?_
      rw [map_add, hy0, zero_add, Finsupp.sum, map_sum] at hx0
      rw [linearCombination_apply, Finsupp.sum]
      simpa only [map_smul, hval] using hx0
    simpa [hc] using hy

/-- Milnor's conjecture in its first form (A), for all rational multiples of `π`, is equivalent to
the conjecture (B) for all `N ≥ 3`. -/
theorem milnorConjectureA_zero_iff_forall :
    MilnorConjectureA 0 ↔ ∀ N : ℕ, 3 ≤ N → MilnorConjectureB N := by
  refine ⟨fun h N hN => (milnorConjectureA_iff_milnorConjectureB hN).1
    (MilnorRelationsSanity.milnorConjectureA_zero_iff_forall.1 h N (by omega)), fun h x _ => ?_⟩
  have hpos : 0 < ∏ q ∈ x.support, q.den := Finset.prod_pos fun q _ => q.pos
  have hN : 3 ≤ 3 * ∏ q ∈ x.support, q.den := by omega
  exact (milnorConjectureA_iff_milnorConjectureB hN).2 (h _ hN) x
    fun q hq => (Finset.dvd_prod_of_mem _ hq).mul_left 3

end Hyperbolic.MilnorConjectureSanity
