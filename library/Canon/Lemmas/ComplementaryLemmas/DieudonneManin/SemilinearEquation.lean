/-
Frobenius-semilinear equations over a complete ring with algebraically closed residue field.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Semilinear equations over a complete ring

Let `O` be a ring that is complete for the powers of an element `π`, with `O / π` an algebraically
closed field `k` of characteristic `p`, and let `τ` be an endomorphism of `O` that fixes `π` and
lifts the Frobenius of `k`. A map `y ↦ ∑ j ≤ n, b j * τ ^ j y` is surjective as soon as one of its
coefficients is a unit modulo `π`, and it has a zero that is a unit modulo `π` if moreover `b 0`
and another coefficient are units modulo `π`.

## Main results

* `ComplementaryLemmas.FrobeniusLift.exists_sum_eq`: surjectivity.
* `ComplementaryLemmas.FrobeniusLift.exists_sum_eq_zero`: a zero with non-zero residue.
-/

open Finset Polynomial

namespace ComplementaryLemmas

/-- A complete ring `O` with uniformiser `π`, residue field `k`, and an endomorphism `τ` that fixes
`π` and lifts the map `x ↦ x ^ p` of `k`. -/
structure FrobeniusLift (p : ℕ) (O k : Type*) [CommRing O] [Field k] where
  /-- The uniformiser. -/
  π : O
  /-- The residue map. -/
  res : O →+* k
  /-- The lift of the Frobenius. -/
  τ : O →+* O
  res_surjective : Function.Surjective res
  res_eq_zero_iff (x : O) : res x = 0 ↔ π ∣ x
  τ_π : τ π = π
  res_τ (x : O) : res (τ x) = res x ^ p
  complete : IsAdicComplete (Ideal.span {π}) O

/-- Over an algebraically closed field the additive polynomials are surjective. -/
theorem exists_additive_eq {k : Type*} [Field k] [IsAlgClosed k] {p n : ℕ} (hp : 1 < p)
    {c : ℕ → k} (hc : ∃ j ≤ n, c j ≠ 0) (a : k) :
    ∃ y : k, ∑ j ∈ range (n + 1), c j * y ^ p ^ j = a := by
  obtain ⟨j, hj, hcj⟩ := hc
  set F : k[X] := ∑ j ∈ range (n + 1), C (c j) * X ^ p ^ j - C a with hF
  have hcoeff : F.coeff (p ^ j) = c j := by
    rw [hF, coeff_sub, finsetSum_coeff, Finset.sum_eq_single_of_mem j (mem_range.2 (by omega)),
      coeff_C_mul, coeff_X_pow_self, mul_one, coeff_C_of_ne_zero (pow_ne_zero _ (by omega)),
      sub_zero]
    intro i _ hi
    rw [coeff_C_mul, coeff_X_pow, if_neg fun h => hi (Nat.pow_right_injective hp h).symm, mul_zero]
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root F fun h => by
    have := le_degree_of_ne_zero (hcoeff ▸ hcj : F.coeff (p ^ j) ≠ 0)
    rw [h] at this
    exact absurd this (not_le.2 (by exact_mod_cast pow_pos (by omega : 0 < p) j))
  refine ⟨y, ?_⟩
  have := hy.eq_zero
  rw [hF, eval_sub, eval_finsetSum, eval_C] at this
  simpa only [eval_mul, eval_C, eval_pow, eval_X] using sub_eq_zero.1 this

/-- An additive polynomial with a linear term and a term of higher degree has a non-zero root. -/
theorem exists_additive_eq_zero {k : Type*} [Field k] [IsAlgClosed k] {p n : ℕ} (hp : 1 < p)
    {c : ℕ → k} (h0 : c 0 ≠ 0) (hc : ∃ j ≤ n, 0 < j ∧ c j ≠ 0) :
    ∃ y : k, y ≠ 0 ∧ ∑ j ∈ range (n + 1), c j * y ^ p ^ j = 0 := by
  obtain ⟨j, hj, hj0, hcj⟩ := hc
  have hpos : ∀ i : ℕ, 0 < p ^ i := fun i => pow_pos (by omega) i
  set G : k[X] := ∑ j ∈ range (n + 1), C (c j) * X ^ (p ^ j - 1) with hG
  have hcoeff : ∀ i ≤ n, G.coeff (p ^ i - 1) = c i := fun i hi => by
    rw [hG, finsetSum_coeff, Finset.sum_eq_single_of_mem i (mem_range.2 (by omega)),
      coeff_C_mul, coeff_X_pow_self, mul_one]
    intro l _ hl
    rw [coeff_C_mul, coeff_X_pow, if_neg fun h => hl (Nat.pow_right_injective hp ?_).symm, mul_zero]
    have := hpos i
    have := hpos l
    show p ^ i = p ^ l
    omega
  have h1 : 1 < p ^ j := Nat.one_lt_pow hj0.ne' hp
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root G fun h => by
    have := le_degree_of_ne_zero (by rw [hcoeff j hj]; exact hcj : G.coeff (p ^ j - 1) ≠ 0)
    rw [h] at this
    exact absurd this (not_le.2 (by exact_mod_cast (by omega : 0 < p ^ j - 1)))
  refine ⟨y, ?_, ?_⟩
  · rintro rfl
    have h := hcoeff 0 (Nat.zero_le n)
    rw [pow_zero, Nat.sub_self, coeff_zero_eq_eval_zero, hy.eq_zero] at h
    exact h0 h.symm
  · have : y * G.eval y = ∑ j ∈ range (n + 1), c j * y ^ p ^ j := by
      rw [hG, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_left_comm, ← pow_succ', Nat.sub_add_cancel
        (hpos i)]
    rw [← this, hy.eq_zero, mul_zero]

namespace FrobeniusLift

variable {p : ℕ} {O k : Type*} [CommRing O] [Field k] (F : FrobeniusLift p O k)

/-- The powers of the lift of Frobenius fix `π`. -/
theorem τ_iterate_π (j : ℕ) : (F.τ ^ j) F.π = F.π := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, F.τ_π, ih]

/-- The powers of the lift of Frobenius lift the powers of the Frobenius. -/
theorem res_τ_iterate (j : ℕ) (x : O) : F.res ((F.τ ^ j) x) = F.res x ^ p ^ j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ih, F.res_τ, ← pow_mul, pow_succ']

/-- The semilinear map `y ↦ ∑ j ≤ n, b j * τ ^ j y`. -/
def sumMap (n : ℕ) (b : ℕ → O) : O →+ O :=
  ∑ j ∈ range (n + 1), (AddMonoidHom.mulLeft (b j)).comp ((F.τ ^ j : O →+* O) : O →+ O)

/-- The values of the semilinear map. -/
theorem sumMap_apply (n : ℕ) (b : ℕ → O) (y : O) :
    F.sumMap n b y = ∑ j ∈ range (n + 1), b j * (F.τ ^ j) y := by
  simp [sumMap, AddMonoidHom.finsetSum_apply]

/-- The semilinear map commutes with multiplication by powers of `π`. -/
theorem sumMap_pow_mul (n : ℕ) (b : ℕ → O) (m : ℕ) (y : O) :
    F.sumMap n b (F.π ^ m * y) = F.π ^ m * F.sumMap n b y := by
  simp only [sumMap_apply, map_mul, map_pow, F.τ_iterate_π, Finset.mul_sum, mul_left_comm]

/-- Modulo `π` the semilinear map is an additive polynomial. -/
theorem res_sumMap (n : ℕ) (b : ℕ → O) (y : O) :
    F.res (F.sumMap n b y) = ∑ j ∈ range (n + 1), F.res (b j) * F.res y ^ p ^ j := by
  simp only [sumMap_apply, map_sum, map_mul, F.res_τ_iterate]

variable [IsAlgClosed k]

/-- If a coefficient is a unit modulo `π`, the map `y ↦ ∑ j ≤ n, b j * τ ^ j y` is surjective. -/
theorem sumMap_surjective (hp : 1 < p) {n : ℕ} {b : ℕ → O} (hb : ∃ j ≤ n, F.res (b j) ≠ 0) :
    Function.Surjective (F.sumMap n b) := by
  have hstep : ∀ c : O, ∃ y d : O, c = F.sumMap n b y + F.π * d := fun c => by
    obtain ⟨η, hη⟩ := exists_additive_eq hp (c := fun j => F.res (b j)) hb (F.res c)
    obtain ⟨y, rfl⟩ := F.res_surjective η
    obtain ⟨d, hd⟩ := (F.res_eq_zero_iff (c - F.sumMap n b y)).1 (by
      rw [map_sub, res_sumMap, hη, sub_self])
    exact ⟨y, d, by rw [← hd, add_sub_cancel]⟩
  choose g h hgh using hstep
  intro c
  have _ := F.complete
  set S : ℕ → O := fun m => ∑ i ∈ range m, F.π ^ i * g (h^[i] c) with hS
  have hrem : ∀ m, c = F.sumMap n b (S m) + F.π ^ m * h^[m] c := fun m => by
    induction m with
    | zero => simp [hS]
    | succ m ih =>
      rw [show S (m + 1) = S m + F.π ^ m * g (h^[m] c) from Finset.sum_range_succ _ _, map_add,
        sumMap_pow_mul, Function.iterate_succ_apply']
      conv_lhs => rw [ih, hgh (h^[m] c)]
      ring
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {F.π}) (M := O) inferInstance (f := S)
    fun {m l} hml => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, hS, ← neg_sub, dvd_neg, ← Finset.sum_Ico_eq_sub _ hml]
      exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.mem_Ico.1 hi).1) _
  refine ⟨L, ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {F.π}) inferInstance _ fun m => ?_
  have hm := hL m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hm
  obtain ⟨d, hd⟩ := hm
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    show L = S m - F.π ^ m * d by rw [← hd]; ring, map_sub, sumMap_pow_mul]
  conv_rhs => rw [hrem m]
  exact ⟨-(F.sumMap n b d) - h^[m] c, by ring⟩

/-- If a coefficient is a unit modulo `π`, the equation `∑ j ≤ n, b j * τ ^ j y = c` is solvable. -/
theorem exists_sum_eq (hp : 1 < p) {n : ℕ} {b : ℕ → O} (hb : ∃ j ≤ n, F.res (b j) ≠ 0) (c : O) :
    ∃ y : O, ∑ j ∈ range (n + 1), b j * (F.τ ^ j) y = c := by
  obtain ⟨y, hy⟩ := F.sumMap_surjective hp hb c
  exact ⟨y, by rw [← sumMap_apply, hy]⟩

/-- An element with non-zero residue is a unit. -/
theorem isUnit_of_res_ne_zero (hp : 1 < p) {u : O} (hu : F.res u ≠ 0) : IsUnit u := by
  obtain ⟨y, hy⟩ := F.exists_sum_eq hp (n := 0) (b := fun _ => u) ⟨0, le_rfl, hu⟩ 1
  rw [zero_add, Finset.sum_range_one, pow_zero] at hy
  exact IsUnit.of_mul_eq_one _ hy

/-- If `b 0` and another coefficient are units modulo `π`, the equation
`∑ j ≤ n, b j * τ ^ j y = 0` has a solution that is a unit modulo `π`. -/
theorem exists_sum_eq_zero (hp : 1 < p) {n : ℕ} {b : ℕ → O} (h0 : F.res (b 0) ≠ 0)
    (hb : ∃ j ≤ n, 0 < j ∧ F.res (b j) ≠ 0) :
    ∃ y : O, F.res y ≠ 0 ∧ ∑ j ∈ range (n + 1), b j * (F.τ ^ j) y = 0 := by
  obtain ⟨η, hη, hsum⟩ := exists_additive_eq_zero hp (c := fun j => F.res (b j)) h0 hb
  obtain ⟨y, rfl⟩ := F.res_surjective η
  obtain ⟨d, hd⟩ := (F.res_eq_zero_iff (F.sumMap n b y)).1 (by rw [res_sumMap, hsum])
  obtain ⟨z, hz⟩ := F.sumMap_surjective hp ⟨0, Nat.zero_le n, h0⟩ d
  refine ⟨y - F.π * z, ?_, ?_⟩
  · rwa [map_sub, (F.res_eq_zero_iff _).2 (dvd_mul_right _ _), sub_zero]
  · have := F.sumMap_pow_mul n b 1 z
    rw [pow_one] at this
    rw [← sumMap_apply, map_sub, this, hz, hd, sub_self]

end FrobeniusLift

end ComplementaryLemmas
