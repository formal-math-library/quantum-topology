/-
Roots of units in the completions of a number field.
-/
import Canon.Lemmas.ComplementaryLemmas.Hecke.Level
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-!
# Roots of units in the completions of a number field

Near `1` every element of a completion of a number field is an `M`-th power. Some power of a unit at
a finite place has roots of arbitrarily large degree, because the units near `1` are divisible by
the integers prime to the residue characteristic.

* `ComplementaryLemmas.LocalPowers.exists_pow_eq_pow`: roots of large degree at a finite place.
* `ComplementaryLemmas.LocalPowers.exists_pow_eq_natCast`: roots of positive integers at an infinite place.
* `ComplementaryLemmas.LocalPowers.eventually_exists_pow_eq_finite`, `eventually_exists_pow_eq_infinite`:
  the powers form a neighbourhood of `1`.
-/

open IsDedekindDomain HeightOneSpectrum NumberField Filter
open scoped Topology WithZero

namespace ComplementaryLemmas.LocalPowers

section Normed

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Powers of an element of norm `1` are no further from `1` than the element. -/
theorem norm_pow_sub_one_le {x : K} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

/-- Raising to a power divisible in norm brings an element near `1` closer to `1`. -/
theorem norm_pow_sub_one_le_mul {x : K} (hx : ‖x‖ ≤ 1) (c : ℕ) :
    ‖x ^ c - 1‖ ≤ max ‖(c : K)‖ ‖x - 1‖ * ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h : ∑ i ∈ Finset.range c, x ^ i = (∑ i ∈ Finset.range c, (x ^ i - 1)) + c := by
    simp
  rw [h]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (le_max_left _ _))
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i _ => norm_pow_sub_one_le hx i).trans (le_max_right _ _)

/-- If `c` is small in norm, the powers `x ^ c ^ n` of an element `x` near `1` tend to `1`. -/
theorem norm_pow_pow_sub_one_le {x : K} (hx : ‖x‖ ≤ 1) (c n : ℕ) :
    ‖x ^ c ^ n - 1‖ ≤ max ‖(c : K)‖ ‖x - 1‖ ^ n * ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ‖x ^ c ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hx
    rw [pow_succ, pow_mul]
    refine (norm_pow_sub_one_le_mul h c).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul (max_le_max le_rfl (norm_pow_sub_one_le hx _)) ih (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg _))

/-- If the unit ball is compact and `c` is small in norm, an element near `1` is an `m`-th power for
every `m` prime to `c`. -/
theorem exists_pow_eq (hK : IsCompact (Metric.closedBall (0 : K) 1)) {c : ℕ} (hc : ‖(c : K)‖ < 1)
    (hc1 : 1 < c) {x : K} (hx : ‖x - 1‖ < 1) {m : ℕ} (hm : m.Coprime c) : ∃ y : K, y ^ m = x := by
  have hx1 : ‖x‖ ≤ 1 := by
    rw [show x = (x - 1) + 1 by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le (by simp))
  have hC : IsClosed ((fun y : K => y ^ m) '' Metric.closedBall 0 1) :=
    (hK.image (continuous_pow m)).isClosed
  suffices h : x ∈ closure ((fun y : K => y ^ m) '' Metric.closedBall 0 1) by
    rw [hC.closure_eq] at h
    obtain ⟨y, -, hy⟩ := h
    exact ⟨y, hy⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (max_lt hc hx)
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hm.pow_right (n + 1))
    (Nat.one_lt_pow n.succ_ne_zero hc1)
  have hab : m * a = 1 + c ^ (n + 1) * (m * a / c ^ (n + 1)) := by
    conv_lhs => rw [← Nat.mod_add_div (m * a) (c ^ (n + 1)), ha]
  refine ⟨x ^ (m * a), ⟨x ^ a, ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx1
  · beta_reduce
    rw [← pow_mul, mul_comm]
  · rw [dist_comm, dist_eq_norm, hab, pow_add, pow_one, pow_mul, ← mul_sub_one, norm_mul]
    have h1 : ‖x ^ c ^ (n + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hx1
    have h2 : 0 ≤ max ‖(c : K)‖ ‖x - 1‖ := le_max_of_le_left (norm_nonneg _)
    refine (mul_le_of_le_one_left (norm_nonneg _) hx1).trans_lt ?_
    refine ((norm_pow_sub_one_le h1 _).trans (norm_pow_pow_sub_one_le hx1 c _)).trans_lt ?_
    refine (mul_le_of_le_one_right (pow_nonneg h2 _) hx.le).trans_lt (lt_of_le_of_lt ?_ hn)
    exact pow_le_pow_of_le_one h2 (max_lt hc hx).le n.le_succ

omit [IsUltrametricDist K] in
/-- If the unit ball is compact, some power of an element of norm `1` is near `1`. -/
theorem exists_norm_pow_sub_one_lt (hK : IsCompact (Metric.closedBall (0 : K) 1)) {x : K}
    (hx : ‖x‖ = 1) : ∃ j : ℕ, 0 < j ∧ ‖x ^ j - 1‖ < 1 := by
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq (x := fun n => x ^ n) fun n => by
    simp [hx]
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq 1 one_pos
  refine ⟨φ (n + 1) - φ n, Nat.sub_pos_of_lt (hφ n.lt_succ_self), ?_⟩
  have h := hn (n + 1) n.le_succ
  rwa [dist_eq_norm, Function.comp_apply, Function.comp_apply,
    ← Nat.sub_add_cancel (hφ n.lt_succ_self).le, pow_add, ← sub_one_mul, norm_mul, norm_pow, hx,
    one_pow, mul_one] at h

end Normed

/-- Near `1` every element of a complete field of characteristic `0` is an `M`-th power. -/
theorem eventually_exists_pow_eq {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] {M : ℕ} (hM : M ≠ 0) : ∀ᶠ x in 𝓝 (1 : K), ∃ y : K, y ^ M = x := by
  have h := (hasStrictDerivAt_pow M (1 : K)).map_nhds_eq (by simpa using hM)
  rw [one_pow] at h
  rw [← h]
  exact eventually_map.2 (.of_forall fun y => ⟨y, rfl⟩)

section Valuation

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The valuation of the completion at a prime extends the valuation of the field. -/
theorem valued_algebraMap (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

variable (K)

/-- The valuation of a natural number in the completion at a prime. -/
theorem valued_natCast (n : ℕ) :
    Valued.v (n : v.adicCompletion K) = v.valuation K (algebraMap R K n) := by
  rw [map_natCast (algebraMap R K), ← valued_algebraMap,
    map_natCast (algebraMap K (v.adicCompletion K))]

/-- An integer has valuation less than `1` in the completion at the primes that contain it. -/
theorem valued_natCast_lt_one_iff {n : ℕ} :
    Valued.v (n : v.adicCompletion K) < 1 ↔ (n : R) ∈ v.asIdeal := by
  rw [valued_natCast, v.valuation_lt_one_iff_mem]

/-- An integer is a unit in the completion at the primes that do not contain it. -/
theorem valued_natCast_eq_one_iff {n : ℕ} :
    Valued.v (n : v.adicCompletion K) = 1 ↔ (n : R) ∉ v.asIdeal := by
  rw [valued_natCast, v.valuation_eq_one_iff_notMem]

end Valuation

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- Some power of a unit at a finite place of a number field has roots of arbitrarily large
degree. -/
theorem exists_pow_eq_pow {u : v.adicCompletion F} (hu : Valued.v u = 1) :
    ∃ j : ℕ, 0 < j ∧ ∀ M : ℕ, ∃ m, M < m ∧ ∃ y : v.adicCompletion F, y ^ m = u ^ j := by
  have : IsUltrametricDist (v.adicCompletion F) := inferInstance
  have hK : IsCompact (Metric.closedBall (0 : v.adicCompletion F) 1) := by
    convert Level.isCompact_adicCompletionIntegers v using 1
    ext x
    rw [mem_closedBall_zero_iff]
    exact Valued.toNormedField.norm_le_one_iff
  have hu1 : ‖u‖ = 1 := le_antisymm (Valued.toNormedField.norm_le_one_iff.2 hu.le)
    (Valued.toNormedField.one_le_norm_iff.2 hu.ge)
  obtain ⟨j, hj, hu2⟩ := exists_norm_pow_sub_one_lt hK hu1
  set c := Ideal.absNorm v.asIdeal
  have hc : ‖(c : v.adicCompletion F)‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2
    ((valued_natCast_lt_one_iff F v).2 (Ideal.absNorm_mem _))
  have hc1 : 1 < c := HeightOneSpectrum.one_lt_absNorm v
  refine ⟨j, hj, fun M => ⟨c * (M + 1) + 1, ?_, exists_pow_eq hK hc hc1 hu2 ?_⟩⟩
  · nlinarith
  · simp

/-- Near `1` every element of the completion at a finite place is an `M`-th power. -/
theorem eventually_exists_pow_eq_finite {M : ℕ} (hM : M ≠ 0) :
    ∀ᶠ x in 𝓝 (1 : v.adicCompletion F), ∃ y : v.adicCompletion F, y ^ M = x := by
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have hc : CompleteSpace (v.adicCompletion F) := inferInstance
  let _ : NontriviallyNormedField (v.adicCompletion F) := Valued.toNontriviallyNormedField _ ℤᵐ⁰
  have : CompleteSpace (v.adicCompletion F) := hc
  exact eventually_exists_pow_eq (K := v.adicCompletion F) hM

/-- Near `1` every element of the completion at an infinite place is an `M`-th power. -/
theorem eventually_exists_pow_eq_infinite (w : InfinitePlace F) {M : ℕ} (hM : M ≠ 0) :
    ∀ᶠ x in 𝓝 (1 : w.Completion), ∃ y : w.Completion, y ^ M = x := by
  have : CharZero w.Completion :=
    charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
  let _ : NontriviallyNormedField w.Completion := .ofNormNeOne ⟨2, two_ne_zero, by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _), map_ofNat]
    norm_num⟩
  exact eventually_exists_pow_eq (K := w.Completion) hM

omit [NumberField F] in
/-- Positive integers have roots of every degree in the completion at an infinite place. -/
theorem exists_pow_eq_natCast (w : InfinitePlace F) (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ y : w.Completion, y ^ m = n := by
  rcases w.isReal_or_isComplex with h | h
  · obtain ⟨y, hy⟩ : ∃ y : ℝ, y ^ m = n :=
      ⟨(n : ℝ) ^ (m : ℝ)⁻¹, by rw [Real.rpow_inv_natCast_pow n.cast_nonneg hm]⟩
    exact ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal h).symm y, by rw [← map_pow, hy]; simp⟩
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (n : ℂ) (Nat.pos_of_ne_zero hm)
    exact ⟨(InfinitePlace.Completion.ringEquivComplexOfIsComplex h).symm y,
      by rw [← map_pow, hy]; simp⟩

end ComplementaryLemmas.LocalPowers
