import Canon.Lemmas.ComplementaryLemmas.Automorphic.LevelGroup
import Canon.Lemmas.ComplementaryLemmas.Shimura.FiniteAdeles
import Canon.Lemmas.ComplementaryLemmas.Shimura.IdeleSigns
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

/-!
# The integral finite adeles of the rational numbers as a limit

The integral finite adeles of `ℚ` are the completion of `ℤ` for its subgroups of finite index.

## Main results

* `ComplementaryLemmas.FiniteAdele.isCompact_integralSubring`: they are compact.
* `ComplementaryLemmas.FiniteAdele.exists_int_add_mul`: they are integers modulo `n`.
* `ComplementaryLemmas.FiniteAdele.existsUnique_of_compatible`: a compatible system of residues of integers
  comes from exactly one of them.
* `ComplementaryLemmas.FiniteAdele.exists_mul_mem_integralSubring`: every finite adele has a multiple in
  them.
-/

open IsDedekindDomain HeightOneSpectrum Rat.HeightOneSpectrum
open scoped FiniteAdeleRing RestrictedProduct

namespace ComplementaryLemmas.FiniteAdele

/-- The integral finite adeles of `ℚ` are compact. -/
theorem isCompact_integralSubring : IsCompact (integralSubring : Set 𝔸ᶠ[ℤ, ℚ]) := by
  have hp (v : HeightOneSpectrum ℤ) : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  have (v : HeightOneSpectrum ℤ) : CompactSpace (v.adicCompletionIntegers ℚ) := by
    have h := (adicCompletion.padicEquiv v).toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall 0 1)
    refine isCompact_iff_compactSpace.1 (h.of_isClosed_subset
      (Valued.isClosed_valuationSubring _) fun x hx => ?_)
    simpa using (adicCompletion.padicEquiv_bijOn v).mapsTo hx
  have h : IsCompact (Set.range (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) Filter.cofinite)) :=
    isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous
  exact h.of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen integralSubring.toAddSubgroup isOpen_integralSubring)
    fun a ha => ⟨fun v => ⟨a v, ha v⟩, rfl⟩

/-- An integral finite adele is an integer modulo a prime number. -/
theorem exists_int_add_prime_mul {p : ℕ} (hp : p.Prime) {a : 𝔸ᶠ[ℤ, ℚ]} (ha : a ∈ integralSubring) :
    ∃ k : ℤ, ∃ b ∈ integralSubring, a = k + p * b := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hp'.ne_zero).2
    hp', by rw [Ne, Ideal.span_singleton_eq_bot]; exact hp'.ne_zero⟩
  have hk₀ (k : ℤ) : (k : 𝔸ᶠ[ℤ, ℚ]) ∈ integralSubring := intCast_mem _ k
  obtain ⟨k, hk⟩ := IdeleSigns.exists_int_sub_lt v (ha v)
  have hp₀ : algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (p : ℚ)⁻¹ * p = 1 := by
    rw [← map_natCast (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero), map_one]
  refine ⟨k, algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (p : ℚ)⁻¹ * (a - k), fun w => ?_, ?_⟩
  · change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (p : ℚ)⁻¹ * (a - (k : 𝔸ᶠ[ℤ, ℚ])) w) ≤ 1
    rw [map_mul, IdeleSigns.valued_algebraMap, map_inv₀,
      show (p : ℚ) = algebraMap ℤ ℚ p by simp]
    by_cases hw : w = v
    · subst hw
      have h : Valued.v ((a - (k : 𝔸ᶠ[ℤ, ℚ])) v) ≤ WithZero.exp (-1 : ℤ) :=
        (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 (by
          rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
          exact hk)
      rw [valuation_of_algebraMap, v.intValuation_singleton hp'.ne_zero rfl]
      exact (mul_le_mul_right h _).trans_eq (inv_mul_cancel₀ WithZero.exp_ne_zero)
    · rw [(valuation_eq_one_iff_notMem _).2 fun hm => hw (HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isPrime.ne_top (by
          rwa [show v.asIdeal = _ from rfl, Ideal.span_singleton_le_iff_mem])).symm), inv_one,
        one_mul]
      exact (sub_mem ha (hk₀ k)) w
  · rw [← mul_assoc, mul_comm (p : 𝔸ᶠ[ℤ, ℚ]), hp₀]
    ring

/-- An integral finite adele is an integer modulo `n`. -/
theorem exists_int_add_mul {n : ℕ} (hn : n ≠ 0) {a : 𝔸ᶠ[ℤ, ℚ]} (ha : a ∈ integralSubring) :
    ∃ k : ℤ, ∃ b ∈ integralSubring, a = k + n * b := by
  induction n using induction_on_primes generalizing a with
  | zero => exact absurd rfl hn
  | one => exact ⟨0, a, ha, by simp⟩
  | prime_mul p n hp ih =>
    obtain ⟨k, b, hb, h⟩ := exists_int_add_prime_mul hp ha
    obtain ⟨l, c, hc, h'⟩ := ih (right_ne_zero_of_mul hn) hb
    exact ⟨k + p * l, c, hc, by rw [h, h']; push_cast; ring⟩

/-- The multiples of `n` by integral finite adeles are compact. -/
theorem isCompact_mul (n : ℕ) :
    IsCompact ((fun b => (n : 𝔸ᶠ[ℤ, ℚ]) * b) '' (integralSubring : Set 𝔸ᶠ[ℤ, ℚ])) :=
  isCompact_integralSubring.image (continuous_const.mul continuous_id)

/-- An integer which is a multiple of `n` by an integral finite adele is a multiple of `n`. -/
theorem natCast_dvd_of_eq_mul {n : ℕ} (hn : n ≠ 0) {k : ℤ} {b : 𝔸ᶠ[ℤ, ℚ]}
    (hb : b ∈ integralSubring) (h : (k : 𝔸ᶠ[ℤ, ℚ]) = n * b) : (n : ℤ) ∣ k := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨l, hl⟩ := exists_int_of_mem_integralSubring (q := (n : ℚ)⁻¹ * k) (by
    rw [map_mul, map_intCast, h, ← map_natCast (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hn', map_one, one_mul]
    exact hb)
  refine ⟨l, Int.cast_injective (α := ℚ) ?_⟩
  rw [Int.cast_mul, hl, Int.cast_natCast, mul_inv_cancel_left₀ hn']

/-- A finite adele which is a multiple of every positive integer by an integral one is zero. -/
theorem eq_zero_of_forall_eq_mul {a : 𝔸ᶠ[ℤ, ℚ]}
    (h : ∀ n : ℕ+, ∃ b ∈ integralSubring, a = (n : ℕ) * b) : a = 0 := by
  refine FiniteAdeleRing.ext _ fun v => ?_
  by_contra h0
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hv : Valued.v (m.natAbs : v.adicCompletion ℚ) < 1 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ)), IdeleSigns.valued_algebraMap,
      show ((m.natAbs : ℕ) : ℚ) = algebraMap ℤ ℚ m.natAbs by simp, valuation_lt_one_iff_mem]
    rcases Int.natAbs_eq m with h | h
    · exact h ▸ hm
    · rw [← neg_neg (m.natAbs : ℤ), ← h]
      exact neg_mem hm
  obtain ⟨k, hk⟩ := exists_pow_lt₀ hv (Units.mk0 _ ((Valuation.ne_zero_iff Valued.v).2 h0))
  obtain ⟨b, hb, h⟩ := h ⟨m.natAbs ^ k, pow_pos (Int.natAbs_pos.2 hm0) k⟩
  refine hk.not_ge ?_
  have h1 : a v = (m.natAbs : v.adicCompletion ℚ) ^ k * b v := by
    rw [← Nat.cast_pow]
    exact DFunLike.congr_fun h v
  rw [Units.val_mk0, h1, map_mul, map_pow]
  exact mul_le_of_le_one_right' (hb v)

/-- The multiples of `n` by integral finite adeles decrease as `n` becomes more divisible. -/
theorem directed_mul : Directed (· ⊇ ·) fun n : ℕ+ =>
    (fun b => ((n : ℕ) : 𝔸ᶠ[ℤ, ℚ]) * b) '' (integralSubring : Set 𝔸ᶠ[ℤ, ℚ]) := by
  refine fun m n => ⟨m * n, ?_, ?_⟩ <;> rintro _ ⟨b, hb, rfl⟩
  · exact ⟨(n : ℕ) * b, mul_mem (natCast_mem _ _) hb, by simp [mul_assoc]⟩
  · exact ⟨(m : ℕ) * b, mul_mem (natCast_mem _ _) hb, by simp; ring⟩

/-- A neighbourhood of zero in the finite adeles contains the multiples of some positive integer by
the integral finite adeles. -/
theorem exists_forall_mul_mem {U : Set 𝔸ᶠ[ℤ, ℚ]} (hU : U ∈ nhds 0) :
    ∃ n : ℕ+, ∀ b ∈ integralSubring, ((n : ℕ) : 𝔸ᶠ[ℤ, ℚ]) * b ∈ U := by
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact directed_mul (fun n => isCompact_mul n)
    (U := U) fun a ha => by
      have h : a = 0 := eq_zero_of_forall_eq_mul fun n => by
        obtain ⟨b, hb, h⟩ := Set.mem_iInter.1 ha n
        exact ⟨b, hb, h.symm⟩
      rwa [h]
  exact ⟨n, fun b hb => hn ⟨b, hb, rfl⟩⟩

/-- Finitely many finite adeles have a common denominator. -/
theorem exists_forall_mul_mem_integralSubring {ι : Type*} [Finite ι] (a : ι → 𝔸ᶠ[ℤ, ℚ]) :
    ∃ n : ℕ+, ∀ i, ((n : ℕ) : 𝔸ᶠ[ℤ, ℚ]) * a i ∈ integralSubring := by
  have h : {b | ∀ i, b * a i ∈ integralSubring} ∈ nhds 0 :=
    Filter.eventually_all.2 fun i => (continuous_id.mul continuous_const).continuousAt
      (isOpen_integralSubring.mem_nhds (by simp [zero_mem]))
  obtain ⟨n, hn⟩ := exists_forall_mul_mem h
  exact ⟨n, by simpa using hn 1 (one_mem _)⟩

/-- Every finite adele has a multiple which is integral. -/
theorem exists_mul_mem_integralSubring (a : 𝔸ᶠ[ℤ, ℚ]) :
    ∃ n : ℕ+, ((n : ℕ) : 𝔸ᶠ[ℤ, ℚ]) * a ∈ integralSubring := by
  obtain ⟨n, hn⟩ := exists_forall_mul_mem_integralSubring fun _ : Unit => a
  exact ⟨n, hn ()⟩

/-- A compatible system of residues of integers comes from exactly one integral finite adele. -/
theorem existsUnique_of_compatible (k : ℕ+ → ℤ)
    (hk : ∀ m n : ℕ+, ((m : ℕ) : ℤ) ∣ k (m * n) - k m) :
    ∃! a : 𝔸ᶠ[ℤ, ℚ], ∀ n : ℕ+, ∃ b ∈ integralSubring, a = k n + (n : ℕ) * b := by
  let S (n : ℕ+) : Set 𝔸ᶠ[ℤ, ℚ] := (fun b => k n + (n : ℕ) * b) '' integralSubring
  have hS (m n : ℕ+) : S (m * n) ⊆ S m := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := hk m n
    refine ⟨c + (n : ℕ) * b, add_mem (intCast_mem _ _) (mul_mem (natCast_mem _ _) hb), ?_⟩
    have h : ((k (m * n) - k m : ℤ) : 𝔸ᶠ[ℤ, ℚ]) = (m : ℕ) * c := by rw [hc]; push_cast; ring
    rw [Int.cast_sub, sub_eq_iff_eq_add] at h
    simp only [h, PNat.mul_coe, Nat.cast_mul]
    ring
  have hc (n : ℕ+) : IsCompact (S n) := isCompact_integralSubring.image
    (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun m n => ⟨m * n, hS m n, mul_comm m n ▸ hS n m⟩) (fun n => ⟨_, 0, zero_mem _, rfl⟩) hc
    fun n => (hc n).isClosed
  refine ⟨a, fun n => ?_, fun a' ha' => sub_eq_zero.1 (eq_zero_of_forall_eq_mul fun n => ?_)⟩
  · obtain ⟨b, hb, h⟩ := Set.mem_iInter.1 ha n
    exact ⟨b, hb, h.symm⟩
  · obtain ⟨b, hb, h⟩ := Set.mem_iInter.1 ha n
    obtain ⟨b', hb', h'⟩ := ha' n
    exact ⟨b' - b, sub_mem hb' hb, by rw [h', ← h]; ring⟩

end ComplementaryLemmas.FiniteAdele
