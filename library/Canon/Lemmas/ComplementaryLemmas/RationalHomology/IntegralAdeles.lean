import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdeleQuotient
import Canon.Lemmas.ComplementaryLemmas.Automorphic.LevelGroup

/-!
# The integral finite adeles of the rational numbers

The ring `Ẑ` of the finite adeles of `ℚ` that are integral at every prime is the limit of the rings
`ℤ/n`, with the topology given by the ideals `n Ẑ`.

## Main results

* `ComplementaryLemmas.RationalHomology.exists_sub_mem_multiples`: every element of `Ẑ` is congruent to an
  integer modulo `n`.
* `ComplementaryLemmas.RationalHomology.exists_forall_sub_mem_multiples`: every compatible system of
  residue classes of integers comes from an element of `Ẑ`.
* `ComplementaryLemmas.RationalHomology.eq_zero_of_forall_mem_multiples`: only `0` is divisible by all `n`.
* `ComplementaryLemmas.RationalHomology.exists_multiples_subset`: the ideals `n Ẑ` are a basis of the
  neighbourhoods of `0`.
-/

open IsDedekindDomain FiniteAdeleRing Rat.HeightOneSpectrum
open scoped RestrictedProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

local instance (v : HeightOneSpectrum ℤ) : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩

/-- The component of a finite adele at a prime. -/
def component (v : HeightOneSpectrum ℤ) : 𝔸ᶠ[ℤ, ℚ] →ₐ[ℚ] ℚ_[primesEquiv v] where
  toFun a := adicCompletion.padicEquiv v (a v)
  map_one' := map_one _
  map_mul' a b := map_mul _ (a v) (b v)
  map_zero' := map_zero _
  map_add' a b := map_add _ (a v) (b v)
  commutes' q := AlgEquivClass.commutes (adicCompletion.padicEquiv v) q

theorem component_injective {a b : 𝔸ᶠ[ℤ, ℚ]} (h : ∀ v, component v a = component v b) : a = b :=
  FiniteAdeleRing.ext ℚ fun v => (adicCompletion.padicEquiv v).injective (h v)

/-- A finite adele is integral if its components have norm at most one. -/
theorem mem_integralSubring_iff {a : 𝔸ᶠ[ℤ, ℚ]} :
    a ∈ integralSubring ↔ ∀ v, ‖component v a‖ ≤ 1 := by
  refine forall_congr' fun v => ?_
  have h := adicCompletion.padicEquiv_bijOn v
  refine ⟨fun hv => h.mapsTo hv, fun hv => ?_⟩
  obtain ⟨x, hx, hxv⟩ := h.surjOn hv
  rwa [← (adicCompletion.padicEquiv v).injective hxv]

theorem exists_eq_add_prime_mul (w : HeightOneSpectrum ℤ) {a : 𝔸ᶠ[ℤ, ℚ]}
    (ha : a ∈ integralSubring) :
    ∃ m : ℤ, ∃ b ∈ integralSubring, a = m + (primesEquiv w : ℕ) * b := by
  have ha' := mem_integralSubring_iff.1 ha
  obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range (⟨_, ha' w⟩ : ℤ_[primesEquiv w])
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
  obtain ⟨c, hc⟩ := hm
  have hp0 : ((primesEquiv w : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primesEquiv w).2.ne_zero
  refine ⟨m, ((primesEquiv w : ℕ) : ℚ)⁻¹ • (a - (m : ℤ)), mem_integralSubring_iff.2 fun v => ?_,
    ?_⟩
  · rw [map_smul, map_sub, map_intCast, Int.cast_natCast]
    obtain rfl | hv := eq_or_ne v w
    · have h : component v a - m = c * (primesEquiv v : ℕ) := (congrArg Subtype.val hc).symm
      rw [h, Algebra.smul_def, map_inv₀, map_natCast, mul_comm, mul_assoc, mul_inv_cancel₀, mul_one]
      · exact c.2
      · exact Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero
    · have h : ‖((primesEquiv w : ℕ) : ℚ_[primesEquiv v])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes (primesEquiv v).2
          (primesEquiv w).2).2 fun h => hv (primesEquiv.injective (Subtype.ext h)))
      rw [Algebra.smul_def, map_inv₀, map_natCast, norm_mul, norm_inv, h, inv_one, one_mul]
      exact (PadicInt.subring _).sub_mem (ha' v) (natCast_mem _ m)
  · rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hp0, add_sub_cancel]

/-- The ideal `n Ẑ`. -/
def multiples (n : ℕ) : AddSubgroup 𝔸ᶠ[ℤ, ℚ] :=
  integralSubring.toAddSubgroup.map (AddMonoidHom.mulLeft (n : 𝔸ᶠ[ℤ, ℚ]))

/-- **Every element of `Ẑ` is congruent to an integer modulo `n`.** -/
theorem exists_sub_mem_multiples {n : ℕ} (hn : n ≠ 0) {a : 𝔸ᶠ[ℤ, ℚ]} (ha : a ∈ integralSubring) :
    ∃ m : ℤ, a - m ∈ multiples n := by
  suffices h : ∃ m : ℤ, ∃ b ∈ integralSubring, a = m + n * b by
    obtain ⟨m, b, hb, rfl⟩ := h
    exact ⟨m, b, hb, (add_sub_cancel_left _ _).symm⟩
  induction n using Nat.recOnMul generalizing a with
  | zero => exact absurd rfl hn
  | one => exact ⟨0, a, ha, by simp⟩
  | prime p hp =>
    obtain ⟨w, hw⟩ := primesEquiv (R := ℤ).surjective (⟨p, hp⟩ : Nat.Primes)
    have h := exists_eq_add_prime_mul w ha
    rwa [hw] at h
  | mul m n hm' hn' =>
    obtain ⟨i, b, hb, rfl⟩ := hm' (left_ne_zero_of_mul hn) ha
    obtain ⟨j, c, hc, rfl⟩ := hn' (right_ne_zero_of_mul hn) hb
    exact ⟨i + m * j, c, hc, by push_cast; ring⟩

theorem multiples_mul_le (m n : ℕ) : multiples (m * n) ≤ multiples m := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨n * b, integralSubring.mul_mem (natCast_mem _ n) hb, by simp [mul_assoc]⟩

/-- **Only `0` is divisible by all integers.** -/
theorem eq_zero_of_forall_mem_multiples {a : 𝔸ᶠ[ℤ, ℚ]} (h : ∀ n : ℕ+, a ∈ multiples n) :
    a = 0 := by
  refine component_injective fun v => ?_
  have hp : (1 : ℝ) < (primesEquiv v : ℕ) := Nat.one_lt_cast.2 (primesEquiv v).2.one_lt
  rw [map_zero]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.2 (zero_le_one.trans hp.le)) (inv_lt_one_of_one_lt₀ hp)) fun k => ?_)
  obtain ⟨b, hb, rfl⟩ := h ⟨(primesEquiv v : ℕ) ^ k, pow_pos (primesEquiv v).2.pos k⟩
  have hb' := mem_integralSubring_iff.1 hb v
  simp only [AddMonoidHom.coe_mulLeft, PNat.mk_coe, Nat.cast_pow, map_mul, map_pow, map_natCast,
    norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) hb'

/-- An integer in `n Ẑ` is divisible by `n`. -/
theorem dvd_of_mem_multiples {n : ℕ} (hn : n ≠ 0) {m : ℤ} (h : (m : 𝔸ᶠ[ℤ, ℚ]) ∈ multiples n) :
    (n : ℤ) ∣ m := by
  obtain ⟨b, hb, hb'⟩ := h
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h : algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] ((n : ℚ)⁻¹ * m) = b := by
    rw [map_mul, map_intCast, ← hb', AddMonoidHom.coe_mulLeft, ← mul_assoc, ← map_natCast
      (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]), ← map_mul, inv_mul_cancel₀ hn', map_one, one_mul]
  obtain ⟨k, hk⟩ := exists_int_of_mem_integralSubring (q := (n : ℚ)⁻¹ * m) (h ▸ hb)
  refine ⟨k, ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hn'] at hk
  exact_mod_cast hk.symm

instance : Nontrivial 𝔸ᶠ[ℤ, ℚ] := by
  refine ⟨0, 1, fun h => ?_⟩
  have h' := dvd_of_mem_multiples two_ne_zero (m := 1) (by rw [Int.cast_one, ← h]; exact zero_mem _)
  norm_num at h'

theorem isCompact_multiples (n : ℕ) : IsCompact (multiples n : Set 𝔸ᶠ[ℤ, ℚ]) :=
  isCompact_integralAdeles_rat.image (continuous_const_mul _)

instance : T2Space 𝔸ᶠ[ℤ, ℚ] := inferInstanceAs (T2Space
  (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))

/-- **The ideals `n Ẑ` are a basis of the neighbourhoods of `0`.** -/
theorem exists_multiples_subset {U : Set 𝔸ᶠ[ℤ, ℚ]} (hU : U ∈ nhds 0) :
    ∃ n : ℕ+, (multiples n : Set 𝔸ᶠ[ℤ, ℚ]) ⊆ U := by
  refine exists_subset_nhds_of_isCompact (V := fun n : ℕ+ => (multiples n : Set 𝔸ᶠ[ℤ, ℚ]))
    (fun m n => ⟨m * n, multiples_mul_le m n, ?_⟩) (fun n => isCompact_multiples n) fun a ha => ?_
  · rw [mul_comm]
    exact multiples_mul_le n m
  · rwa [eq_zero_of_forall_mem_multiples (Set.mem_iInter.1 ha)]

/-- **The ring `Ẑ` is complete**: every compatible system of residue classes of integers comes from
an element of `Ẑ`. -/
theorem exists_forall_sub_mem_multiples {m : ℕ+ → ℤ}
    (hm : ∀ n k : ℕ+, (n : ℤ) ∣ m (n * k) - m n) :
    ∃ a : 𝔸ᶠ[ℤ, ℚ], ∀ n : ℕ+, a - m n ∈ multiples n := by
  have ht (n : ℕ+) : IsCompact {a : 𝔸ᶠ[ℤ, ℚ] | a - m n ∈ multiples n} :=
    (Homeomorph.subRight (m n : 𝔸ᶠ[ℤ, ℚ])).isCompact_preimage.2 (isCompact_multiples n)
  have hle (n k : ℕ+) {a : 𝔸ᶠ[ℤ, ℚ]} (ha : a - m (n * k) ∈ multiples (n * k : ℕ+)) :
      a - m n ∈ multiples n := by
    obtain ⟨j, hj⟩ := hm n k
    rw [← sub_add_sub_cancel a (m (n * k) : 𝔸ᶠ[ℤ, ℚ]), ← Int.cast_sub, hj]
    exact add_mem (multiples_mul_le n k ha) ⟨j, intCast_mem integralSubring j, by simp⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun n : ℕ+ => {a : 𝔸ᶠ[ℤ, ℚ] | a - m n ∈ multiples n})
    (fun n k => ⟨n * k, fun a => hle n k, fun a ha => hle k n (mul_comm n k ▸ ha)⟩)
    (fun n => ⟨m n, by simp [zero_mem]⟩) ht fun n => (ht n).isClosed
  exact ⟨a, Set.mem_iInter.1 ha⟩

/-- An element of `𝔸_f` with an inverse in `Ẑ` modulo all `n` is invertible. -/
theorem exists_mul_eq_one {a : 𝔸ᶠ[ℤ, ℚ]}
    (h : ∀ n : ℕ+, ∃ s ∈ integralSubring, a * s - 1 ∈ multiples n) :
    ∃ s ∈ integralSubring, a * s = 1 := by
  let S (n : ℕ+) : Set 𝔸ᶠ[ℤ, ℚ] := {s | s ∈ integralSubring ∧ a * s - 1 ∈ multiples n}
  have hS (n : ℕ+) : IsCompact (S n) := isCompact_integralAdeles_rat.inter_right
    ((isCompact_multiples n).isClosed.preimage
      ((continuous_const_mul a).sub continuous_const : Continuous fun s => a * s - 1))
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun n k => ⟨n * k, fun s hs => ⟨hs.1, multiples_mul_le n k hs.2⟩, fun s hs => ⟨hs.1,
      multiples_mul_le k n (by rw [mul_comm]; exact hs.2)⟩⟩) h hS fun n => (hS n).isClosed
  have hs' := Set.mem_iInter.1 hs
  exact ⟨s, (hs' 1).1, sub_eq_zero.1 (eq_zero_of_forall_mem_multiples fun n => (hs' n).2)⟩

theorem exists_mul_mem_integralSubring (a : 𝔸ᶠ[ℤ, ℚ]) : ∃ n : ℕ+, n * a ∈ integralSubring := by
  have h : {x : 𝔸ᶠ[ℤ, ℚ] | x * a ∈ integralSubring} ∈ nhds 0 :=
    (isOpen_integralSubring.preimage (continuous_mul_const a)).mem_nhds (by simp [zero_mem])
  obtain ⟨n, hn⟩ := exists_multiples_subset h
  exact ⟨n, hn ⟨1, one_mem integralSubring, by simp⟩⟩

/-- A unit of `𝔸_f` in `Ẑ` is a positive integer times a unit of `Ẑ`. -/
theorem exists_eq_natCast_mul {a : 𝔸ᶠ[ℤ, ℚ]} (ha : a ∈ integralSubring) (ha' : IsUnit a) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ u ∈ integralSubring, ∃ v ∈ integralSubring, u * v = 1 ∧ a = d * u := by
  obtain ⟨a', haa'⟩ := ha'.exists_right_inv
  obtain ⟨n, hn⟩ := exists_mul_mem_integralSubring a'
  obtain ⟨m, s, hs, hms⟩ := exists_sub_mem_multiples n.ne_zero ha
  have has : (n : 𝔸ᶠ[ℤ, ℚ]) * s = a - m := hms
  let α := m.gcdA n
  let β := m.gcdB n
  obtain ⟨d, hd⟩ : ∃ d, d = m.gcd n := ⟨_, rfl⟩
  have hd₀ : d ≠ 0 := fun h =>
    n.ne_zero (Int.natCast_eq_zero.1 (Int.gcd_eq_zero_iff.1 (hd ▸ h)).2)
  obtain ⟨m', hm'⟩ : (d : ℤ) ∣ m := hd ▸ Int.gcd_dvd_left ..
  obtain ⟨n', hn'⟩ : (d : ℤ) ∣ n := hd ▸ Int.gcd_dvd_right ..
  have hb : (d : ℤ) = m * α + n * β := hd ▸ Int.gcd_eq_gcd_ab m n
  have hb' : (d : 𝔸ᶠ[ℤ, ℚ]) = m * α + n * β := by exact_mod_cast congrArg Int.cast hb
  have hu : a = d * (m' + n' * s) := by
    have hmd : (m : 𝔸ᶠ[ℤ, ℚ]) = d * m' := by exact_mod_cast congrArg Int.cast hm'
    have hnd : (n : 𝔸ᶠ[ℤ, ℚ]) = d * n' := by exact_mod_cast congrArg Int.cast hn'
    rw [mul_add, ← mul_assoc, ← hmd, ← hnd, has, add_sub_cancel]
  have hZ (j : ℤ) : (j : 𝔸ᶠ[ℤ, ℚ]) ∈ integralSubring := intCast_mem _ j
  refine ⟨d, hd₀, m' + n' * s, add_mem (hZ _) (mul_mem (hZ _) hs), α + n * a' * (β - s * α),
    add_mem (hZ _) (mul_mem hn (sub_mem (hZ _) (mul_mem hs (hZ _)))), ?_, hu⟩
  have hdu : IsUnit (d : 𝔸ᶠ[ℤ, ℚ]) := by
    rw [← map_natCast (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])]
    exact (Nat.cast_ne_zero.2 hd₀).isUnit.map _
  refine hdu.mul_left_cancel ?_
  rw [← mul_assoc, ← hu, mul_one]
  linear_combination (β - s * α) * n * haa' - hb' - α * has

end ComplementaryLemmas.RationalHomology
