import Canon.Lemmas.Algebra.ComplexAutomorphism
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Field automorphisms of the complex numbers on roots of unity

A field automorphism of `ℂ` raises all the `M`-th roots of unity to one and the same power,
prime to `M` (`Complex.exists_coprime_forall_map_eq_pow`), and every power prime to `M` is
realised by a field automorphism (`Complex.exists_ringEquiv_forall_map_eq_pow`).

A root of unity that is fixed by the `k`-th power of every field automorphism has an order `n`
for which the group of units of `ℤ / n` has exponent dividing `k`; for `k = 4`, `8` the order
divides `240`, `480` (`Complex.pow_eq_one_of_forall_ringEquiv_pow_four`,
`Complex.pow_eq_one_of_forall_ringEquiv_pow_eight`).
-/

namespace Complex

/-- The powers of a field automorphism that raises `t` to the power `u` raise it to the powers
of `u`. -/
theorem ringAut_pow_apply_eq_pow (φ : ℂ ≃+* ℂ) {t : ℂ} {u : ℕ} (h : φ t = t ^ u) (k : ℕ) :
    (φ ^ k) t = t ^ u ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, RingAut.mul_apply, h, map_pow, ih, ← pow_mul, pow_succ]

/-- A field automorphism raises all the `M`-th roots of unity to one and the same power, prime
to `M`. -/
theorem exists_coprime_forall_map_eq_pow (σ : ℂ ≃+* ℂ) {M : ℕ} (hM : M ≠ 0) :
    ∃ u : ℕ, u.Coprime M ∧ ∀ t : ℂ, t ^ M = 1 → σ t = t ^ u := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  have : NeZero M := ⟨hM⟩
  have hσζ : IsPrimitiveRoot (σ (cexp (2 * Real.pi * I / M))) M :=
    hζ.map_of_injective σ.injective
  obtain ⟨u, -, hu⟩ := hζ.eq_pow_of_pow_eq_one hσζ.pow_eq_one
  refine ⟨u, ?_, fun t ht => ?_⟩
  · exact (hζ.pow_iff_coprime (Nat.pos_of_ne_zero hM) u).mp (hu ▸ hσζ)
  · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
    rw [map_pow, ← hu, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Every power prime to `M` is the action of a field automorphism on the `M`-th roots of
unity. -/
theorem exists_ringEquiv_forall_map_eq_pow {M u : ℕ} (hM : M ≠ 0) (hu : u.Coprime M) :
    ∃ σ : ℂ ≃+* ℂ, ∀ t : ℂ, t ^ M = 1 → σ t = t ^ u := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq_pow hζ (Nat.pos_of_ne_zero hM) hu
  have : NeZero M := ⟨hM⟩
  refine ⟨σ, fun t ht => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  rw [map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- If the `k`-th power of every field automorphism fixes a root of unity `ζ`, then every
number `u` prime to a divisor `q` of the order of `ζ` has `u ^ k = 1` modulo `q`. -/
theorem dvd_pow_sub_one_of_forall_ringEquiv_pow {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1)
    {k : ℕ} (h : ∀ φ : ℂ ≃+* ℂ, (φ ^ k) ζ = ζ) {q u : ℕ} (hq : q ∣ orderOf ζ)
    (hu : u.Coprime q) : q ∣ u ^ k - 1 := by
  have hord : orderOf ζ ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm, hζ⟩)).ne'
  obtain ⟨c, hc⟩ := hq
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hord (by simpa using hc)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hord (by simpa using hc)
  have hζ' : IsPrimitiveRoot (ζ ^ c) q := by
    have h1 := (IsPrimitiveRoot.orderOf ζ).pow_of_dvd hc0 (Dvd.intro_left q hc.symm)
    rwa [hc, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)] at h1
  obtain ⟨φ, hφ⟩ := Complex.exists_ringEquiv_apply_eq_pow hζ' (Nat.pos_of_ne_zero hq0) hu
  have h1 := ringAut_pow_apply_eq_pow φ hφ k
  rw [map_pow, h φ] at h1
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · rw [Nat.coprime_zero_left] at hu
    rw [hu]
    exact one_dvd _
  · have h2 : 1 ≤ u ^ k := Nat.one_le_pow _ _ hu0
    apply hζ'.dvd_of_pow_eq_one
    have h3 : (ζ ^ c) ^ (u ^ k - 1) * ζ ^ c = ζ ^ c := by
      rw [← pow_succ, Nat.sub_add_cancel h2, ← h1]
    exact mul_right_cancel₀ (hζ'.ne_zero hq0) (h3.trans (one_mul _).symm)

/-- If the `k`-th power of every field automorphism fixes a root of unity, its order divides
every number that is divisible by the greatest common divisor of `2 ^ k - 1` and `3 ^ k - 1`,
by the power of `2` in `3 ^ k - 1` and by the power of `3` in `2 ^ k - 1`. -/
theorem pow_eq_one_of_forall_ringEquiv_pow {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1)
    {k : ℕ} (h : ∀ φ : ℂ ≃+* ℂ, (φ ^ k) ζ = ζ) {L a b m₂ m₃ : ℕ}
    (h2 : 3 ^ k - 1 = 2 ^ a * m₃) (hm₃ : Nat.Coprime 2 m₃) (h3 : 2 ^ k - 1 = 3 ^ b * m₂)
    (hm₂ : Nat.Coprime 3 m₂) (hg : Nat.gcd (2 ^ k - 1) (3 ^ k - 1) ∣ L) (ha : 2 ^ a ∣ L)
    (hb : 3 ^ b ∣ L) : ζ ^ L = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  by_cases hp2 : p = 2
  · subst hp2
    have h4 := dvd_pow_sub_one_of_forall_ringEquiv_pow hm hζ h hpe
      (Nat.Coprime.pow_right e (by norm_num : Nat.Coprime 3 2))
    rw [h2] at h4
    exact ((Nat.Coprime.pow_left e hm₃).dvd_of_dvd_mul_right h4).trans ha
  by_cases hp3 : p = 3
  · subst hp3
    have h4 := dvd_pow_sub_one_of_forall_ringEquiv_pow hm hζ h hpe
      (Nat.Coprime.pow_right e (by norm_num : Nat.Coprime 2 3))
    rw [h3] at h4
    exact ((Nat.Coprime.pow_left e hm₂).dvd_of_dvd_mul_right h4).trans hb
  · have h4 := dvd_pow_sub_one_of_forall_ringEquiv_pow hm hζ h hpe
      (Nat.Coprime.pow_right e ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)))
    have h5 := dvd_pow_sub_one_of_forall_ringEquiv_pow hm hζ h hpe
      (Nat.Coprime.pow_right e ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)))
    exact (Nat.dvd_gcd h4 h5).trans hg

/-- A root of unity fixed by the fourth power of every field automorphism has order dividing
`240`. -/
theorem pow_eq_one_of_forall_ringEquiv_pow_four {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1)
    (h : ∀ φ : ℂ ≃+* ℂ, (φ ^ 4) ζ = ζ) : ζ ^ 240 = 1 :=
  pow_eq_one_of_forall_ringEquiv_pow hm hζ h (a := 4) (m₃ := 5) (b := 1) (m₂ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- A root of unity fixed by the eighth power of every field automorphism has order dividing
`480`. -/
theorem pow_eq_one_of_forall_ringEquiv_pow_eight {ζ : ℂ} {m : ℕ} (hm : 0 < m)
    (hζ : ζ ^ m = 1) (h : ∀ φ : ℂ ≃+* ℂ, (φ ^ 8) ζ = ζ) : ζ ^ 480 = 1 :=
  pow_eq_one_of_forall_ringEquiv_pow hm hζ h (a := 5) (m₃ := 205) (b := 1) (m₂ := 85)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Complex
