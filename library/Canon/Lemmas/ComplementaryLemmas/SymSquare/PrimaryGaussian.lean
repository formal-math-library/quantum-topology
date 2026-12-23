import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-!
# Primary Gaussian integers

A Gaussian integer `a + bi` is primary if `b` is even and `a + b ≡ 1 mod 4`. Each Gaussian integer
of odd norm has exactly one primary associate, and products of primary numbers are primary.

## Main results

* `ComplementaryLemmas.Gaussian.powerSum_mul`: the sum of the `k`-th powers of the primary numbers of norm
  `n` is a multiplicative function of `n`.
-/

open scoped GaussianInt

namespace ComplementaryLemmas.Gaussian

/-- A primary Gaussian integer: `a + bi` with `b` even and `a + b ≡ 1 mod 4`. -/
def IsPrimary (x : GaussianInt) : Prop :=
  2 ∣ x.im ∧ 4 ∣ x.re + x.im - 1

/-- The number one is primary. -/
theorem isPrimary_one : IsPrimary 1 := by
  simp [IsPrimary]

/-- The norm of a Gaussian integer. -/
theorem norm_eq (x : GaussianInt) : x.norm = x.re ^ 2 + x.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- Products of primary numbers are primary. -/
theorem IsPrimary.mul {x y : GaussianInt} (hx : IsPrimary x) (hy : IsPrimary y) :
    IsPrimary (x * y) := by
  obtain ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ := hx
  obtain ⟨⟨d, hd⟩, ⟨l, hl⟩⟩ := hy
  rw [IsPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h1 : x.re = 4 * k + 1 - 2 * b := by linarith
  have h2 : y.re = 4 * l + 1 - 2 * d := by linarith
  rw [hb, hd, h1, h2]
  exact ⟨⟨(4 * k + 1 - 2 * b) * d + b * (4 * l + 1 - 2 * d), by ring⟩,
    ⟨k + l + 4 * k * l - 2 * b * d, by ring⟩⟩

/-- If `x` and `xy` are primary, so is `y`. -/
theorem IsPrimary.of_mul {x y : GaussianInt} (hx : IsPrimary x) (hxy : IsPrimary (x * y)) :
    IsPrimary y := by
  obtain ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ := hx
  obtain ⟨⟨d, hd⟩, ⟨l, hl⟩⟩ := hxy
  have h1 : x.re = 4 * k + 1 - 2 * b := by linarith
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul, hb, h1] at hl
  rw [Zsqrtd.im_mul, hb, h1] at hd
  have h2 : y.im = 2 * (d - 2 * k * y.im + b * y.im - b * y.re) := by linear_combination hd
  exact ⟨⟨_, h2⟩, ⟨l - k * (y.re + y.im) + b * y.im, by linear_combination hl⟩⟩

/-- The conjugate of a primary number is primary. -/
theorem IsPrimary.star {x : GaussianInt} (hx : IsPrimary x) : IsPrimary (star x) := by
  obtain ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ := hx
  rw [IsPrimary, Zsqrtd.re_star, Zsqrtd.im_star, hb]
  exact ⟨⟨-b, by ring⟩, ⟨k - b, by linarith⟩⟩

/-- The norm of a primary number is one modulo 4. -/
theorem IsPrimary.norm_emod_four {x : GaussianInt} (hx : IsPrimary x) : x.norm % 4 = 1 := by
  obtain ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ := hx
  have h1 : x.re = 4 * k + 1 - 2 * b := by linarith
  rw [norm_eq, hb, h1, show (4 * k + 1 - 2 * b) ^ 2 + (2 * b) ^ 2 =
    4 * (4 * k ^ 2 + 2 * k - 4 * k * b - b + 2 * b ^ 2) + 1 by ring]
  lia

/-- The norm of a primary number is odd. -/
theorem IsPrimary.norm_emod_two {x : GaussianInt} (hx : IsPrimary x) : x.norm % 2 = 1 := by
  have := hx.norm_emod_four
  lia

/-- The only primary unit is one. -/
theorem IsPrimary.eq_one {x : GaussianInt} (hx : IsPrimary x) (hn : x.norm = 1) : x = 1 := by
  obtain ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ := hx
  rw [norm_eq] at hn
  have hb0 : b = 0 := by
    have h1 : 4 * b ^ 2 ≤ 1 := by
      rw [hb] at hn
      nlinarith [sq_nonneg x.re]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by lia) (sq_nonneg b))
  rw [hb, hb0, mul_zero] at hn hk
  have h1 : (x.re - 1) * (x.re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · refine Zsqrtd.ext (by simpa using sub_eq_zero.1 h) ?_
    rw [hb, hb0]
    rfl
  · lia

/-- Two primary numbers one of which divides the other, with the same norm, are equal. -/
theorem IsPrimary.eq_of_dvd {x y : GaussianInt} (hx : IsPrimary x) (hy : IsPrimary y) (h : x ∣ y)
    (hn : x.norm = y.norm) : x = y := by
  obtain ⟨z, rfl⟩ := h
  have h0 : x.norm ≠ 0 := fun h ↦ by
    have := hx.norm_emod_two
    rw [h] at this
    simp at this
  rw [Zsqrtd.norm_mul] at hn
  have h1 : z.norm = 1 := mul_left_cancel₀ h0 (by rw [mul_one, ← hn])
  rw [(hx.of_mul hy).eq_one h1, mul_one]

/-- A Gaussian integer of odd norm is a unit times a primary number. -/
theorem exists_isPrimary_mul {x : GaussianInt} (hx : x.norm % 2 = 1) :
    ∃ u v : GaussianInt, u * v = 1 ∧ IsPrimary (u * x) := by
  rw [norm_eq] at hx
  have h1 : (x.re + x.im) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (x.re + x.im) with h | h
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, x.re + x.im = 2 * m := ⟨(x.re + x.im) / 2, by lia⟩
      rw [show x.re ^ 2 + x.im ^ 2 = (x.re + x.im) ^ 2 - 2 * (x.re * x.im) by ring, hm,
        show (2 * m) ^ 2 - 2 * (x.re * x.im) = 2 * (2 * m ^ 2 - x.re * x.im) by ring] at hx
      lia
    · exact h
  have hI : (⟨0, 1⟩ : GaussianInt) * ⟨0, -1⟩ = 1 := by
    ext <;> simp
  rcases Int.emod_two_eq_zero_or_one x.im with h2 | h2
  · rcases (by lia : (x.re + x.im) % 4 = 1 ∨ (x.re + x.im) % 4 = 3) with h3 | h3
    · exact ⟨1, 1, mul_one 1, by rw [one_mul]; constructor <;> lia⟩
    · refine ⟨-1, -1, by ring, ?_⟩
      rw [neg_one_mul, IsPrimary, Zsqrtd.re_neg, Zsqrtd.im_neg]
      constructor <;> lia
  · rcases (by lia : (x.re - x.im) % 4 = 1 ∨ (x.re - x.im) % 4 = 3) with h3 | h3
    · refine ⟨⟨0, 1⟩, ⟨0, -1⟩, hI, ?_⟩
      rw [IsPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor <;> simp only <;> lia
    · refine ⟨⟨0, -1⟩, ⟨0, 1⟩, by rw [mul_comm, hI], ?_⟩
      rw [IsPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor <;> simp only <;> lia

/-! ### Primary numbers of a given norm -/

/-- There are finitely many primary numbers of a given norm. -/
theorem finite_setOf_isPrimary (n : ℕ) : {x : GaussianInt | IsPrimary x ∧ x.norm = n}.Finite := by
  refine ((Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n).finite_toSet.image
    fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt)).subset fun x hx ↦ ⟨(x.re, x.im), ?_, rfl⟩
  have hn := hx.2
  rw [norm_eq] at hn
  have h1 (a b : ℤ) (h : a ^ 2 + b ^ 2 = n) : a ∈ Finset.Icc (-n : ℤ) n := by
    have h2 := Int.le_self_sq a
    have h3 := Int.le_self_sq (-a)
    rw [neg_sq] at h3
    rw [Finset.mem_Icc]
    constructor <;> nlinarith [sq_nonneg b]
  exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h1 _ _ hn, h1 _ _ (by rw [add_comm]; exact hn)⟩)

/-- The primary numbers of norm `n`. -/
noncomputable def primaries (n : ℕ) : Finset GaussianInt :=
  (finite_setOf_isPrimary n).toFinset

/-- Membership in `primaries`. -/
theorem mem_primaries {n : ℕ} {x : GaussianInt} : x ∈ primaries n ↔ IsPrimary x ∧ x.norm = n :=
  Set.Finite.mem_toFinset _

/-- The sum of the `k`-th powers of the primary numbers of norm `n`. -/
noncomputable def powerSum (k n : ℕ) : ℂ :=
  ∑ x ∈ primaries n, (x : ℂ) ^ k

/-- The norm divides the square of an integer that the number divides. -/
theorem natAbs_norm_dvd_sq {x : GaussianInt} {m : ℕ} (h : x ∣ m) : x.norm.natAbs ∣ m ^ 2 := by
  obtain ⟨y, hy⟩ := h
  have h1 := congrArg (fun z ↦ (Zsqrtd.norm z).natAbs) hy
  simp only [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
  exact ⟨_, by rw [sq, h1]⟩

/-- A primary number whose norm is a product of coprime numbers is a product of primary numbers with
these norms. -/
theorem exists_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) {z : GaussianInt}
    (hz : z ∈ primaries (m * n)) : ∃ x ∈ primaries m, ∃ y ∈ primaries n, x * y = z := by
  obtain ⟨hz, hn⟩ := mem_primaries.1 hz
  have h0 : m * n ≠ 0 := fun h ↦ by
    have := hz.norm_emod_two
    rw [hn, h] at this
    simp at this
  have hdvd : z ∣ (m : GaussianInt) * n := ⟨star z, by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]
    push_cast
    rfl⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  have hab : a.norm.natAbs * b.norm.natAbs = m * n := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, hn, Int.natAbs_natCast]
  have ha' : a.norm.natAbs ∣ m :=
    ((Nat.Coprime.pow_left 2 hmn).of_dvd_left (natAbs_norm_dvd_sq ha)).dvd_of_dvd_mul_right
      ⟨_, hab.symm⟩
  have hb' : b.norm.natAbs ∣ n :=
    ((Nat.Coprime.pow_right 2 hmn).symm.of_dvd_left (natAbs_norm_dvd_sq hb)).dvd_of_dvd_mul_left
      ⟨_, by rw [mul_comm] at hab; exact hab.symm⟩
  have hA0 : a.norm.natAbs ≠ 0 := fun h ↦ h0 (by rw [← hab, h, zero_mul])
  have hA : a.norm.natAbs = m := by
    obtain ⟨u, hu⟩ := ha'
    obtain ⟨v, hv⟩ := hb'
    have hB0 : b.norm.natAbs ≠ 0 := fun h ↦ h0 (by rw [← hab, h, mul_zero])
    have huv : u * v = 1 := by
      refine mul_left_cancel₀ (mul_ne_zero hA0 hB0) ?_
      rw [mul_one, mul_mul_mul_comm, ← hu, ← hv, hab]
    rw [hu, Nat.eq_one_of_mul_eq_one_right huv, mul_one]
  have hB : b.norm.natAbs = n := by
    rw [hA] at hab
    exact mul_left_cancel₀ (left_ne_zero_of_mul h0) hab
  have hodd : a.norm % 2 = 1 := by
    have h1 := hz.norm_emod_two
    rw [Zsqrtd.norm_mul] at h1
    rcases Int.emod_two_eq_zero_or_one a.norm with h | h
    · rw [Int.mul_emod, h] at h1
      simp at h1
    · exact h
  obtain ⟨u, v, huv, hu⟩ := exists_isPrimary_mul hodd
  have huv' : (u * a) * (v * b) = a * b := by rw [mul_mul_mul_comm, huv, one_mul]
  have hu1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 (IsUnit.of_mul_eq_one v huv)
  have hv1 : v.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) v).2
    (IsUnit.of_mul_eq_one u (by rw [mul_comm, huv]))
  refine ⟨u * a, mem_primaries.2 ⟨hu, ?_⟩, v * b, mem_primaries.2 ⟨hu.of_mul (huv' ▸ hz), ?_⟩, huv'⟩
  · rw [Zsqrtd.norm_mul, hu1, one_mul, ← hA, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg a)]
  · rw [Zsqrtd.norm_mul, hv1, one_mul, ← hB, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg b)]

/-- The sum of the `k`-th powers of the primary numbers of norm `n` is a multiplicative function of
`n`. -/
theorem powerSum_mul (k : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    powerSum k (m * n) = powerSum k m * powerSum k n := by
  rw [powerSum, powerSum, powerSum, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hp
    rw [mem_primaries] at hx hy ⊢
    refine ⟨hx.1.mul hy.1, ?_⟩
    rw [Zsqrtd.norm_mul, hx.2, hy.2]
    push_cast
    rfl
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    obtain ⟨hx', hy'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp')
    simp only [mem_primaries] at hx hy hx' hy' h
    have hcop : IsCoprime x y' := by
      have h1 : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
        exact_mod_cast (Nat.isCoprime_iff_coprime.2 hmn).map (Int.castRingHom GaussianInt)
      refine (h1.of_isCoprime_of_dvd_left ⟨star x, ?_⟩).of_isCoprime_of_dvd_right ⟨star y', ?_⟩
      · rw [← Zsqrtd.norm_eq_mul_conj, hx.2]
        push_cast
        rfl
      · rw [← Zsqrtd.norm_eq_mul_conj, hy'.2]
        push_cast
        rfl
    have hxx : x = x' := hx.1.eq_of_dvd hx'.1 (hcop.dvd_of_dvd_mul_right ⟨y, h.symm⟩)
      (hx.2.trans hx'.2.symm)
    subst hxx
    have hx0 : x ≠ 0 := fun h ↦ by
      have := hx.1.norm_emod_two
      rw [h] at this
      simp at this
    rw [mul_left_cancel₀ hx0 h]
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_mul_of_coprime hmn (Finset.mem_coe.1 hz)
    exact ⟨(x, y), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx, hy⟩), rfl⟩
  · rintro ⟨x, y⟩ -
    rw [GaussianInt.toComplex_mul, mul_pow]

/-! ### Prime powers -/

/-- The only primary number of norm one. -/
theorem powerSum_one (k : ℕ) : powerSum k 1 = 1 := by
  have h : primaries 1 = {1} := by
    ext x
    rw [mem_primaries, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1.eq_one h.2, ?_⟩
    rintro rfl
    exact ⟨isPrimary_one, Zsqrtd.norm_one⟩
  rw [powerSum, h, Finset.sum_singleton, GaussianInt.toComplex_one, one_pow]

/-- There are no primary numbers of even norm. -/
theorem powerSum_eq_zero_of_even (k : ℕ) {n : ℕ} (hn : Even n) : powerSum k n = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have h1 := (mem_primaries.1 hx).1.norm_emod_two
  rw [(mem_primaries.1 hx).2] at h1
  obtain ⟨m, rfl⟩ := hn
  lia

/-- A primary number whose norm is a prime is a prime element. -/
theorem prime_of_mem_primaries {p : ℕ} (hp : p.Prime) {x : GaussianInt} (hx : x ∈ primaries p) :
    Prime x := by
  have hn := (mem_primaries.1 hx).2
  refine Irreducible.prime (irreducible_iff.2 ⟨fun h ↦ ?_, fun a b hab ↦ ?_⟩)
  · have h1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) x).2 h
    rw [hn] at h1
    exact hp.one_lt.ne' (by exact_mod_cast h1)
  · rw [hab, Zsqrtd.norm_mul] at hn
    have h1 := congrArg Int.natAbs hn
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← Zsqrtd.norm_eq_one_iff, ← Zsqrtd.norm_eq_one_iff]
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ ⟨_, h1.symm⟩ with h | h
    · exact Or.inl h
    · rw [h] at h1
      exact Or.inr (mul_left_cancel₀ hp.ne_zero (h1.trans (mul_one p).symm))

/-- A primary number of prime norm does not divide its conjugate. -/
theorem not_dvd_star {p : ℕ} (hp : p.Prime) {x : GaussianInt} (hx : x ∈ primaries p) :
    ¬ x ∣ star x := by
  intro h
  obtain ⟨h1, hn⟩ := mem_primaries.1 hx
  have h2 := h1.eq_of_dvd h1.star h (Zsqrtd.norm_conj x).symm
  have h3 : x.im = 0 := by
    have := congrArg Zsqrtd.im h2
    rw [Zsqrtd.im_star] at this
    lia
  rw [norm_eq, h3] at hn
  have h4 := congrArg Int.natAbs hn
  rw [zero_pow two_ne_zero, add_zero, Int.natAbs_pow, Int.natAbs_natCast] at h4
  exact hp.not_isSquare ⟨_, by rw [← h4, sq]⟩

/-- The primary numbers whose norm is a power of the norm `p` of `x`: they are multiples of `x` or
powers of the conjugate. -/
theorem dvd_or_eq_star_pow {p : ℕ} (hp : p.Prime) {x : GaussianInt} (hx : x ∈ primaries p) (e : ℕ)
    {y : GaussianInt} (hy : y ∈ primaries (p ^ e)) : x ∣ y ∨ y = star x ^ e := by
  obtain ⟨h1, hn⟩ := mem_primaries.1 hx
  induction e generalizing y with
  | zero =>
    rw [pow_zero] at hy ⊢
    obtain ⟨h2, h3⟩ := mem_primaries.1 hy
    exact Or.inr (h2.eq_one h3)
  | succ e ih =>
    obtain ⟨h2, h3⟩ := mem_primaries.1 hy
    have h4 : x ∣ y * star y := by
      refine ⟨star x * (p ^ e : ℕ), ?_⟩
      rw [← mul_assoc, ← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, h3, hn, pow_succ']
      push_cast
      rfl
    rcases (prime_of_mem_primaries hp hx).dvd_or_dvd h4 with h | ⟨z, hz⟩
    · exact Or.inl h
    · have hy' : y = star x * star z := by
        rw [← star_star y, hz, star_mul']
      have hz' : star z ∈ primaries (p ^ e) := by
        refine mem_primaries.2 ⟨h1.star.of_mul (hy' ▸ h2), ?_⟩
        rw [hy', Zsqrtd.norm_mul, Zsqrtd.norm_conj, hn, pow_succ'] at h3
        push_cast at h3 ⊢
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h3
      rcases ih hz' with h | h
      · exact Or.inl (hy' ▸ h.mul_left _)
      · exact Or.inr (by rw [hy', h, pow_succ'])

/-- The recursion for the power sums at the powers of a prime that is the norm of `x`. -/
theorem powerSum_pow_succ (k : ℕ) {p : ℕ} (hp : p.Prime) {x : GaussianInt} (hx : x ∈ primaries p)
    (e : ℕ) : powerSum k (p ^ (e + 1)) =
      (x : ℂ) ^ k * powerSum k (p ^ e) + ((star x : GaussianInt) : ℂ) ^ (k * (e + 1)) := by
  classical
  obtain ⟨h1, hn⟩ := mem_primaries.1 hx
  have hx0 : x ≠ 0 := (prime_of_mem_primaries hp hx).ne_zero
  have key : primaries (p ^ (e + 1)) =
      insert (star x ^ (e + 1)) ((primaries (p ^ e)).image (x * ·)) := by
    ext y
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨h2, h3⟩ := mem_primaries.1 hy
      rcases dvd_or_eq_star_pow hp hx _ hy with ⟨z, rfl⟩ | h
      · refine Or.inr ⟨z, mem_primaries.2 ⟨h1.of_mul h2, ?_⟩, rfl⟩
        rw [Zsqrtd.norm_mul, hn, pow_succ'] at h3
        push_cast at h3 ⊢
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h3
      · exact Or.inl h
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · have h4 (m : ℕ) : star x ^ m ∈ primaries (p ^ m) := by
          induction m with
          | zero => exact mem_primaries.2 ⟨isPrimary_one, Zsqrtd.norm_one⟩
          | succ m ih =>
            obtain ⟨h5, h6⟩ := mem_primaries.1 ih
            refine mem_primaries.2 ⟨by rw [pow_succ]; exact h5.mul h1.star, ?_⟩
            rw [pow_succ, Zsqrtd.norm_mul, h6, Zsqrtd.norm_conj, hn, pow_succ]
            push_cast
            rfl
        exact h4 _
      · obtain ⟨h5, h6⟩ := mem_primaries.1 hz
        refine mem_primaries.2 ⟨h1.mul h5, ?_⟩
        rw [Zsqrtd.norm_mul, h6, hn, pow_succ']
        push_cast
        rfl
  rw [powerSum, key, Finset.sum_insert, Finset.sum_image, powerSum, Finset.mul_sum, add_comm]
  · congr 1
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [GaussianInt.toComplex_mul, mul_pow]
    · rw [map_pow, ← pow_mul, mul_comm]
  · exact fun y _ z _ h ↦ mul_left_cancel₀ hx0 h
  · rw [Finset.mem_image]
    rintro ⟨z, -, hz⟩
    exact not_dvd_star hp hx ((prime_of_mem_primaries hp hx).dvd_of_dvd_pow ⟨z, hz.symm⟩)

/-- There is a primary number of norm `p` for each prime `p ≡ 1 mod 4`. -/
theorem exists_mem_primaries {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) : ∃ x, x ∈ primaries p := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by lia)
  have h1 : (⟨a, b⟩ : GaussianInt).norm = p := by
    rw [norm_eq, ← hab]
    push_cast
    rfl
  obtain ⟨u, v, huv, hu⟩ := exists_isPrimary_mul (x := ⟨a, b⟩) (by rw [h1]; lia)
  refine ⟨_, mem_primaries.2 ⟨hu, ?_⟩⟩
  rw [Zsqrtd.norm_mul, h1, (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 (IsUnit.of_mul_eq_one v huv),
    one_mul]

/-- There are no primary numbers whose norm is three modulo 4. -/
theorem powerSum_eq_zero_of_mod_four_eq_three (k : ℕ) {n : ℕ} (h4 : n % 4 = 3) :
    powerSum k n = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have h1 := (mem_primaries.1 hx).1.norm_emod_four
  rw [(mem_primaries.1 hx).2] at h1
  lia

/-- The recursion for the power sums at the powers of a prime `p ≡ 3 mod 4`. -/
theorem powerSum_pow_add_two (k : ℕ) {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) (e : ℕ) :
    powerSum k (p ^ (e + 2)) = (-p) ^ k * powerSum k (p ^ e) := by
  classical
  have := Fact.mk hp
  have hp' := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
  have h1 : IsPrimary (-(p : GaussianInt)) := by
    rw [IsPrimary, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    constructor <;> lia
  have hn : (-(p : GaussianInt)).norm = p ^ 2 := by
    rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, sq]
  have key : primaries (p ^ (e + 2)) = (primaries (p ^ e)).image (-(p : GaussianInt) * ·) := by
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨h2, h3⟩ := mem_primaries.1 hy
      have h5 : (p : GaussianInt) ∣ y * star y := by
        refine ⟨((p ^ (e + 1) : ℕ) : GaussianInt), ?_⟩
        rw [← Zsqrtd.norm_eq_mul_conj, h3, show e + 2 = e + 1 + 1 from rfl, pow_succ' p (e + 1)]
        push_cast
        rfl
      have h6 : (p : GaussianInt) ∣ y := by
        rcases hp'.dvd_or_dvd h5 with h | ⟨z, hz⟩
        · exact h
        · refine ⟨star z, ?_⟩
          rw [← star_star y, hz, star_mul', star_natCast]
      obtain ⟨z, rfl⟩ := neg_dvd.2 h6
      refine ⟨z, mem_primaries.2 ⟨h1.of_mul h2, ?_⟩, rfl⟩
      rw [Zsqrtd.norm_mul, hn, pow_add, mul_comm (p ^ e)] at h3
      push_cast at h3 ⊢
      exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) h3
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h5, h6⟩ := mem_primaries.1 hz
      refine mem_primaries.2 ⟨h1.mul h5, ?_⟩
      rw [Zsqrtd.norm_mul, h6, hn, pow_add, mul_comm (p ^ e)]
      push_cast
      rfl
  rw [powerSum, key, Finset.sum_image, powerSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [GaussianInt.toComplex_mul, mul_pow, GaussianInt.toComplex_neg, map_natCast]
  · exact fun y _ z _ h ↦ mul_left_cancel₀ (neg_ne_zero.2 hp'.ne_zero) h

end ComplementaryLemmas.Gaussian
