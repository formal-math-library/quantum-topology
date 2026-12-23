import Canon.Lemmas.Complexity.NumberField.IntVec
import Mathlib.Algebra.CharP.Algebra

/-!
# Fractions of coordinate vectors with integer entries

An element of a number field `K` with a basis `b` over `ℚ` is written here as a fraction of two
combinations of the basis with integer coefficients (`Complexity.Frac`). With a multiplication
table of the basis, sums, products, opposites and inverses of fractions are computed on the
integers alone, and no common factor is ever removed: the denominator of the table cancels in
every fraction.

* `Complexity.Frac.val`, `Complexity.Frac.Valid`: the element that a fraction writes, and the
  condition that its denominator is not zero.
* `Complexity.Frac.val_add`, `val_mul`, `val_neg`, `val_inv`, `val_ofNat`, `val_ofIntVec`: the
  values of the operations.
* `Complexity.Frac.exists_val_eq`: every element of `K` is written by a fraction.
* `Complexity.Frac.mass_add_le`, `mass_mul_le`: sums and products multiply the masses at most
  by a constant.
-/

namespace Complexity

/-- A fraction of two families of integers: the numerator and the denominator. -/
abbrev Frac (n : ℕ) : Type :=
  IntVec n × IntVec n

namespace Frac

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The element of `K` that a fraction writes in the basis `b`: the value of the numerator
divided by the value of the denominator. -/
noncomputable def val (b : Module.Basis (Fin n) ℚ K) (x : Frac n) : K :=
  IntVec.val b x.1 / IntVec.val b x.2

/-- A fraction is valid in the basis `b` when the value of its denominator is not zero. -/
def Valid (b : Module.Basis (Fin n) ℚ K) (x : Frac n) : Prop :=
  IntVec.val b x.2 ≠ 0

/-- The product of two fractions along a multiplication table. -/
def mul (T : MulTable n) (x y : Frac n) : Frac n :=
  (IntVec.mul T x.1 y.1, IntVec.mul T x.2 y.2)

/-- The sum of two fractions along a multiplication table. -/
def add (T : MulTable n) (x y : Frac n) : Frac n :=
  (IntVec.add (IntVec.mul T x.1 y.2) (IntVec.mul T y.1 x.2), IntVec.mul T x.2 y.2)

/-- The opposite of a fraction. -/
def neg (x : Frac n) : Frac n :=
  (IntVec.neg x.1, x.2)

/-- The inverse of a fraction: numerator and denominator exchanged, and the fraction of zero
for a fraction whose numerator is zero. -/
def inv (i₀ : Fin n) (x : Frac n) : Frac n :=
  bif decide (IntVec.absSum x.1 = 0) then (IntVec.single i₀ (0, 0), IntVec.single i₀ (1, 0))
  else (x.2, x.1)

/-- The fraction that writes a natural number: `k` times a basis vector over that basis
vector. -/
def ofNat (i₀ : Fin n) (k : ℕ) : Frac n :=
  (IntVec.single i₀ (k, 0), IntVec.single i₀ (1, 0))

/-- The fraction that writes the value of a family of integers. -/
def ofIntVec (T : MulTable n) (i₀ : Fin n) (a : IntVec n) : Frac n :=
  (IntVec.mul T a (IntVec.single i₀ (1, 0)), IntVec.smul T.den (IntVec.single i₀ (1, 0)))

/-- The mass of a fraction: one more than the sum of all its natural numbers. -/
def mass (x : Frac n) : ℕ :=
  IntVec.mass x.1 + IntVec.mass x.2 + 1

variable {b : Module.Basis (Fin n) ℚ K} {T : MulTable n}

/-- The denominator of a multiplication table is not zero in `K`. -/
theorem _root_.Complexity.MulTable.IsTableOf.den_ne_zero (hT : T.IsTableOf b) :
    (T.den : K) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact Nat.cast_ne_zero.2 hT.1.ne'

/-- The product of two valid fractions is valid. -/
theorem valid_mul (hT : T.IsTableOf b) {x y : Frac n} (hx : x.Valid b) (hy : y.Valid b) :
    (mul T x y).Valid b := by
  change IntVec.val b (IntVec.mul T x.2 y.2) ≠ 0
  rw [IntVec.val_mul b hT]
  exact mul_ne_zero hT.den_ne_zero (mul_ne_zero hx hy)

/-- The value of the product of two fractions is the product of the values. -/
theorem val_mul (hT : T.IsTableOf b) (x y : Frac n) :
    (mul T x y).val b = x.val b * y.val b := by
  change IntVec.val b (IntVec.mul T x.1 y.1) / IntVec.val b (IntVec.mul T x.2 y.2) = _
  rw [IntVec.val_mul b hT, IntVec.val_mul b hT, val, val, mul_div_mul_left _ _ hT.den_ne_zero,
    mul_div_mul_comm]

/-- The sum of two valid fractions is valid. -/
theorem valid_add (hT : T.IsTableOf b) {x y : Frac n} (hx : x.Valid b) (hy : y.Valid b) :
    (add T x y).Valid b :=
  valid_mul hT hx hy

/-- The value of the sum of two valid fractions is the sum of the values. -/
theorem val_add (hT : T.IsTableOf b) {x y : Frac n} (hx : x.Valid b) (hy : y.Valid b) :
    (add T x y).val b = x.val b + y.val b := by
  change IntVec.val b (IntVec.add (IntVec.mul T x.1 y.2) (IntVec.mul T y.1 x.2)) /
    IntVec.val b (IntVec.mul T x.2 y.2) = _
  rw [IntVec.val_add, IntVec.val_mul b hT, IntVec.val_mul b hT, IntVec.val_mul b hT, val, val,
    ← mul_add, mul_div_mul_left _ _ hT.den_ne_zero, div_add_div _ _ hx hy,
    mul_comm (IntVec.val b y.1)]

/-- The opposite of a valid fraction is valid. -/
theorem valid_neg {x : Frac n} (hx : x.Valid b) : (neg x).Valid b :=
  hx

/-- The value of the opposite of a fraction is the opposite of the value. -/
theorem val_neg (x : Frac n) : (neg x).val b = -x.val b := by
  change IntVec.val b (IntVec.neg x.1) / IntVec.val b x.2 = _
  rw [IntVec.val_neg, neg_div, val]

/-- The fraction of a natural number is valid. -/
theorem valid_ofNat (i₀ : Fin n) (k : ℕ) : (ofNat i₀ k).Valid b := by
  change IntVec.val b (IntVec.single i₀ (1, 0)) ≠ 0
  rw [IntVec.val_single]
  simpa using b.ne_zero i₀

/-- The value of the fraction of a natural number. -/
theorem val_ofNat (i₀ : Fin n) (k : ℕ) : (ofNat i₀ k).val b = k := by
  change IntVec.val b (IntVec.single i₀ (k, 0)) / IntVec.val b (IntVec.single i₀ (1, 0)) = _
  rw [IntVec.val_single, IntVec.val_single]
  simp [b.ne_zero i₀]

/-- The inverse of a fraction is valid. -/
theorem valid_inv (i₀ : Fin n) (x : Frac n) : (inv i₀ x).Valid b := by
  by_cases h : IntVec.absSum x.1 = 0
  · simp only [inv, h, decide_true, cond_true]
    exact valid_ofNat i₀ 0
  · simp only [inv, h, decide_false, cond_false]
    exact fun h' => h ((IntVec.val_eq_zero_iff b x.1).1 h')

/-- The value of the inverse of a fraction is the inverse of the value. -/
theorem val_inv (i₀ : Fin n) (x : Frac n) : (inv i₀ x).val b = (x.val b)⁻¹ := by
  by_cases h : IntVec.absSum x.1 = 0
  · have h0 : x.val b = 0 := by
      rw [val, (IntVec.val_eq_zero_iff b x.1).2 h, zero_div]
    simp only [inv, h, decide_true, cond_true]
    rw [h0, inv_zero]
    exact (val_ofNat i₀ 0).trans Nat.cast_zero
  · simp only [inv, h, decide_false, cond_false]
    exact (inv_div _ _).symm

/-- The fraction of a family of integers is valid. -/
theorem valid_ofIntVec (hT : T.IsTableOf b) (i₀ : Fin n) (a : IntVec n) :
    (ofIntVec T i₀ a).Valid b := by
  change IntVec.val b (IntVec.smul T.den (IntVec.single i₀ (1, 0))) ≠ 0
  rw [IntVec.val_smul, IntVec.val_single]
  simpa using ⟨hT.den_ne_zero, b.ne_zero i₀⟩

/-- The value of the fraction of a family of integers is the value of the family. -/
theorem val_ofIntVec (hT : T.IsTableOf b) (i₀ : Fin n) (a : IntVec n) :
    (ofIntVec T i₀ a).val b = IntVec.val b a := by
  change IntVec.val b (IntVec.mul T a (IntVec.single i₀ (1, 0))) /
    IntVec.val b (IntVec.smul T.den (IntVec.single i₀ (1, 0))) = _
  rw [IntVec.val_mul b hT, IntVec.val_smul, IntVec.val_single]
  have h₀ := b.ne_zero i₀
  have h₁ := hT.den_ne_zero
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
  rw [mul_div_mul_left _ _ h₁, mul_div_assoc, div_self h₀, mul_one]

/-- **Every element is written by a fraction.** -/
theorem exists_val_eq (hT : T.IsTableOf b) (y : K) : ∃ x : Frac n, x.Valid b ∧ x.val b = y := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · have h1 : (1 : K) = 0 := by
      rw [← b.sum_repr 1, Finset.univ_eq_empty, Finset.sum_empty]
    exact absurd h1 one_ne_zero
  have hnat : ∀ k : ℕ, ∃ x : Frac n, x.Valid b ∧ x.val b = k := fun k =>
    ⟨ofNat i₀ k, valid_ofNat i₀ k, val_ofNat i₀ k⟩
  have hint : ∀ z : ℤ, ∃ x : Frac n, x.Valid b ∧ x.val b = z := by
    intro z
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · simpa using hnat k
    · obtain ⟨x, hx, hx'⟩ := hnat k
      exact ⟨neg x, valid_neg hx, by rw [val_neg, hx']; simp⟩
  have hrat : ∀ q : ℚ, ∃ x : Frac n, x.Valid b ∧ x.val b = algebraMap ℚ K q := by
    intro q
    obtain ⟨x, hx, hx'⟩ := hint q.num
    obtain ⟨y, hy, hy'⟩ := hnat q.den
    refine ⟨mul T x (inv i₀ y), valid_mul hT hx (valid_inv i₀ y), ?_⟩
    rw [val_mul hT, val_inv, hx', hy', ← div_eq_mul_inv]
    conv_rhs => rw [← Rat.num_div_den q]
    rw [map_div₀, map_intCast, map_natCast]
  have hsum : ∀ s : Finset (Fin n), ∃ x : Frac n, x.Valid b ∧
      x.val b = ∑ i ∈ s, b.repr y i • b i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨ofNat i₀ 0, valid_ofNat i₀ 0, by rw [val_ofNat]; simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      obtain ⟨q, hq, hq'⟩ := hrat (b.repr y i)
      have hv : (ofIntVec T i₀ (IntVec.single i (1, 0))).val b = b i := by
        rw [val_ofIntVec hT, IntVec.val_single]
        simp
      have hv' := valid_ofIntVec (b := b) hT i₀ (IntVec.single i (1, 0))
      refine ⟨add T (mul T q (ofIntVec T i₀ (IntVec.single i (1, 0)))) x,
        valid_add hT (valid_mul hT hq hv') hx, ?_⟩
      rw [val_add hT (valid_mul hT hq hv') hx, val_mul hT, hq', hv, hx',
        Finset.sum_insert hi, Algebra.smul_def]
  obtain ⟨x, hx, hx'⟩ := hsum Finset.univ
  exact ⟨x, hx, hx'.trans (b.sum_repr y)⟩

/-- The mass of a product is at most a constant times the product of the masses. -/
theorem mass_mul_le (T : MulTable n) (x y : Frac n) :
    mass (mul T x y) ≤ (T.total + 1) * (mass x * mass y) := by
  have h₁ := IntVec.mass_mul_le T x.1 y.1
  have h₂ := IntVec.mass_mul_le T x.2 y.2
  change IntVec.mass (IntVec.mul T x.1 y.1) + IntVec.mass (IntVec.mul T x.2 y.2) + 1 ≤
    (T.total + 1) * ((IntVec.mass x.1 + IntVec.mass x.2 + 1) *
      (IntVec.mass y.1 + IntVec.mass y.2 + 1))
  generalize IntVec.mass (IntVec.mul T x.1 y.1) = u at h₁ ⊢
  generalize IntVec.mass (IntVec.mul T x.2 y.2) = v at h₂ ⊢
  generalize IntVec.mass x.1 = p at h₁ ⊢
  generalize IntVec.mass x.2 = q at h₂ ⊢
  generalize IntVec.mass y.1 = r at h₁ ⊢
  generalize IntVec.mass y.2 = s at h₂ ⊢
  generalize T.total = t at h₁ h₂ ⊢
  nlinarith [Nat.zero_le (t * (p * s)), Nat.zero_le (t * (q * r)), Nat.zero_le (t * p),
    Nat.zero_le (t * q), Nat.zero_le (t * r), Nat.zero_le (t * s), Nat.zero_le (p * r),
    Nat.zero_le (p * s), Nat.zero_le (q * r), Nat.zero_le (q * s)]

/-- The mass of a sum is at most a constant times the product of the masses. -/
theorem mass_add_le (T : MulTable n) (x y : Frac n) :
    mass (add T x y) ≤ (T.total + 1) * (mass x * mass y) := by
  have h₁ := IntVec.mass_mul_le T x.1 y.2
  have h₂ := IntVec.mass_mul_le T y.1 x.2
  have h₃ := IntVec.mass_mul_le T x.2 y.2
  change IntVec.mass (IntVec.add (IntVec.mul T x.1 y.2) (IntVec.mul T y.1 x.2)) +
      IntVec.mass (IntVec.mul T x.2 y.2) + 1 ≤
    (T.total + 1) * ((IntVec.mass x.1 + IntVec.mass x.2 + 1) *
      (IntVec.mass y.1 + IntVec.mass y.2 + 1))
  rw [IntVec.mass_add]
  generalize IntVec.mass (IntVec.mul T x.1 y.2) = u at h₁ ⊢
  generalize IntVec.mass (IntVec.mul T y.1 x.2) = v at h₂ ⊢
  generalize IntVec.mass (IntVec.mul T x.2 y.2) = w at h₃ ⊢
  generalize IntVec.mass x.1 = p at h₁ ⊢
  generalize IntVec.mass x.2 = q at h₂ h₃ ⊢
  generalize IntVec.mass y.1 = r at h₂ ⊢
  generalize IntVec.mass y.2 = s at h₁ h₃ ⊢
  generalize T.total = t at h₁ h₂ h₃ ⊢
  nlinarith [Nat.zero_le (t * (p * r)), Nat.zero_le (t * p), Nat.zero_le (t * q),
    Nat.zero_le (t * r), Nat.zero_le (t * s), Nat.zero_le (p * r), Nat.zero_le (p * s),
    Nat.zero_le (q * r), Nat.zero_le (q * s)]

end Frac

end Complexity
