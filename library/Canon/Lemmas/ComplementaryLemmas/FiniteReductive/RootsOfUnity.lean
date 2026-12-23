import Mathlib.Algebra.CharP.Reduced
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Roots of unity in characteristic `p` and in the complex numbers

A ring homomorphism from the algebraic integers to an algebraic closure `k` of the field with `p`
elements matches the roots of unity of `k` with the complex roots of unity of order prime to `p`.

* `ComplementaryLemmas.RootsOfUnity.exists_root_embedding`: the choices of Deligne–Lusztig theory, a map from
  `ℚ` onto the roots of unity of `k` and an embedding of `k^×` in the complex numbers, exist.
-/

noncomputable section

namespace ComplementaryLemmas.RootsOfUnity

/-- The ring of algebraic integers. -/
abbrev AlgInt : Type := integralClosure ℤ ℂ

theorem exists_ringHom (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    Nonempty (AlgInt →+* k) := by
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hp.out)
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := AlgInt)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ AlgInt)]
      exact bot_le)
  have hm (n : ℤ) : (n : AlgInt) ∈ Q ↔ (p : ℤ) ∣ n := by
    rw [← Ideal.mem_span_singleton, ← hQp, Ideal.mem_comap]
    rfl
  have : CharP (AlgInt ⧸ Q) p := ⟨fun n => by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact_mod_cast hm n⟩
  let _ : Algebra (ZMod p) (AlgInt ⧸ Q) := ZMod.algebra _ p
  let _ : Algebra (ZMod p) k := ZMod.algebra _ p
  have : Algebra.IsAlgebraic (ZMod p) (AlgInt ⧸ Q) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨f, hf, hfy⟩ := (integralClosure.isIntegral y : IsIntegral ℤ y)
    refine ⟨f.map (Int.castRingHom (ZMod p)), (hf.map _).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h := congrArg (Ideal.Quotient.mk Q) hfy
    rw [Polynomial.hom_eval₂, map_zero] at h
    exact (congrArg (fun g : ℤ →+* AlgInt ⧸ Q => Polynomial.eval₂ g _ f) (RingHom.ext_int _ _)).trans h
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := AlgInt ⧸ Q) (M := k)).toRingHom.comp
    (Ideal.Quotient.mk Q)⟩

/-- The root of unity `exp(2πi r)`, an algebraic integer. -/
def expRat (r : ℚ) : AlgInt :=
  ⟨Complex.exp (2 * Real.pi * Complex.I * r),
    (Complex.isPrimitiveRoot_exp_rat r).isIntegral r.den_pos⟩

theorem isPrimitiveRoot_expRat (r : ℚ) : IsPrimitiveRoot (expRat r) r.den :=
  IsPrimitiveRoot.of_map_of_injective (f := (integralClosure ℤ ℂ).subtype)
    (Complex.isPrimitiveRoot_exp_rat r) Subtype.val_injective

/-- The roots of unity as a homomorphic image of the rational numbers. -/
def expHom : Multiplicative ℚ →* AlgInt where
  toFun r := expRat r.toAdd
  map_one' := Subtype.ext (by simp [expRat])
  map_mul' r s := Subtype.ext (by
    simp only [expRat, toAdd_mul, Rat.cast_add, mul_add, Complex.exp_add]
    rfl)

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (ψ : AlgInt →+* k)

omit hp in
/-- A ring homomorphism to a field maps primitive roots of unity of order prime to the characteristic
to primitive roots of unity. -/
theorem isPrimitiveRoot_map {ζ : AlgInt} {m : ℕ} (h : IsPrimitiveRoot ζ m) (hm : ¬ p ∣ m) :
    IsPrimitiveRoot (ψ ζ) m := by
  have hk : (m : k) ≠ 0 := fun h0 => hm ((CharP.cast_eq_zero_iff k p m).1 h0)
  have : NeZero (m : k) := ⟨hk⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hk (by rw [h0, Nat.cast_zero])
  rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ψ, Polynomial.IsRoot,
    Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [(h.isRoot_cyclotomic hm0 : Polynomial.eval ζ _ = 0), map_zero]

theorem map_expHom_eq_one_iff (r : ℚ) :
    ψ (expHom (.ofAdd r)) = 1 ↔ ∃ (n : ℕ) (m : ℤ), (p : ℚ) ^ n * r = m := by
  constructor
  · intro h
    obtain ⟨e, m, hm, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_ne_zero p hp.out.ne_one
    have h1 := isPrimitiveRoot_map p ψ ((isPrimitiveRoot_expRat r).pow r.den_pos hd) hm
    rw [map_pow, show ψ (expRat r) = 1 from h, one_pow] at h1
    obtain rfl : m = 1 := h1.unique IsPrimitiveRoot.one
    refine ⟨e, r.num, ?_⟩
    rw [mul_one] at hd
    rw [← Nat.cast_pow, ← hd, mul_comm, Rat.mul_den_eq_num]
  · rintro ⟨n, m, h⟩
    have h1 : expHom (.ofAdd r) ^ p ^ n = 1 := by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, h]
      refine Subtype.ext ?_
      change Complex.exp (2 * Real.pi * Complex.I * (m : ℚ)) = 1
      rw [Complex.exp_eq_one_iff]
      exact ⟨m, by push_cast; ring⟩
    have h2 : ψ (expHom (.ofAdd r)) ^ (p ^ n * 1) = 1 := by
      rw [mul_one, ← map_pow, h1, map_one]
    rwa [ExpChar.pow_prime_pow_mul_eq_one_iff, pow_one] at h2

omit hp in
/-- Roots of unity of order prime to the characteristic are determined by their images. -/
theorem eq_of_map_eq {z w : AlgInt} {m n : ℕ} (hz : z ^ m = 1) (hm : ¬ p ∣ m) (hw : w ^ n = 1)
    (hn : ¬ p ∣ n) (hp : p.Prime) (h : ψ z = ψ w) : z = w := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  have hwn : w ^ (n - 1) * w = 1 := by rw [pow_sub_one_mul hn0, hw]
  have hu : (z * w ^ (n - 1)) ^ (m * n) = 1 := by
    rw [mul_pow, pow_mul, hz, one_pow, one_mul, mul_comm m n, pow_mul, pow_right_comm w, hw, one_pow,
      one_pow]
  have ho : ¬ p ∣ orderOf (z * w ^ (n - 1)) := fun h' => by
    rcases hp.dvd_mul.1 (h'.trans (orderOf_dvd_of_pow_eq_one hu)) with h | h
    exacts [hm h, hn h]
  have h1 := isPrimitiveRoot_map p ψ (IsPrimitiveRoot.orderOf (z * w ^ (n - 1))) ho
  rw [map_mul, h, ← map_mul, mul_comm w, hwn, map_one] at h1
  have h2 := orderOf_eq_one_iff.1 (h1.unique IsPrimitiveRoot.one)
  rw [← mul_one z, ← hwn, ← mul_assoc, h2, one_mul]

/-- Every root of unity in `k` is the image of one of the same order. -/
theorem exists_map_eq {a : k} (ha : IsOfFinOrder a) :
    ∃ (z : AlgInt) (m : ℕ), ψ z = a ∧ z ^ m = 1 ∧ ¬ p ∣ m := by
  have hm : ¬ p ∣ orderOf a := fun ⟨c, hc⟩ => by
    have h1 : a ^ (p ^ 1 * c) = 1 := by rw [pow_one, ← hc, pow_orderOf_eq_one]
    rw [ExpChar.pow_prime_pow_mul_eq_one_iff] at h1
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hc
      exact ha.orderOf_pos.ne' hc) (orderOf_dvd_of_pow_eq_one h1)
    have h3 := ha.orderOf_pos
    have h4 := hp.out.two_le
    rw [hc] at h2 h3
    nlinarith
  have h1 := isPrimitiveRoot_expRat (orderOf a : ℚ)⁻¹
  rw [Rat.inv_natCast_den_of_pos ha.orderOf_pos] at h1
  have : NeZero (orderOf a) := ⟨ha.orderOf_pos.ne'⟩
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_map p ψ h1 hm).eq_pow_of_pow_eq_one (pow_orderOf_eq_one a)
  exact ⟨expRat (orderOf a : ℚ)⁻¹ ^ i, orderOf a, by rw [map_pow, hi],
    by rw [← pow_mul, mul_comm, pow_mul, h1.pow_eq_one, one_pow], hm⟩

/-- For an algebraic closure `k` of the field with `p` elements there are a homomorphism from `ℚ` onto
the roots of unity of `k`, with the numbers whose denominator is a power of `p` as its kernel, and an
embedding of `k^×` in the complex numbers. -/
theorem exists_root_embedding [IsAlgClosed k] (hk : ∀ a : k, a ≠ 0 → IsOfFinOrder a) :
    ∃ (root : Multiplicative ℚ →* k) (emb : k →*₀ ℂ),
      (∀ r : ℚ, root (.ofAdd r) = 1 ↔ ∃ (n : ℕ) (m : ℤ), (p : ℚ) ^ n * r = m) ∧
        ∀ a, emb a = 1 → a = 1 := by
  classical
  obtain ⟨ψ⟩ := exists_ringHom k p
  choose z m h1 h2 h3 using fun a : {a : k // a ≠ 0} => exists_map_eq p ψ (hk a.1 a.2)
  have hp1 : ¬ p ∣ 1 := hp.out.one_lt.ne' ∘ Nat.dvd_one.1
  have hz {a : {a : k // a ≠ 0}} {w : AlgInt} {n : ℕ} (hw : w ^ n = 1) (hn : ¬ p ∣ n)
      (h : ψ w = a) : z a = w :=
    eq_of_map_eq p ψ (h2 a) (h3 a) hw hn hp.out ((h1 a).trans h.symm)
  refine ⟨(ψ : AlgInt →* k).comp expHom,
    { toFun a := if h : a = 0 then 0 else (z ⟨a, h⟩ : ℂ)
      map_zero' := dif_pos rfl
      map_one' := ?_
      map_mul' a b := ?_ }, fun r => map_expHom_eq_one_iff p ψ r, fun a ha => ?_⟩
  · rw [dif_neg one_ne_zero, hz (one_pow 1) hp1 (map_one ψ)]
    rfl
  · by_cases ha : a = 0
    · rw [dif_pos ha, dif_pos (by rw [ha, zero_mul]), zero_mul]
    by_cases hb : b = 0
    · rw [dif_pos hb, dif_pos (by rw [hb, mul_zero]), mul_zero]
    rw [dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb),
      hz (w := z ⟨a, ha⟩ * z ⟨b, hb⟩) (n := m ⟨a, ha⟩ * m ⟨b, hb⟩) (by
        rw [mul_pow, pow_mul, h2, one_pow, one_mul, mul_comm, pow_mul, h2, one_pow])
        (fun h => (hp.out.dvd_mul.1 h).elim (h3 _) (h3 _)) (by rw [map_mul, h1, h1])]
    rfl
  · by_cases h : a = 0
    · have h0 : (0 : ℂ) = 1 := (dif_pos h).symm.trans ha
      exact absurd h0 zero_ne_one
    · have h0 : (z ⟨a, h⟩ : ℂ) = 1 := (dif_neg h).symm.trans ha
      exact (h1 ⟨a, h⟩).symm.trans (by rw [show z ⟨a, h⟩ = 1 from Subtype.ext h0, map_one])

omit [CharP k p] in
/-- In an algebraic extension of the field with `p` elements every element other than `0` is a root of
unity. -/
theorem isOfFinOrder_of_isAlgebraic [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] {a : k}
    (ha : a ≠ 0) : IsOfFinOrder a := by
  have : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {a}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have : Finite (IntermediateField.adjoin (ZMod p) {a}) := Module.finite_of_finite (ZMod p)
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
    (Units.mk0 (⟨a, IntermediateField.mem_adjoin_simple_self _ a⟩ : IntermediateField.adjoin (ZMod p) {a})
      fun h => ha (congrArg Subtype.val h)))
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg (fun u => (u.val : k)) h⟩

end ComplementaryLemmas.RootsOfUnity
