/-
The ground ring of the integral SO(3) theory is the ring of integers of a cyclotomic field.
-/
import Canon.WRT.IntegralRing
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The ground ring as a ring of algebraic integers

Gilmer and Masbaum take as ground ring `ℤ[ζ_p]` for `p ≡ -1 (mod 4)` and `ℤ[ζ_{4p}]` for
`p ≡ 1 (mod 4)`, where `ζ_n` is a primitive `n`-th root of unity. The library's
`WRT.integralRing p A` is built from the parameter `A` of the skein relations.

## Main results

* `Checks.IntegralRing.integralRing_eq_closure`: the ring is `ℤ[ζ_n]` for every primitive `n`-th
  root of unity, with `n = 4 p` or `n = p` as in the source.
* `Checks.IntegralRing.mem_integralRing_iff`: it consists of all the algebraic integers of its
  field of fractions.
* `Checks.IntegralRing.nonempty_ringEquiv`: it is Mathlib's ring of integers of the `n`-th
  cyclotomic field.
* `Checks.IntegralRing.isFractionRing_coefficientField`, `coefficientField_eq_adjoin`: its field of
  fractions is `ℚ(ζ_n)`.
-/

open WRT NumberField

namespace Checks.IntegralRing

/-- The order `n` of the root of unity that generates the ring: `4 p` for `p ≡ 1 (mod 4)` and `p`
otherwise. -/
def order (p : ℕ) : ℕ := if p % 4 = 1 then 4 * p else p

variable {p : ℕ} {A : ℂˣ}

/-- The ground ring is `ℤ[ζ]` for every primitive root of unity `ζ` of order `4 p` when
`p ≡ 1 (mod 4)`, and of order `p` otherwise. -/
theorem integralRing_eq_closure (hp : 0 < p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (order p)) : integralRing p A = Subring.closure {ζ} := by
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) p := hA.pow (by omega) rfl
  have hmem : ζ ∈ Subring.closure {ζ} := Subring.subset_closure rfl
  have : NeZero p := ⟨hp.ne'⟩
  have hsq : (A : ℂ) ^ 2 ∈ integralRing p A :=
    Subring.subset_closure (Or.inl ⟨rfl, (mem_primitiveRoots hp).2 hA2⟩)
  unfold order at hζ
  split_ifs at hζ with h
  · have hI : Complex.I ∈ integralRing p A := Subring.subset_closure (Or.inr ⟨rfl, h⟩)
    have : NeZero (4 * p) := ⟨by omega⟩
    refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_le.2 ?_)
    · rintro z (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := (A : ℂ) ^ 2)
          (by rw [mul_comm, pow_mul, hA2.pow_eq_one, one_pow])
        exact hi ▸ pow_mem hmem i
      · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := Complex.I)
          (by rw [pow_mul, Complex.I_pow_four, one_pow])
        exact hi ▸ pow_mem hmem i
    · rintro z rfl
      obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
      have h1 : z = (z ^ 4) ^ (3 * m + 1) * z ^ (4 * m + 1) := by
        rw [← pow_mul, ← pow_add, show 4 * (3 * m + 1) + (4 * m + 1) = 4 * (4 * m + 1) + 1 by ring,
          pow_succ, hζ.pow_eq_one, one_mul]
      obtain ⟨i, -, hi⟩ := hA2.eq_pow_of_pow_eq_one (ξ := z ^ 4)
        (by rw [← pow_mul, hζ.pow_eq_one])
      have h4 : IsPrimitiveRoot Complex.I 4 := by
        rw [IsPrimitiveRoot.iff_orderOf]
        exact orderOf_eq_prime_pow (p := 2) (n := 1)
          (by norm_num [Complex.I_sq]) (by norm_num [Complex.I_pow_four])
      obtain ⟨j, -, hj⟩ := h4.eq_pow_of_pow_eq_one (ξ := z ^ (4 * m + 1))
        (by rw [← pow_mul, mul_comm, hζ.pow_eq_one])
      show z ∈ integralRing (4 * m + 1) A
      rw [h1, ← hi, ← hj]
      exact mul_mem (pow_mem (pow_mem hsq i) _) (pow_mem hI j)
  · refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_le.2 ?_)
    · rintro z (⟨rfl, -⟩ | ⟨-, h'⟩)
      · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hA2.pow_eq_one
        exact hi ▸ pow_mem hmem i
      · exact absurd h' h
    · rintro z rfl
      obtain ⟨i, -, hi⟩ := hA2.eq_pow_of_pow_eq_one hζ.pow_eq_one
      exact hi ▸ pow_mem hsq i

/-- The order of the root of unity is positive. -/
theorem order_ne_zero (hp : 0 < p) : order p ≠ 0 := by
  unfold order
  split_ifs <;> omega

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {order p} ℚ K]

/-- Every embedding of the cyclotomic field in the complex numbers carries its ring of integers
onto the ground ring. -/
theorem range_ringOfIntegers (hp : 0 < p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (φ : K →+* ℂ) :
    (φ.comp (algebraMap (𝓞 K) K)).range = integralRing p A := by
  have : NeZero (order p) := ⟨order_ne_zero hp⟩
  have hz := IsCyclotomicExtension.zeta_spec (order p) ℚ K
  set z := IsCyclotomicExtension.zeta (order p) ℚ K
  rw [integralRing_eq_closure hp hA (hz.map_of_injective φ.injective)]
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hz
    obtain ⟨y, hy⟩ := hcl.isIntegral_iff.1 x.isIntegral_coe
    have hmap : Algebra.adjoin ℤ {z} ≤
        subalgebraOfSubring ((Subring.closure {φ z}).comap φ) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (Subring.subset_closure rfl))
    have h : φ y ∈ Subring.closure {φ z} := hmap y.2
    rwa [show (y : K) = x from hy] at h
  · rintro _ rfl
    exact ⟨hz.toInteger, rfl⟩

variable (K) in
/-- The ground ring is the ring of integers of the cyclotomic field. -/
theorem nonempty_ringEquiv (hp : 0 < p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    Nonempty (𝓞 K ≃+* integralRing p A) := by
  have : NeZero (order p) := ⟨order_ne_zero hp⟩
  have := IsCyclotomicExtension.finiteDimensional {order p} ℚ K
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let f := φ.toRingHom.comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f := φ.toRingHom.injective.comp RingOfIntegers.coe_injective
  exact ⟨(RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).trans
      (RingEquiv.subringCongr (range_ringOfIntegers hp hA φ.toRingHom))⟩

/-- The ground ring consists of all the algebraic integers of its field of fractions. -/
theorem mem_integralRing_iff (hp : 0 < p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {x : ℂ} :
    x ∈ integralRing p A ↔ x ∈ coefficientField p A ∧ IsIntegral ℤ x := by
  have : NeZero (order p) := ⟨order_ne_zero hp⟩
  let K := CyclotomicField (order p) ℚ
  have : IsCyclotomicExtension {order p} ℚ K := CyclotomicField.isCyclotomicExtension _ ℚ
  have := IsCyclotomicExtension.finiteDimensional {order p} ℚ K
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hR := range_ringOfIntegers hp hA φ.toRingHom
  constructor
  · intro hx
    refine ⟨Subfield.subset_closure hx, ?_⟩
    obtain ⟨y, rfl⟩ := hR.ge hx
    exact y.isIntegral_coe.map φ
  · rintro ⟨hx, hxi⟩
    have h : coefficientField p A ≤ φ.toRingHom.fieldRange := by
      rw [coefficientField, ← hR, Subfield.closure_le]
      rintro _ ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨y, rfl⟩ := h hx
    exact hR.le ⟨⟨y, (isIntegral_algHom_iff (φ.restrictScalars ℤ) φ.toRingHom.injective).1 hxi⟩,
      rfl⟩

/-- The ground ring lies in the coefficient field. -/
noncomputable instance : Algebra (integralRing p A) (coefficientField p A) :=
  (Subring.inclusion (T := (coefficientField p A).toSubring) Subfield.subset_closure).toAlgebra

/-- The coefficient field is the field of fractions of the ground ring. -/
instance isFractionRing_coefficientField :
    IsFractionRing (integralRing p A) (coefficientField p A) := by
  have : FaithfulSMul (integralRing p A) (coefficientField p A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _)
  refine .of_field _ _ fun z => ?_
  obtain ⟨x, hx, y, hy, h⟩ := Subfield.mem_closure_iff.1 z.2
  rw [Subring.closure_eq] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext h.symm⟩

/-- The coefficient field is `ℚ(ζ)` for every primitive root of unity `ζ` of order `4 p` when
`p ≡ 1 (mod 4)`, and of order `p` otherwise. -/
theorem coefficientField_eq_adjoin (hp : 0 < p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (order p)) :
    coefficientField p A = (IntermediateField.adjoin ℚ {ζ}).toSubfield := by
  rw [coefficientField, integralRing_eq_closure hp hA hζ]
  refine le_antisymm (Subfield.closure_le.2 (Subring.closure_le.2 (by simp))) ?_
  have h : IntermediateField.adjoin ℚ {ζ} ≤
      (Subfield.closure (Subring.closure {ζ} : Set ℂ)).toIntermediateField fun q => by simp :=
    IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Subring.subset_closure rfl))
  exact h

end Checks.IntegralRing
