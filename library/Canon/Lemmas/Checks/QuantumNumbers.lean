import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.DividedPower
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Quantum numbers are the quotients of the sources

The library defines quantum integers, factorials and binomial coefficients without division, for
a unit of any commutative ring. The sources define them as quotients, over a field or over the
field of rational functions. This file proves that the two definitions agree wherever the
quotients make sense, and that the library's definition is the only extension to all commutative
rings that is compatible with ring homomorphisms.

* `qInt_eq_div`, `qFactorial_eq_div`, `qBinomial_eq_div`: the quotients of the sources, over a
  field.
* `qInt_eq_of_natural`, `qFactorial_eq_of_natural`, `qBinomial_eq_of_natural`: uniqueness.
* `dividedPowerB_eq_iff`: the divided power `x ^ n / [n]!` is the only solution of an equation.
-/

open QuantumGroup
open scoped LaurentPolynomial

namespace Checks.QuantumNumbers

section Field

variable {k : Type*} [Field k] (q : kˣ)

/-- If `q` is neither `1` nor `-1`, then `q - q⁻¹` does not vanish. -/
theorem sub_inv_ne_zero (h1 : (q : k) ≠ 1) (h2 : (q : k) ≠ -1) : (q : k) - (q : k)⁻¹ ≠ 0 := by
  intro h
  have h3 : (q : k) * (q : k) = 1 := by
    have h4 : (q : k) = (q : k)⁻¹ := sub_eq_zero.mp h
    calc (q : k) * (q : k) = (q : k) * (q : k)⁻¹ := by rw [← h4]
      _ = 1 := mul_inv_cancel₀ q.ne_zero
  rcases mul_self_eq_one_iff.mp h3 with h | h
  · exact h1 h
  · exact h2 h

/-- The quantum integer `[n] = (q ^ n - q ^ (-n)) / (q - q⁻¹)` for `q` other than `1` and `-1`. -/
theorem qInt_eq_div (h1 : (q : k) ≠ 1) (h2 : (q : k) ≠ -1) (n : ℤ) :
    qInt q n = ((q : k) ^ n - (q : k) ^ (-n)) / ((q : k) - (q : k)⁻¹) :=
  QuantumGroup.qInt_eq_div q (sub_inv_ne_zero q h1 h2) n

/-- The quantum factorial `[n]! = [1] [2] ⋯ [n]` is the quotient of
`(q - q⁻¹) (q ^ 2 - q ^ (-2)) ⋯ (q ^ n - q ^ (-n))` by `(q - q⁻¹) ^ n`. -/
theorem qFactorial_eq_div (h1 : (q : k) ≠ 1) (h2 : (q : k) ≠ -1) (n : ℕ) :
    qFactorial q n = ∏ l ∈ Finset.Icc 1 n, qInt q l ∧
      qFactorial q n =
        (∏ l ∈ Finset.Icc 1 n, ((q : k) ^ l - (q : k)⁻¹ ^ l)) / ((q : k) - (q : k)⁻¹) ^ n := by
  have h : qFactorial q n = ∏ l ∈ Finset.Icc 1 n, qInt q l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [qFactorial_succ, ih, Finset.prod_Icc_succ_top (by omega)]
      push_cast
      rfl
  refine ⟨h, ?_⟩
  have h' : ∀ l ∈ Finset.Icc 1 n,
      qInt q (l : ℤ) = ((q : k) ^ l - (q : k)⁻¹ ^ l) / ((q : k) - (q : k)⁻¹) := fun l _ => by
    rw [qInt_eq_div q h1 h2]
    simp
  rw [h, Finset.prod_congr rfl h', Finset.prod_div_distrib]
  simp

/-- The product form of the quantum binomial coefficient, cleared of denominators. -/
theorem prod_mul_qBinomial {R : Type*} [CommRing R] (v : Rˣ) (r p : ℕ) :
    (∏ l ∈ Finset.range p,
        (((v ^ ((l : ℤ) + 1) : Rˣ) : R) - ((v ^ (-((l : ℤ) + 1)) : Rˣ) : R))) * qBinomial v r p =
      ∏ l ∈ Finset.range p,
        (((v ^ ((r : ℤ) - l) : Rˣ) : R) - ((v ^ (-((r : ℤ) - l)) : Rˣ) : R)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih, ← sub_inv_mul_qInt,
      ← sub_inv_mul_qInt]
    have h := qInt_mul_qBinomial_succ v r p
    linear_combination (∏ l ∈ Finset.range p,
      (((v ^ ((l : ℤ) + 1) : Rˣ) : R) - ((v ^ (-((l : ℤ) + 1)) : Rˣ) : R))) *
        ((v : R) - ((v⁻¹ : Rˣ) : R)) * h

/-- The quantum binomial coefficient of `r` over `p` is the quotient of
`(q ^ r - q ^ (-r)) ⋯ (q ^ (r - p + 1) - q ^ (-(r - p + 1)))` by
`(q ^ p - q ^ (-p)) ⋯ (q - q⁻¹)`, wherever the second product does not vanish. -/
theorem qBinomial_eq_div (r p : ℕ) (h : ∀ l ∈ Finset.range p, ((q : k) ^ 2) ^ (l + 1) ≠ 1) :
    qBinomial q r p =
      (∏ l ∈ Finset.range p, ((q : k) ^ ((r : ℤ) - l) - (q : k) ^ (-((r : ℤ) - l)))) /
        ∏ l ∈ Finset.range p, ((q : k) ^ ((l : ℤ) + 1) - (q : k) ^ (-((l : ℤ) + 1))) := by
  have h0 : ∏ l ∈ Finset.range p, ((q : k) ^ ((l : ℤ) + 1) - (q : k) ^ (-((l : ℤ) + 1))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl h1 => h l hl ?_
    have h2 : (q : k) ^ ((l : ℤ) + 1) * (q : k) ^ ((l : ℤ) + 1) = 1 := by
      calc (q : k) ^ ((l : ℤ) + 1) * (q : k) ^ ((l : ℤ) + 1) =
          (q : k) ^ ((l : ℤ) + 1) * (q : k) ^ (-((l : ℤ) + 1)) := by rw [← sub_eq_zero.mp h1]
        _ = 1 := by rw [← zpow_add₀ q.ne_zero, add_neg_cancel, zpow_zero]
    rw [← pow_mul, mul_comm, pow_mul, sq, ← h2]
    norm_cast
  rw [eq_div_iff h0, mul_comm]
  simpa using prod_mul_qBinomial q r p

/-- If `q` is no root of unity, then no quantum factorial vanishes. -/
theorem qFactorial_ne_zero (h : ∀ m : ℕ, m ≠ 0 → (q : k) ^ m ≠ 1) (n : ℕ) :
    qFactorial q n ≠ 0 := by
  have h1 : (q : k) ≠ 1 := by simpa using h 1 one_ne_zero
  have h2 : (q : k) ≠ -1 := fun h2 => h 2 two_ne_zero (by rw [h2, neg_one_sq])
  rw [(qFactorial_eq_div q h1 h2 n).2]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl h3 => ?_)
    (pow_ne_zero _ (sub_inv_ne_zero q h1 h2))
  refine h (2 * l) (by have := (Finset.mem_Icc.mp hl).1; omega) ?_
  have h4 : (q : k) ^ l = (q : k)⁻¹ ^ l := sub_eq_zero.mp h3
  rw [two_mul, pow_add]
  nth_rewrite 2 [h4]
  rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow]

/-- The divided power `x ^ n / [n]!` of an element of an algebra, for a parameter `q` that is no
root of unity: it is the only element `y` with `[n]! y = x ^ n`. -/
theorem dividedPowerB_eq_iff {U : Type*} [Semiring U] [Algebra k U] (x y : U) (n : ℕ)
    (h : ∀ m : ℕ, m ≠ 0 → (q : k) ^ m ≠ 1) :
    dividedPowerB q x n = y ↔ (∏ l ∈ Finset.Icc 1 n, qInt q l) • y = x ^ n := by
  have h1 : (q : k) ≠ 1 := by simpa using h 1 one_ne_zero
  have h2 : (q : k) ≠ -1 := fun h2 => h 2 two_ne_zero (by rw [h2, neg_one_sq])
  rw [dividedPowerB, Ring.inverse_eq_inv', ← (qFactorial_eq_div q h1 h2 n).1]
  exact (inv_smul_eq_iff₀ (qFactorial_ne_zero q h n)).trans eq_comm

end Field

section Natural

/-- Two families of elements of commutative rings, one for each unit and compatible with ring
homomorphisms, agree as soon as they agree at the variable of the field of rational functions. -/
theorem eq_of_natural (F G : ∀ (R : Type) [CommRing R], Rˣ → R)
    (hF : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ),
      f (F R v) = F S (Units.map (f : R →* S) v))
    (hG : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ),
      f (G R v) = G S (Units.map (f : R →* S) v))
    (h : F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) =
      G (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))
    (R : Type) [CommRing R] (v : Rˣ) : F R v = G R v := by
  let T : ℤ[T;T⁻¹]ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by
    rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  have ev : ∀ (S : Type) [CommRing S] (w : Sˣ),
      Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom S) w : ℤ[T;T⁻¹] →+* S) :
        ℤ[T;T⁻¹] →* S) T = w := fun S _ w => by
    ext
    change LaurentPolynomial.eval₂ (Int.castRingHom S) w (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have inj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) : ℤ[T;T⁻¹] →+* RatFunc ℚ) := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    obtain ⟨n, f', hf'⟩ := f.exists_T_pow
    have h1 : Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) RatFunc.X f' = 0 := by
      have h2 := LaurentPolynomial.eval₂_toLaurent (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) f'
      rw [hf', map_mul, hf, zero_mul] at h2
      exact h2.symm
    have h2 : (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
          Polynomial.eval₂RingHom (Int.castRingHom (RatFunc ℚ)) RatFunc.X :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
    have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f'.map (Int.castRingHom ℚ)) = 0 :=
      (RingHom.congr_fun h2 f').trans h1
    have h4 : f' = 0 := by
      have h5 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h3
      exact (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).mp h5
    have h6 : f * LaurentPolynomial.T n = 0 := by rw [← hf', h4, map_zero]
    exact (LaurentPolynomial.isUnit_T n).mul_left_eq_zero.mp h6
  have hT : F ℤ[T;T⁻¹] T = G ℤ[T;T⁻¹] T := inj <| by
    rw [hF, hG, ev, h]
  rw [← ev R v, ← hF, ← hG, hT]

/-- The variable of the field of rational functions is no root of unity. -/
theorem ratFunc_X_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  have h1 : (Polynomial.X : Polynomial ℚ) ^ n = 1 :=
    RatFunc.algebraMap_injective ℚ (by rw [map_pow, RatFunc.algebraMap_X, h, map_one])
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  exact hn h2

/-- The variable of the field of rational functions is neither `1` nor `-1`. -/
theorem ratFunc_X_ne : (RatFunc.X : RatFunc ℚ) ≠ 1 ∧ (RatFunc.X : RatFunc ℚ) ≠ -1 :=
  ⟨fun h => ratFunc_X_pow_ne_one one_ne_zero (by rw [h, one_pow]),
    fun h => ratFunc_X_pow_ne_one two_ne_zero (by rw [h, neg_one_sq])⟩

/-- The quantum integers are the only extension of `(t ^ n - t ^ (-n)) / (t - t⁻¹)`, a rational
function of `t`, to the units of all commutative rings that is compatible with homomorphisms. -/
theorem qInt_eq_of_natural (n : ℤ) (F : ∀ (R : Type) [CommRing R], Rˣ → R)
    (hF : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ),
      f (F R v) = F S (Units.map (f : R →* S) v))
    (h : F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) =
      (RatFunc.X ^ n - RatFunc.X ^ (-n)) / (RatFunc.X - RatFunc.X⁻¹))
    (R : Type) [CommRing R] (v : Rˣ) : qInt v n = F R v := by
  refine eq_of_natural (fun R _ v => qInt v n) F (fun _ _ _ _ f v => map_qInt v f n) hF ?_ R v
  rw [h]
  exact qInt_eq_div _ ratFunc_X_ne.1 ratFunc_X_ne.2 n

/-- The quantum factorials are the only extension of `[1] [2] ⋯ [n]`, a rational function of `t`,
to the units of all commutative rings that is compatible with homomorphisms. -/
theorem qFactorial_eq_of_natural (n : ℕ) (F : ∀ (R : Type) [CommRing R], Rˣ → R)
    (hF : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ),
      f (F R v) = F S (Units.map (f : R →* S) v))
    (h : F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) =
      (∏ l ∈ Finset.Icc 1 n, (RatFunc.X ^ l - RatFunc.X⁻¹ ^ l)) / (RatFunc.X - RatFunc.X⁻¹) ^ n)
    (R : Type) [CommRing R] (v : Rˣ) : qFactorial v n = F R v := by
  refine eq_of_natural (fun R _ v => qFactorial v n) F (fun _ _ _ _ f v => map_qFactorial v f n)
    hF ?_ R v
  rw [h]
  exact (qFactorial_eq_div _ ratFunc_X_ne.1 ratFunc_X_ne.2 n).2

/-- The quantum binomial coefficients are the only extension of the quotient of
`(t ^ r - t ^ (-r)) ⋯ (t ^ (r - p + 1) - t ^ (-(r - p + 1)))` by
`(t ^ p - t ^ (-p)) ⋯ (t - t⁻¹)`, a rational function of `t`, to the units of all commutative
rings that is compatible with homomorphisms. -/
theorem qBinomial_eq_of_natural (r p : ℕ) (F : ∀ (R : Type) [CommRing R], Rˣ → R)
    (hF : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ),
      f (F R v) = F S (Units.map (f : R →* S) v))
    (h : F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) =
      (∏ l ∈ Finset.range p, (RatFunc.X ^ ((r : ℤ) - l) - RatFunc.X ^ (-((r : ℤ) - l)))) /
        ∏ l ∈ Finset.range p, (RatFunc.X ^ ((l : ℤ) + 1) - RatFunc.X ^ (-((l : ℤ) + 1))))
    (R : Type) [CommRing R] (v : Rˣ) : qBinomial v r p = F R v := by
  refine eq_of_natural (fun R _ v => qBinomial v r p) F
    (fun _ _ _ _ f v => map_qBinomial v f r p) hF ?_ R v
  rw [h]
  refine qBinomial_eq_div _ r p fun l _ => ?_
  rw [← pow_mul]
  exact ratFunc_X_pow_ne_one (by omega)

end Natural

end Checks.QuantumNumbers
