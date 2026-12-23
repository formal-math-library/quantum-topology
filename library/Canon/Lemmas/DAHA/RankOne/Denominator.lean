/-
The denominator of the rank-one Demazure–Lusztig operator and its symmetry.
-/
import Canon.DAHA.RankOne.Localization
import Canon.Lemmas.DAHA.RankOne.HeckeUnit

/-!
# The coefficient of the rank-one Demazure–Lusztig operator

For the involution `g = s Y` and `c = (q τ X + κ) / (q⁻¹ X⁻¹ - q X)` one has `g c g + c = -τ`.
The same holds for `g = s` and `c = -(τ + κ X) / (1 - X²)`.

## Main results

* `DAHA.RankOne.reflection_mul_reflection`, `DAHA.RankOne.coefficient_reflection`.
* `DAHA.RankOne.coefficient_involution`.
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The denominator `q⁻¹ X⁻¹ - q X`, as a Laurent polynomial. -/
def operatorDenominator : R[T;T⁻¹] :=
  ((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1

/-- The numerator `q τ X + κ`, as a Laurent polynomial. -/
def operatorNumerator (τ κ : R) : R[T;T⁻¹] :=
  ((q : R) * τ) • T 1 + κ • T 0

/-- The denominator `q⁻¹ X⁻¹ - q X` is nonzero. -/
theorem operatorDenominator_ne_zero : operatorDenominator q ≠ 0 := fun h => by
  have h1 := congrArg (fun f : R[T;T⁻¹] => f.coeff 1) h
  simp [operatorDenominator] at h1

/-- The element `s Y` of `D_q`, an involution. -/
def reflection : DifferenceAlgebra R q :=
  toDifferenceAlgebra q (s q * Y q)

omit [IsDomain R] in
/-- The element `s` is an involution. -/
theorem s_mul_s : s q * s q = (1 : CrossedProduct R q) := by
  rw [s, SkewMonoidAlgebra.single_mul_single, smul_one, one_mul, SkewMonoidAlgebra.one_def]
  congr 1

omit [IsDomain R] in
/-- Moving `s` across an element of the quantum torus applies the inversion to it. -/
theorem s_mul_ofTorus (a : QuantumTorus R q detForm) :
    s q * ofTorus q a = ofTorus q (QuantumTorus.sigma q detForm a) * s q := by
  rw [ofTorus_apply, ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single,
    SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, one_mul, smul_one, mul_one]
  rfl

/-- The element `s Y` squares to one. -/
theorem reflection_mul_reflection : reflection q * reflection q = (1 : DifferenceAlgebra R q) := by
  rw [reflection, ← map_mul, mul_assoc (s q), ← mul_assoc (Y q), ← mul_assoc (s q),
    ← mul_assoc (s q) (Y q), Y, s_mul_ofTorus, QuantumTorus.sigma_e, mul_assoc _ (s q) (s q),
    s_mul_s, mul_one, ← map_mul, QuantumTorus.e_mul_e,
    show detForm (-((0 : ℤ), (1 : ℤ))) ((0 : ℤ), (1 : ℤ)) = 0 from rfl, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul, QuantumTorus.e_zero, map_one, map_one]

/-- Conjugation by `s Y` of a monomial in `X`. -/
theorem reflection_mul_evalX_T (n : ℤ) :
    s q * Y q * evalX q (T n : R[T;T⁻¹]) =
      evalX q (((q ^ (-2 * n) : Rˣ) : R) • T (-n) : R[T;T⁻¹]) * (s q * Y q) := by
  have h1 := evalX_scaleVar_mul q ((0, 1) : ℤ × ℤ) (T n : R[T;T⁻¹])
  have h2 := evalX_invert_mul q (Multiplicative.ofAdd 1) rfl (T n : R[T;T⁻¹])
  rw [scaleVar_T, map_smul, ← zpow_mul, show (-2 * (1 : ℤ)) * n = -2 * n by ring] at h1
  rw [invert_T] at h2
  change evalX q (T (-n)) * s q = s q * evalX q (T n) at h2
  rw [mul_assoc, Y, ← h1, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← h2, mul_assoc, map_smul,
    smul_mul_assoc]

/-- The fraction `1 / f` is a two-sided inverse of the polynomial `f` in `X`. -/
theorem toDifferenceAlgebra_evalX_mul_overPolynomial (f : R[T;T⁻¹]) (hf : f ≠ 0) :
    overPolynomial q f hf * toDifferenceAlgebra q (evalX q f) = 1 ∧
      toDifferenceAlgebra q (evalX q f) * overPolynomial q f hf = 1 :=
  ⟨(OreLocalization.numeratorUnit
      ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩).inv_val,
    (OreLocalization.numeratorUnit
      ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩).val_inv⟩

/-- The identity `g c g + c = -τ` for the coefficient `c`. -/
theorem coefficient_reflection (τ κ : R) :
    reflection q * (toDifferenceAlgebra q (evalX q (operatorNumerator q τ κ)) *
        overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)) * reflection q +
      toDifferenceAlgebra q (evalX q (operatorNumerator q τ κ)) *
        overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) =
      -algebraMap R (DifferenceAlgebra R q) τ := by
  set g := reflection q with hg
  set n := toDifferenceAlgebra q (evalX q (operatorNumerator q τ κ)) with hn
  set d := toDifferenceAlgebra q (evalX q (operatorDenominator q)) with hd
  set u := overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) with hu
  obtain ⟨hud, hdu⟩ :=
    toDifferenceAlgebra_evalX_mul_overPolynomial q _ (operatorDenominator_ne_zero q)
  rw [← hd, ← hu] at hud hdu
  have hgg : g * g = 1 := reflection_mul_reflection q
  have mono (m : ℤ) : g * toDifferenceAlgebra q (evalX q (T m : R[T;T⁻¹])) =
      ((q ^ (-2 * m) : Rˣ) : R) • toDifferenceAlgebra q (evalX q (T (-m) : R[T;T⁻¹])) * g := by
    rw [hg, reflection, ← map_smul, ← map_smul, ← map_mul, ← map_mul, reflection_mul_evalX_T]
  have hgd : g * d = -(d * g) := by
    have e1 : ((q⁻¹ : Rˣ) : R) * ((q ^ (-2 * (-1) : ℤ) : Rˣ) : R) = q := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      norm_num
    have e2 : ((q : Rˣ) : R) * ((q ^ (-2 * 1 : ℤ) : Rˣ) : R) = ↑q⁻¹ := by
      rw [← Units.val_mul]
      nth_rw 1 [← zpow_one q]
      rw [← zpow_add]
      norm_num
    rw [hd, operatorDenominator, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
      mul_sub, mul_smul_comm, mul_smul_comm, mono, mono, smul_mul_assoc, smul_mul_assoc,
      smul_smul, smul_smul, e1, e2, sub_mul, smul_mul_assoc, smul_mul_assoc, neg_sub, neg_neg]
  have hgu : g * u = -(u * g) := by
    have h : d * g = -(g * d) := by rw [hgd, neg_neg]
    calc g * u = u * d * (g * u) := by rw [hud, one_mul]
      _ = u * (d * g) * u := by simp only [mul_assoc]
      _ = -(u * (g * d) * u) := by
        rw [h]
        exact (congrArg (· * u) (mul_neg u (g * d))).trans (neg_mul _ u)
      _ = _ := by rw [mul_assoc u, mul_assoc g, hdu, mul_one]
  have hτ : n - g * n * g = -(τ • d) := by
    have e1 : ((q : R) * τ) * ((q ^ (-2 : ℤ) : Rˣ) : R) = τ * ↑q⁻¹ := by
      rw [mul_right_comm, ← Units.val_mul]
      nth_rw 1 [← zpow_one q]
      rw [← zpow_add, mul_comm]
      norm_num
    rw [hn, hd, operatorNumerator, operatorDenominator, map_add, map_sub, map_smul, map_smul,
      map_smul, map_smul, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, mul_add,
      add_mul, mul_smul_comm, mul_smul_comm, mono, mono, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, hgg, mul_one, mul_one, smul_smul,
      e1]
    simp only [smul_sub, smul_smul, mul_zero, neg_zero, zpow_zero, Units.val_one, mul_one,
      one_smul, mul_comm τ (q : R)]
    abel
  calc g * (n * u) * g + n * u = (g * n * g) * (g * u * g) + n * u := by
        rw [show g * n * g * (g * u * g) = g * n * (g * g) * (u * g) by noncomm_ring, hgg]
        noncomm_ring
    _ = (n - g * n * g) * u := by
        rw [hgu, show -(u * g) * g = -u from
          (neg_mul (u * g) g).trans (by rw [mul_assoc, hgg, mul_one]),
          show g * n * g * -u = -(g * n * g * u) from mul_neg _ u]
        exact (neg_add_eq_sub _ _).trans (sub_mul n _ u).symm
    _ = -(τ • (d * u)) := by
        rw [hτ]
        exact (neg_mul (τ • d) u).trans (congrArg Neg.neg (smul_mul_assoc τ d u))
    _ = _ := by rw [hdu, Algebra.algebraMap_eq_smul_one]

/-- The denominator `1 - X²` is nonzero. -/
theorem T_zero_sub_T_two_ne_zero : (T 0 - T 2 : R[T;T⁻¹]) ≠ 0 := fun h => by
  have h1 := congrArg (fun f : R[T;T⁻¹] => f.coeff 0) h
  simp at h1

/-- The identity `s c s + c = -τ` for the coefficient `c = -(τ + κ X) / (1 - X²)`. -/
theorem coefficient_involution (τ κ : R) :
    toDifferenceAlgebra q (s q) * (toDifferenceAlgebra q (evalX q (-(τ • T 0 + κ • T 1))) *
        overPolynomial q (T 0 - T 2) T_zero_sub_T_two_ne_zero) * toDifferenceAlgebra q (s q) +
      toDifferenceAlgebra q (evalX q (-(τ • T 0 + κ • T 1))) *
        overPolynomial q (T 0 - T 2) T_zero_sub_T_two_ne_zero =
      -algebraMap R (DifferenceAlgebra R q) τ := by
  let E := (toDifferenceAlgebra (R := R) q).comp (evalX q)
  set g := toDifferenceAlgebra q (s q)
  set n : R[T;T⁻¹] := -(τ • T 0 + κ • T 1) with hn
  set d : R[T;T⁻¹] := T 0 - T 2 with hdef
  have hd' : invert d ≠ 0 := fun e =>
    T_zero_sub_T_two_ne_zero (invert.injective (e.trans (map_zero _).symm))
  obtain ⟨hud, hdu⟩ :=
    toDifferenceAlgebra_evalX_mul_overPolynomial q d T_zero_sub_T_two_ne_zero
  obtain ⟨hud', -⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q (invert d) hd'
  set u := overPolynomial q d T_zero_sub_T_two_ne_zero
  set u' := overPolynomial q (invert d) hd'
  have hud : u * E d = 1 := hud
  have hdu : E d * u = 1 := hdu
  have hud' : u' * E (invert d) = 1 := hud'
  have hgg : g * g = 1 := by rw [← map_mul, s_mul_s, map_one]
  have hgE : ∀ f, g * E f = E (invert f) * g := fun f => by
    show g * toDifferenceAlgebra q (evalX q f) = toDifferenceAlgebra q (evalX q (invert f)) * g
    rw [← map_mul, ← map_mul]
    exact congrArg _ (evalX_invert_mul q (Multiplicative.ofAdd 1) rfl f).symm
  have hgu : g * u = u' * g := by
    calc g * u = u' * (E (invert d) * g) * u := by rw [← mul_assoc u', hud', one_mul]
      _ = u' * g * (E d * u) := by rw [← hgE]; noncomm_ring
      _ = u' * g := by rw [hdu, mul_one]
  have hgc : g * (E n * u) * g = E (invert n) * u' := by
    rw [← mul_assoc g, hgE, mul_assoc (E (invert n)), hgu, mul_assoc, mul_assoc, hgg, mul_one]
  have hsum : (E (invert n) * u' + E n * u) * (E d * E (invert d)) =
      E (invert n * d + n * invert d) := by
    rw [add_mul, ← map_mul E d, mul_comm d, map_mul E, mul_assoc, ← mul_assoc u', hud', one_mul,
      ← map_mul E (invert d), mul_comm (invert d), map_mul E, mul_assoc, ← mul_assoc u, hud,
      one_mul, map_add, map_mul, map_mul]
  have hpoly : invert n * d + n * invert d = -(τ • (d * invert d)) := by
    have hxy : T 1 * T (-1) = (1 : R[T;T⁻¹]) := by rw [← T_add]; simp
    simp only [n, d, map_neg, map_add, map_sub, map_mul, map_one, invert_C, invert_T, smul_eq_C_mul,
      show (2 : ℤ) = 1 + 1 from rfl, neg_add_rev, T_add, T_zero]
    linear_combination (C κ * (T 1 + T (-1)) + C τ * (T 1 * T (-1) + 1)) * hxy
  have hval : E (invert n * d + n * invert d) =
      -algebraMap R (DifferenceAlgebra R q) τ * (E d * E (invert d)) := by
    rw [hpoly, map_neg, map_smul, map_mul, Algebra.smul_def]
    exact (neg_mul (algebraMap R (DifferenceAlgebra R q) τ) _).symm
  have hinv : E d * E (invert d) * (u' * u) = 1 := by
    have h1 : E (invert d) * u' = 1 :=
      (toDifferenceAlgebra_evalX_mul_overPolynomial q (invert d) hd').2
    rw [mul_assoc, ← mul_assoc (E (invert d)), h1, one_mul, hdu]
  have h := congrArg (· * (u' * u)) (hsum.trans hval)
  simp only [mul_assoc _ (E d * E (invert d)), hinv, mul_one] at h
  rw [← h, ← hgc]
  rfl

end DAHA.RankOne

end
