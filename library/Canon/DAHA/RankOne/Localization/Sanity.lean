import Canon.DAHA.RankOne.Localization
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the localisation at the polynomials in `X`

* `X` and `1 - X` are inverted; `0`, `Y` and `s` are not among the denominators.
* The crossed product embeds, and every element is a left fraction.
* `1 / (1 - X)` is no element of the crossed product, and `s` carries `1 / f(X)` across to
  `1 / f(X⁻¹)`.
-/

noncomputable section

namespace LocalizationSanity

open Skein DAHA.RankOne LaurentPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

theorem X_mem : X q ∈ polynomialsInX q := by
  refine (mem_polynomialsInX_iff q).2 ⟨T 1, fun h => ?_, ?_⟩
  · exact evalX_ne_zero q (isUnit_T 1).ne_zero (by rw [h, map_zero])
  · rw [evalX_T]; rfl

theorem one_sub_T_ne_zero : (1 - T 1 : R[T;T⁻¹]) ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← T_zero] at h
  have h' := congrArg (fun f : R[T;T⁻¹] => f.coeff 0) h
  simp only [T, AddMonoidAlgebra.coeff_single] at h'
  simp at h'

theorem one_sub_X_mem : 1 - X q ∈ polynomialsInX q := by
  refine (mem_polynomialsInX_iff q).2 ⟨1 - T 1, one_sub_T_ne_zero, ?_⟩
  rw [map_sub, map_one, evalX_T]
  rfl

theorem zero_not_mem : (0 : CrossedProduct R q) ∉ polynomialsInX q := by
  rintro h
  obtain ⟨f, hf, e⟩ := (mem_polynomialsInX_iff q).1 h
  exact evalX_ne_zero q hf e

theorem Y_not_mem : Y q ∉ polynomialsInX q := by
  rintro h
  obtain ⟨f, hf, e⟩ := (mem_polynomialsInX_iff q).1 h
  rw [evalX_eq, Y, ofTorus_apply, ofTorus_apply] at e
  have e' := congrArg (fun x : CrossedProduct R q =>
    QuantumTorus.coeff q detForm (x.coeff 1) (0, 1)) e
  have hz : ∀ g : R[T;T⁻¹], QuantumTorus.coeff q detForm (torusX q g) (0, 1) = 0 := by
    intro g
    induction g using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | C_mul_T n a => simp [← LaurentPolynomial.smul_eq_C_mul, torusX_T, QuantumTorus.coeff_e]
  simp [hz, QuantumTorus.coeff_e] at e'

theorem s_not_mem : s q ∉ polynomialsInX q := by
  rintro h
  obtain ⟨f, hf, e⟩ := (mem_polynomialsInX_iff q).1 h
  rw [evalX_eq, ofTorus_apply, s] at e
  have e' := congrArg (fun x : CrossedProduct R q => x.coeff (Multiplicative.ofAdd 1)) e
  have : Nontrivial (QuantumTorus R q detForm) := ⟨⟨_, _, QuantumTorus.e_ne_zero (0 : ℤ × ℤ)⟩⟩
  simp at e'

theorem eq_zero_of_evalX_mul {f : R[T;T⁻¹]} (hf : f ≠ 0) {a : CrossedProduct R q}
    (h : evalX q f * a = 0) : a = 0 := by
  ext g
  have h1 := congrArg (fun b : CrossedProduct R q => b.coeff g) h
  rw [evalX_eq, ofTorus_apply] at h1
  simp only [SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_left fun e =>
    hf (injective_torusX q (e.trans (map_zero (torusX q)).symm))

/-- The crossed product embeds in the algebra of fractions. -/
theorem toDifferenceAlgebra_injective : Function.Injective (toDifferenceAlgebra q) := by
  intro a b h
  obtain ⟨u, v, h1, h2⟩ := (OreLocalization.oreDiv_eq_iff).1
    (show a /ₒ (1 : polynomialsInX q) = b /ₒ 1 from h)
  simp only [OneMemClass.coe_one, mul_one] at h2
  rw [← h2] at h1
  simp only [Submonoid.smul_def, smul_eq_mul] at h1
  obtain ⟨f, hf, e⟩ := (mem_polynomialsInX_iff q).1 u.2
  rw [← e] at h1
  refine (sub_eq_zero.1 ?_).symm
  have h3 : evalX q f * (b - a) = 0 := by rw [mul_sub, h1, sub_self]
  exact eq_zero_of_evalX_mul q hf h3

/-- A nonzero polynomial in `X` becomes invertible. -/
theorem evalX_mul_overPolynomial (f : R[T;T⁻¹]) (hf : f ≠ 0) :
    overPolynomial q f hf * toDifferenceAlgebra q (evalX q f) = 1 ∧
      toDifferenceAlgebra q (evalX q f) * overPolynomial q f hf = 1 :=
  ⟨OreLocalization.mul_inv 1 ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩,
    OreLocalization.mul_inv ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩ 1⟩

/-- The fraction `a / f(X)` is the image of `a`, multiplied by `1 / f(X)` from the left. -/
theorem oreDiv_eq (f : R[T;T⁻¹]) (hf : f ≠ 0) (a : CrossedProduct R q) :
    a /ₒ ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩ =
      overPolynomial q f hf * toDifferenceAlgebra q a := by
  rw [overPolynomial]
  show _ = _ * (a /ₒ (1 : polynomialsInX q))
  rw [OreLocalization.one_div_mul, one_mul]

/-- Every element is a left fraction. -/
theorem exists_eq_overPolynomial_mul (x : DifferenceAlgebra R q) :
    ∃ (f : R[T;T⁻¹]) (hf : f ≠ 0) (a : CrossedProduct R q),
      x = overPolynomial q f hf * toDifferenceAlgebra q a := by
  induction x using OreLocalization.ind with
  | _ a u =>
    obtain ⟨f, hf, e⟩ := (mem_polynomialsInX_iff q).1 u.2
    refine ⟨f, hf, a, ?_⟩
    have hu : u = ⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩ := Subtype.ext e.symm
    rw [hu, oreDiv_eq]

/-- `s` carries `1 / f(X)` across to `1 / f(X⁻¹)`. -/
theorem s_mul_overPolynomial (f : R[T;T⁻¹]) (hf : f ≠ 0) (hf' : invert f ≠ 0) :
    toDifferenceAlgebra q (s q) * overPolynomial q f hf =
      overPolynomial q (invert f) hf' * toDifferenceAlgebra q (s q) := by
  have h := congrArg (toDifferenceAlgebra q) (evalX_invert_mul q _ rfl f)
  rw [map_mul, map_mul] at h
  have h1 := evalX_mul_overPolynomial q f hf
  have h2 := evalX_mul_overPolynomial q (invert f) hf'
  calc toDifferenceAlgebra q (s q) * overPolynomial q f hf
      = overPolynomial q (invert f) hf' * (toDifferenceAlgebra q (evalX q (invert f)) *
          toDifferenceAlgebra q (s q)) * overPolynomial q f hf := by
        rw [← mul_assoc (overPolynomial q (invert f) hf'), h2.1, one_mul]
    _ = _ := by rw [s, h, mul_assoc, mul_assoc, h1.2, mul_one]

/-- `1 - X` has no inverse in the crossed product. -/
theorem inv_one_sub_X_not_mem_range :
    overPolynomial (1 : ℚˣ) (1 - T 1) one_sub_T_ne_zero ∉
      Set.range (toDifferenceAlgebra (1 : ℚˣ)) := by
  rintro ⟨a, ha⟩
  have h := (evalX_mul_overPolynomial (1 : ℚˣ) (1 - T 1) one_sub_T_ne_zero).2
  rw [← ha, ← map_mul] at h
  have h' := toDifferenceAlgebra_injective (1 : ℚˣ) (h.trans (map_one _).symm)
  rw [evalX_eq, ofTorus_apply] at h'
  have hc := congrArg (fun x : CrossedProduct ℚ 1 => x.coeff 1) h'
  rw [← T_zero, map_sub, torusX_T, torusX_T, SkewMonoidAlgebra.coeff_single_one_mul,
    SkewMonoidAlgebra.one_def, SkewMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
  have hlift := congrArg (QuantumTorus.lift (B := ℚ) (q := (1 : ℚˣ)) (ω := detForm)
    (fun _ => 1) (by simp) rfl) hc
  simp [QuantumTorus.lift_e] at hlift

/-- The denominators `1 - X²` and `1 - q² X²` of the operators are inverted. -/
theorem one_sub_sq_mem (c : Rˣ) :
    evalX q (1 - (c : R) • T 2) ∈ polynomialsInX q := by
  refine (mem_polynomialsInX_iff q).2 ⟨_, fun h => ?_, rfl⟩
  have h' := congrArg (fun f : R[T;T⁻¹] => f.coeff 0) h
  simp only [← T_zero, T, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h'
  simp at h'

/-- In `D_q` the generators keep `X Y = q² Y X`. -/
theorem X_mul_Y : toDifferenceAlgebra q (X q) * toDifferenceAlgebra q (Y q) =
    ((q ^ 2 : Rˣ) : R) • (toDifferenceAlgebra q (Y q) * toDifferenceAlgebra q (X q)) := by
  rw [← map_mul, ← map_mul, ← map_smul, X, Y, ← map_mul, ← map_mul, ← map_smul,
    QuantumTorus.e_mul_e_comm]
  rfl

/-- `Y` shifts the variable of a fraction: `Y f(X)⁻¹ = f(q⁻² X)⁻¹ Y`. -/
theorem Y_mul_overPolynomial (f : R[T;T⁻¹]) (hf : f ≠ 0) :
    toDifferenceAlgebra q (Y q) * overPolynomial q f hf =
      overPolynomial q (scaleVar (q ^ (-2 : ℤ)) f) (scaleVar_ne_zero _ hf) *
        toDifferenceAlgebra q (Y q) := by
  have h := congrArg (toDifferenceAlgebra q) (evalX_scaleVar_mul q (0, 1) f)
  rw [map_mul, map_mul] at h
  change toDifferenceAlgebra q (evalX q (scaleVar (q ^ (-2 * 1 : ℤ)) f)) *
    toDifferenceAlgebra q (Y q) = toDifferenceAlgebra q (Y q) * _ at h
  rw [mul_one] at h
  have h1 := evalX_mul_overPolynomial q f hf
  have h2 := evalX_mul_overPolynomial q _ (scaleVar_ne_zero (q ^ (-2 : ℤ)) hf)
  calc toDifferenceAlgebra q (Y q) * overPolynomial q f hf
      = overPolynomial q _ (scaleVar_ne_zero (q ^ (-2 : ℤ)) hf) *
          (toDifferenceAlgebra q (evalX q (scaleVar (q ^ (-2 : ℤ)) f)) *
            toDifferenceAlgebra q (Y q)) * overPolynomial q f hf := by
        rw [← mul_assoc (overPolynomial q _ _), h2.1, one_mul]
    _ = _ := by rw [h, mul_assoc, mul_assoc, h1.2, mul_one]

end LocalizationSanity

end
