/-
The values of the torus knots with two strands at the colour of one box.
-/
import Canon.Lemmas.DAHA.TypeA.ColumnTrefoil

/-!
# Torus knots with two strands

The value of the torus knot `(2p + 1, 2)` at the colour of one box is in every rank a monomial times
`∑_{i ≤ p} (q t)^i - q t^N ∑_{i < p} (q t)^i`.

## Main results

* `DAHA.TypeA.stableWord_twoStrands`: the stable value of the word.
* `DAHA.TypeA.evaluation_twoStrands_variableSum`: the value at the sum of the variables.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

/-- The word `τ₊^p τ₋²` of the torus knot `(2p + 1, 2)`. -/
def twoStrandWord (p : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.of 0 ^ p * (FreeGroup.of 1 * FreeGroup.of 1)

/-- The first column of the matrix of the word is `(2p + 1, 2)`. -/
theorem modularImage_twoStrandWord (p : ℕ) :
    (modularImage (twoStrandWord p)).1 = !![2 * (p : ℤ) + 1, (p : ℤ); 2, 1] := by
  have h1 : (modularImage (FreeGroup.of 1 * FreeGroup.of 1)).1 = !![1, 0; 2, 1] := by decide
  have h0 : (modularImage (FreeGroup.of 0)).1 = !![1, 1; 0, 1] := by decide
  have hp : (modularImage (FreeGroup.of 0 ^ p)).1 = !![1, (p : ℤ); 0, 1] := by
    induction p with
    | zero => simp [Matrix.one_fin_two]
    | succ p ih =>
      rw [pow_succ, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, h0]
      simp [add_comm]
  rw [twoStrandWord, map_mul, Matrix.SpecialLinearGroup.coe_mul, hp, h1]
  simp [mul_comm, add_comm]

/-- The letters of the word, without the last one. -/
def twoStrandLetters (p : ℕ) : List Bool :=
  List.replicate p true ++ false :: (List.replicate p true ++ [false])

/-- The series of the images of the powers of `x`, at `x = 1` and `h_l = 1 - a`. -/
theorem map_stableValue_blockSeries : PowerSeries.map stableValue blockSeries =
    (1 - C (MvPolynomial.X 2 * MvPolynomial.X 0) * X) *
      (geomSeries (MvPolynomial.X 1 * MvPolynomial.X 0) * geomSeries 1) := by
  have hX : stableValue Polynomial.X = 1 := by simp [stableValue]
  have h0 : stableValue (stableCoef (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
    simp [stableValue, stableCoef]
  have h1 : stableValue (stableCoef (MvPolynomial.X 1)) = MvPolynomial.X 1 := by
    simp [stableValue, stableCoef]
  have hs : PowerSeries.map stableValue (PowerSeries.map Polynomial.C stableSeries) =
      ratioSeries (MvPolynomial.X 2) 1 := by
    ext1 l
    cases l with
    | zero => simp [stableSeries, ratioSeries, geomSeries]
    | succ l => simp [stableSeries, ratioSeries, coeff_succ_one_sub_mul, coeff_geomSeries,
        stableValue]
  have hr : ∀ (a : StableRing) (φ : StableRing⟦X⟧), PowerSeries.map stableValue (rescale a φ) =
      rescale (stableValue a) (PowerSeries.map stableValue φ) := fun a φ => by
    ext l : 1; simp [coeff_rescale]
  rw [blockSeries, shiftedSeries, map_mul, map_mul, map_mul, hr, hs,
    map_ratioSeries (A := StableRing), map_ratioInvSeries (A := StableRing),
    map_geomSeries (A := StableRing), map_mul, map_mul, hX, h0, h1, rescale_ratioSeries]
  have h2 := ratioSeries_mul_geomSeries (A := MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1) 1
  have h3 := one_sub_mul_geomSeries (A := MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0)
  simp only [mul_one] at h2 ⊢
  rw [← h2, ratioInvSeries, ratioSeries]
  linear_combination (1 - C (MvPolynomial.X 2 * MvPolynomial.X 0) * X) *
    ratioSeries (MvPolynomial.X 1) 1 * geomSeries (MvPolynomial.X 1 * MvPolynomial.X 0) *
      geomSeries (MvPolynomial.X 1) * h3

/-- **The stable value of the word** of the torus knot `(2p + 1, 2)`. -/
theorem stableWord_twoStrands (p : ℕ) : stableWord (twoStrandLetters p) =
    ∑ i ∈ Finset.range (p + 1), (MvPolynomial.X 1 * MvPolynomial.X 0) ^ i -
      MvPolynomial.X 2 * MvPolynomial.X 0 *
        ∑ i ∈ Finset.range p, (MvPolynomial.X 1 * MvPolynomial.X 0) ^ i := by
  have hrun : ∀ (p : ℕ) w, stableRun (List.replicate p true ++ w) =
      Polynomial.X ^ p * stableRun w := fun p w => by
    induction p with
    | zero => simp
    | succ p ih => rw [List.replicate_succ, List.cons_append, stableRun, ih, pow_succ', mul_assoc]
  have hY : stableY (Polynomial.X ^ p * 1) = coeff p blockSeries := by
    rw [mul_one, show (Polynomial.X ^ p : StableRing) = Polynomial.monomial p 1 from
      Polynomial.X_pow_eq_monomial p, stableY_monomial, map_one, mul_one]
  have hG : ∀ p, coeff p
      (geomSeries (MvPolynomial.X 1 * MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) * geomSeries 1) =
        ∑ i ∈ Finset.range (p + 1), (MvPolynomial.X 1 * MvPolynomial.X 0) ^ i := fun p => by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [coeff_geomSeries]
  rw [stableWord, twoStrandLetters, hrun, stableRun, hrun, stableRun, stableRun, stableY_one, hY,
    map_mul, ← coeff_map, map_stableValue_blockSeries, map_pow,
    show stableValue Polynomial.X = 1 by simp [stableValue], one_pow, one_mul]
  cases p with
  | zero => simp [geomSeries]
  | succ p => rw [coeff_succ_one_sub_mul, hG, hG]

section Values

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-- The word at `X_1`. -/
theorem scalarTauWord_twoStrands_xUnit (p : ℕ) :
    scalarTauWord n q e v c (twoStrandWord p)
        ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
      ((c ^ (2 - 2 * p : ℤ) : Kˣ) : K) •
        letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
          ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
            (twoStrandLetters p ++ [true]) := by
  have hw := fun w => scalarTauWord_letterProd (n := n) (q := q) (e := e) (v := v) (c := c) w
  have hplus : ∀ (p : ℕ) w, plusLetters (List.replicate p true ++ w) =
      List.replicate p true ++ plusLetters w := fun p w => by
    induction p with
    | zero => simp
    | succ p ih => rw [List.replicate_succ, List.cons_append, plusLetters, ih, List.cons_append]
  have hcons : ∀ (p : ℕ) (w : List Bool), List.replicate p true ++ true :: w =
      List.replicate (p + 1) true ++ w := fun p w => by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  have hstep : ∀ p, plusLetters (twoStrandLetters p ++ [true]) =
      twoStrandLetters (p + 1) ++ [true] := fun p => by
    simp only [twoStrandLetters, List.append_assoc, List.cons_append, List.nil_append, hplus,
      plusLetters, hcons]
  induction p with
  | zero =>
    have h1 := (hw [true]).2
    have h2 := (hw [false, true]).2
    simp only [minusLetters] at h1 h2
    have hx : ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
        letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
          ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) [true] := by simp [letterProd]
    rw [twoStrandWord, pow_zero, one_mul, map_mul, AlgEquiv.mul_apply]
    conv_lhs => rw [hx]
    rw [h1, map_smul, h2, smul_smul, ← Units.val_mul, ← zpow_add]
    simp [twoStrandLetters]
  | succ p ih =>
    have hc : (twoStrandLetters p ++ [true]).count false = 2 := by
      simp [twoStrandLetters, List.count_replicate]
    rw [show twoStrandWord (p + 1) = FreeGroup.of 0 * twoStrandWord p by
      rw [twoStrandWord, twoStrandWord, pow_succ', mul_assoc], map_mul, AlgEquiv.mul_apply, ih,
      map_smul, (hw _).1, hstep, hc, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The value of the word at `X_1`. -/
theorem evaluation_twoStrands_xUnit (p : ℕ) :
    scaledEvaluation n q e v (scalarTauWord n q e v c (twoStrandWord p)
        ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) =
      ((c ^ (2 - 2 * p : ℤ) * ((e * q⁻¹) ^ (p + 2) * v ^ (-(n * (2 * p + 3) : ℤ))) : Kˣ) : K) *
        (∑ i ∈ Finset.range (p + 1), ((v : K) ^ 2 * q) ^ i -
          ((v : K) ^ 2) ^ (n + 1) * q * ∑ i ∈ Finset.range p, ((v : K) ^ 2 * q) ^ i) := by
  have hpair : pairCount (twoStrandLetters p) = p := by
    have h1 : ∀ (p : ℕ) w, pairCount (List.replicate p true ++ w) = pairCount w := fun p w => by
      induction p with
      | zero => simp
      | succ p ih => rw [List.replicate_succ, List.cons_append, pairCount, ih]
    simp [twoStrandLetters, h1, pairCount]
  have hc : (twoStrandLetters p).count false = 2 := by
    simp [twoStrandLetters, List.count_replicate]
  have hl : (twoStrandLetters p).length = 2 * p + 2 := by
    simp [twoStrandLetters]
    ring
  rw [scalarTauWord_twoStrands_xUnit, map_smul, evaluation_letterProd, hpair, hc, hl,
    stableWord_twoStrands, smul_eq_mul, ← mul_assoc, ← Units.val_mul]
  congr 1
  simp

/-- **The value of the word at the sum of the variables.** -/
theorem evaluation_twoStrands_variableSum (hv : (v : K) ^ 2 ≠ 1) (p : ℕ) :
    scaledEvaluation n q e v
        (scalarTauWord n q e v c (twoStrandWord p) (scaledOfLaurent (variableSum K n))) =
      evalRho v (variableSum K n) *
        ((c ^ (2 - 2 * p : ℤ) * ((e * q⁻¹) ^ (p + 2) * v ^ (-(n * (2 * p + 2) : ℤ))) : Kˣ) : K) *
        (∑ i ∈ Finset.range (p + 1), ((v : K) ^ 2 * q) ^ i -
          ((v : K) ^ 2) ^ (n + 1) * q * ∑ i ∈ Finset.range p, ((v : K) ^ 2 * q) ^ i) := by
  simp only [variableSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_eps, evaluation_word_x hv (Nat.le_of_lt_succ j.2), evaluation_twoStrands_xUnit,
    show evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) by
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply],
    ← mul_assoc, ← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [mul_left_comm, mul_left_comm (v ^ (2 * (j : ℤ) - n)), mul_left_comm (v ^ (2 * (j : ℕ))),
    mul_left_comm (v ^ (2 * (j : ℤ) - n)), ← zpow_natCast v (2 * (j : ℕ)), ← zpow_add, ← zpow_add]
  congr 3
  push_cast
  ring

end Values

end DAHA.TypeA

end
