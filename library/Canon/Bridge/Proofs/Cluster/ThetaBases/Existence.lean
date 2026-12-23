/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Uniqueness
import Canon.Lemmas.Cluster.Scattering.FamilyMap
import Canon.Lemmas.Cluster.Scattering.Unscale
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Integral

/-!
# Cluster scattering diagrams with multipliers exist

A matrix with injective `p*` that is skew-symmetric on the exchangeable indices has a compatible
quantisation. Its quantum series whose incoming logarithm is that of the powers `d j / D` of the
quantum dilogarithms has wall functions over `ℚ[T;T⁻¹]`, which at `T = 1` give the cluster
scattering diagram for the multipliers over every field of characteristic `0`.

## Main statements

* `Cluster.exists_isScalarCompatible`;
* `Cluster.exists_isClusterDiagram`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open scoped LaurentPolynomial
open Canon.QuantumSeed (qUnit seriesExponent seriesMul seriesLog incomingLog leftFactor
  middleFactor rightFactor axisSeries coeff_axisSeries axisSeries_mul axisSeries_eq_one
  axisSeries_one axisSeries_sub axisSeries_pow isFactorizationAt_factors truncatedLog wallSlope
  derivative_eq_mul eq_of_derivative_eq_mul seriesPairing_single_exponent wallUnit
  rescale_axisSeries IsScatteringSeries existsUnique_isScatteringSeries existsUnique_triangular
  scatteringStep scatteringStep_congr)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- A matrix with injective `p*`, skew-symmetric on the exchangeable indices, has a compatible
quantisation. -/
theorem exists_isScalarCompatible (hB : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective B.mulVec) :
    ∃ (Λ : Matrix ι ι ℤ) (c : ℤ), IsScalarCompatible B Λ c := by
  classical
  set M : Matrix ι ex ℚ := B.map (Int.cast : ℤ → ℚ)
  have hM : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    choose w hw using hb
    have h0 : B *ᵥ w = B *ᵥ 0 := funext fun i => Int.cast_injective (α := ℚ) (by
      have h := congrFun (show M *ᵥ v = 0 by simpa using hv) i
      simp only [mulVec, dotProduct, M, Matrix.map_apply, Pi.zero_apply] at h ⊢
      push_cast
      calc (∑ j, (B i j : ℚ) * (w j : ℚ)) = ∑ j, (B i j : ℚ) * (((b : ℤ) : ℚ) * v j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            simpa [Algebra.smul_def] using hw j
        _ = ∑ j, (B i j : ℚ) * 0 := by
            rw [show (∑ j, (B i j : ℚ) * (((b : ℤ) : ℚ) * v j)) =
              ((b : ℤ) : ℚ) * ∑ j, (B i j : ℚ) * v j by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _,
              h, mul_zero]
            simp)
    funext j
    have h := hw j
    rw [hinj h0] at h
    have hb0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)
    simpa [Algebra.smul_def, hb0] using h.symm
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hM
  set L : Matrix ex ι ℚ := LinearMap.toMatrix' g
  have hL : L * M = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  set E : Matrix ι ex ℚ := Matrix.of fun i j => if i = j then 1 else 0
  set A : Matrix ex ex ℚ := Eᵀ * M
  have hA : Aᵀ = -A := by
    ext i j
    rw [Matrix.neg_apply]
    simp only [A, E, M, transpose_apply, mul_apply, of_apply, Matrix.map_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hB j i]
    push_cast
    ring
  set Λ₀ : Matrix ι ι ℚ := E * L - Lᵀ * Eᵀ + Lᵀ * A * L
  have hskew : Λ₀ᵀ = -Λ₀ := by
    simp only [Λ₀, transpose_add, transpose_sub, transpose_mul, transpose_transpose, hA,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hcomp : Λ₀ * M = E := by
    rw [show Λ₀ * M = E * (L * M) - Lᵀ * A + Lᵀ * A * (L * M) by
      simp only [Λ₀, A, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc], hL, Matrix.mul_one,
      Matrix.mul_one, sub_add_cancel]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : ι × ι => Λ₀ p.1 p.2
  choose Λ hΛ using hb
  have hΛ' : ∀ i j, (Λ (i, j) : ℚ) = ((b : ℤ) : ℚ) * Λ₀ i j := fun i j => by
    simpa [Algebra.smul_def] using hΛ (i, j)
  -- the square makes the multiplier positive
  refine ⟨Matrix.of fun i j => (b : ℤ) * Λ (i, j), (b : ℤ) * b, ?_, fun i j => ?_, fun i j => ?_⟩
  · exact mul_self_pos.2 (nonZeroDivisors.ne_zero b.2)
  · refine Int.cast_injective (α := ℚ) ?_
    have h := congrFun (congrFun hskew j) i
    rw [transpose_apply, Matrix.neg_apply] at h
    simp only [of_apply]
    push_cast
    rw [hΛ', hΛ', h]
    ring
  · refine Int.cast_injective (α := ℚ) ?_
    have h := congrFun (congrFun hcomp i) j
    simp only [mul_apply, M, Matrix.map_apply, E, of_apply] at h
    simp only [mul_apply, of_apply, apply_ite (Int.cast : ℤ → ℚ), Int.cast_sum, Int.cast_mul,
      Int.cast_zero, hΛ']
    rw [show (∑ l, ((b : ℤ) : ℚ) * (((b : ℤ) : ℚ) * Λ₀ i l) * (B l j : ℚ)) =
      ((b : ℤ) : ℚ) * ((b : ℤ) : ℚ) * ∑ l, Λ₀ i l * (B l j : ℚ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring, h, mul_ite,
      mul_one, mul_zero]

variable {Λ : Matrix ι ι ℤ} {c : ℤ}

/-- The incoming logarithm with the weight `r j` on the axis of `j`. -/
def weightedLog (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (r : ex → ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  (∑ j : ex, if n = Finsupp.single j (n j) then (r j : RatFunc ℚ) else 0) * incomingLog B Λ n

/-- Every weighted incoming logarithm is that of a series. -/
theorem exists_series_weightedLog (hΛ : ∀ i j, Λ i j = -Λ j i) (r : ex → ℚ) :
    ∃ g : (ex →₀ ℕ) → RatFunc ℚ, g 0 = 1 ∧ ∀ n, n ≠ 0 →
      seriesLog B Λ (middleFactor B Λ (seriesExponent B n) g) n = weightedLog B Λ r n := by
  classical
  obtain ⟨g, hg, -⟩ := existsUnique_triangular
    (fun g n => if n = 0 then 1 else
      scatteringStep B Λ g n - incomingLog B Λ n + weightedLog B Λ r n)
    fun g g' n h => by simp only [scatteringStep_congr B Λ hΛ g g' n h]
  refine ⟨g, (hg 0).trans (if_pos rfl), fun n hn => ?_⟩
  have h := hg n
  simp only [scatteringStep, if_neg hn] at h
  linear_combination h

omit [DecidableEq ι] in
/-- The logarithm of the middle factor of a series along an axis gives the derivative of the
series there. -/
theorem derivative_axisSeries (hΛ : ∀ i j, Λ i j = -Λ j i) (i : ex)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1) {w : (ex →₀ ℕ) → RatFunc ℚ}
    (hw : ∀ n, n ≠ 0 → seriesLog B Λ (middleFactor B Λ (seriesExponent B n) g) n = w n) :
    PowerSeries.derivative (RatFunc ℚ) (axisSeries i g) = axisSeries i g *
      PowerSeries.mk fun l => w (Finsupp.single i (l + 1)) * ((l : RatFunc ℚ) + 1) := by
  classical
  refine derivative_eq_mul ?_ fun l => ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero, hg]
  set x := seriesExponent B (Finsupp.single i (l + 1))
  have hf := isFactorizationAt_factors B Λ x hg
  have ha : axisSeries i (leftFactor B Λ x g) = 1 :=
    axisSeries_eq_one i hf.left_zero fun p hp => by
      by_contra h
      have := hf.left_neg _ (by simp [hp]) h
      rw [seriesPairing_single_exponent B Λ i hΛ] at this
      exact lt_irrefl 0 this
  have hc : axisSeries i (rightFactor B Λ x g) = 1 :=
    axisSeries_eq_one i hf.right_zero fun p hp => by
      by_contra h
      have := hf.right_pos _ (by simp [hp]) h
      rw [seriesPairing_single_exponent B Λ i hΛ] at this
      exact lt_irrefl 0 this
  have hb : axisSeries i (middleFactor B Λ x g) = axisSeries i g := by
    conv_rhs => rw [hf.eq_mul, axisSeries_mul B Λ i hΛ, axisSeries_mul B Λ i hΛ, ha, hc, one_mul,
      mul_one]
  rw [PowerSeries.coeff_mk, ← hw _ (by simp), mul_comm]
  congr 1
  rw [seriesLog, truncatedLog, map_sum]
  rw [show ∑ j, (Finsupp.single i (l + 1) : ex →₀ ℕ) j = l + 1 by
    rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj) (by simp),
      Finsupp.single_eq_same]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_C_mul, ← hb, ← axisSeries_one (ex := ex) i, ← axisSeries_sub,
    ← axisSeries_pow B Λ i hΛ, coeff_axisSeries]

/-- A power of a solution of a linear equation solves the multiplied equation. -/
theorem derivative_pow_eq_mul {G E : PowerSeries (RatFunc ℚ)}
    (h : PowerSeries.derivative (RatFunc ℚ) G = G * E) (m : ℕ) :
    PowerSeries.derivative (RatFunc ℚ) (G ^ m) = G ^ m * ((m : PowerSeries (RatFunc ℚ)) * E) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, h, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-- The wall function of a product is the product of the wall functions. -/
theorem waveSeries_mul_left {K : Type*} [Field K] (q : Kˣ) {E E' : PowerSeries K}
    (hE : PowerSeries.constantCoeff E = 1) (hE' : PowerSeries.constantCoeff E' = 1) :
    waveSeries q (E * E') = waveSeries q E * waveSeries q E' := by
  have h := waveSeries_mul q (E := E * E') (by rw [map_mul, hE, hE', mul_one])
  rw [map_mul, map_mul, ← waveSeries_mul q hE, ← waveSeries_mul q hE', mul_mul_mul_comm] at h
  refine mul_right_cancel₀ (mul_ne_zero ?_ ?_) h <;>
  · intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [constantCoeff_rescale', map_zero] at this
    simp_all

/-- The wall function of a power is the power of the wall function. -/
theorem waveSeries_pow {K : Type*} [Field K] (q : Kˣ) {E : PowerSeries K}
    (hE : PowerSeries.constantCoeff E = 1) (m : ℕ) :
    waveSeries q (E ^ m) = waveSeries q E ^ m := by
  induction m with
  | zero => simp [waveSeries_one]
  | succ m ih => rw [pow_succ, waveSeries_mul_left q (by rw [map_pow, hE, one_pow]) hE, ih, pow_succ]

/-- On the axis of `i` the wall function of a series with weighted incoming logarithm is the
weight power of `1 + X`. -/
theorem IsScalarCompatible.scatterSeries_single_weighted (h : IsScalarCompatible B Λ c)
    (a : ex → ℕ) {D : ℕ} (hD : D ≠ 0) {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1)
    (hw : ∀ n, n ≠ 0 → seriesLog B Λ (middleFactor B Λ (seriesExponent B n) g) n =
      weightedLog B Λ (fun j => (a j : ℚ) / D) n)
    (i : ex) {y : ι → ℝ} (hy : intPairing (wallNormal (Finsupp.single i 1)) y = 0) :
    scatterSeries B Λ c g (Finsupp.single i 1) y =
      ratPower (1 + PowerSeries.X) ((a i : ℚ) / D) := by
  classical
  obtain ⟨g₀, hg₀, -⟩ := existsUnique_isScatteringSeries B Λ h.2.1
  have hG₀ : PowerSeries.derivative (RatFunc ℚ) (axisSeries i g₀) =
      axisSeries i g₀ * wallSlope B Λ i :=
    derivative_axisSeries h.2.1 i hg₀.1 fun n hn => by
      obtain ⟨α, β, γ, hfac, hl⟩ := hg₀.2 n hn
      rw [← (hfac.eq_factors B Λ).2.1, hl]
  have hG : PowerSeries.derivative (RatFunc ℚ) (axisSeries i g) = axisSeries i g *
      (PowerSeries.C ((a i : RatFunc ℚ) / D) * wallSlope B Λ i) := by
    rw [derivative_axisSeries h.2.1 i hg hw]
    congr 1
    ext l
    rw [wallSlope, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      weightedLog, Finset.sum_eq_single i]
    · rw [if_pos (by simp)]
      push_cast
      ring
    · intro j _ hj
      rw [if_neg]
      intro he
      have := DFunLike.congr_fun he i
      simp [hj] at this
    · simp
  have hD' : (D : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have h1 : PowerSeries.constantCoeff (axisSeries i g) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero, hg]
  have h2 : PowerSeries.constantCoeff (axisSeries i g₀) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero,
      hg₀.1]
  have hpow : axisSeries i g ^ D = axisSeries i g₀ ^ a i := by
    refine eq_of_derivative_eq_mul (E := (a i : PowerSeries (RatFunc ℚ)) * wallSlope B Λ i)
      (by rw [map_pow, map_pow, h1, h2, one_pow, one_pow]) ?_ (derivative_pow_eq_mul hG₀ _)
    rw [derivative_pow_eq_mul hG, ← mul_assoc (D : PowerSeries (RatFunc ℚ)),
      ← map_natCast (PowerSeries.C (R := RatFunc ℚ)), ← map_mul, mul_div_cancel₀ _ hD',
      map_natCast]
  have hone : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries (RatFunc ℚ)) = 1 := by simp
  have hr := rescale_axisSeries B Λ i h.2.1 (by
    rw [Canon.QuantumSeed.compatCoeff, h.2.2, if_pos rfl]; exact h.1.ne') hg₀
  rw [wallUnit, Canon.QuantumSeed.compatCoeff, h.2.2, if_pos rfl] at hr
  rw [h.scatterSeries_single_eq_waveSeries hg i hy]
  refine eq_of_seriesPow_eq (constantCoeff_waveSeries _ h1) (constantCoeff_ratPower hone _) hD ?_
  rw [← waveSeries_pow _ h1, hpow, waveSeries_pow _ h2, waveSeries_eq_one_add_X _ h2 hr,
    ratPower_mul_denominator hone _ _ hD]

/-- A map of fields keeps the powers of `1 + X`. -/
theorem map_ratPower_one_add_X {k K : Type*} [Field k] [CharZero k] [Field K] [CharZero K]
    (ψ : k →+* K) (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    PowerSeries.map ψ (ratPower (1 + PowerSeries.X) ((a : ℚ) / b)) =
      ratPower (1 + PowerSeries.X) ((a : ℚ) / b) := by
  have h1 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries k) = 1 := by simp
  have h2 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries K) = 1 := by simp
  refine eq_of_seriesPow_eq ?_ (constantCoeff_ratPower h2 _) hb ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_ratPower h1, map_one]
  · rw [← map_pow, ratPower_mul_denominator h1 a b hb, ratPower_mul_denominator h2 a b hb,
      map_pow, map_add, map_one, PowerSeries.map_X]

/-- The rational Laurent polynomials as rational functions of `v`. -/
abbrev ratLaurentHom : ℚ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) qUnit

/-- The rational Laurent polynomials embed in the rational functions. -/
theorem ratLaurentHom_injective : Function.Injective ratLaurentHom := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨l, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have h := congrArg ratLaurentHom hq
  rw [map_mul, hp, zero_mul, ratLaurentHom, LaurentPolynomial.eval₂_toLaurent] at h
  have e : q.eval₂ (algebraMap ℚ (RatFunc ℚ)) qUnit =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
    rw [← Polynomial.aeval_def, show ((qUnit : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X by simp [qUnit, RatFunc.algebraMap_X],
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [e, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)] at h
  rw [h, map_zero] at hq
  exact (LaurentPolynomial.isUnit_T (l : ℤ)).mul_left_eq_zero.1 hq.symm

/-- Cluster scattering diagrams with multipliers exist over fields of characteristic `0`. -/
theorem exists_isClusterDiagram (k : Type*) [Field k] [CharZero k] {d : ι → ℕ+}
    (hd : HasMultipliers B d) (hB : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective B.mulVec) :
    ∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsClusterDiagram d := by
  classical
  obtain ⟨Λ, c, h⟩ := exists_isScalarCompatible hB hinj
  set D := multiplierLcm d
  have hD : D ≠ 0 := multiplierLcm_ne_zero d
  set a : ex → ℕ := fun i => normalMultiplier d (Finsupp.single i 1 : ex →₀ ℕ)
  obtain ⟨g, hg, hw⟩ := exists_series_weightedLog (B := B) h.2.1 fun j => (a j : ℚ) / D
  set φ := ratLaurentHom
  set v : (ℚ[T;T⁻¹])ˣ := (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit ^ c with hv
  have hq : Units.map φ.toMonoidHom v = qUnit ^ c := by
    rw [hv, map_zpow]
    refine congrArg (· ^ c) (Units.ext ?_)
    show φ (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hfar0 : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → (∀ i : ex, n ≠ Finsupp.single i 1) →
      ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j ≠ 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
          PowerSeries.coeff j (scatterSeries B Λ c g n
            (y + T • fun i => (wallExponent B n i : ℝ))) = 0 := by
    intro n hn hunit y hy j hj
    refine h.exists_coeff_scatterSeries_eq_zero_of_seriesLog hg hn (fun e he => ?_) hy.1 hj
    rw [hw _ (smul_ne_zero he (ne_zero_of_gcd_eq_one hn)), weightedLog,
      Finset.sum_eq_zero fun i _ => if_neg fun hi => ?_, zero_mul]
    refine hunit i (eq_of_zsmul_wallNormal (n := Finsupp.single i 1) (n' := n)
      (a := (e : ℤ)) (b := ((e • n) i : ℤ)) (gcd_single_one i) hn (by exact_mod_cast he) ?_)
    rw [← wallNormal_nsmul, ← wallNormal_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg _ hi
  have hfam : IsConsistentFamily B (Units.map φ.toMonoidHom v) (scatterSeries B Λ c g) :=
    hq ▸ h.isConsistentFamily_scatterSeries hg
  have hrat : ∀ i j, φ (LaurentPolynomial.C
      (PowerSeries.coeff j (ratPower (1 + PowerSeries.X : PowerSeries ℚ) ((a i : ℚ) / D)))) =
      PowerSeries.coeff j
        (ratPower (1 + PowerSeries.X : PowerSeries (RatFunc ℚ)) ((a i : ℚ) / D)) := fun i j => by
    rw [LaurentPolynomial.eval₂_C, ← map_ratPower_one_add_X (algebraMap ℚ (RatFunc ℚ)) (a i) hD,
      PowerSeries.coeff_map]
  set F₀ : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ[T;T⁻¹] := fun n y =>
    PowerSeries.mk fun j => Function.invFun φ (PowerSeries.coeff j (scatterSeries B Λ c g n y))
  have hmem : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ j,
      φ (PowerSeries.coeff j (F₀ n y)) = PowerSeries.coeff j (scatterSeries B Λ c g n y) := by
    intro n hn y hy j
    rw [PowerSeries.coeff_mk]
    refine Function.invFun_eq (IsConsistentFamily.coeff_mem_range (B := B) φ
      ratLaurentHom_injective v hfam (fun n => fun i => (wallExponent B n i : ℝ))
      (intPairing_wallNormal_wallExponent h.skew) (fun n y hn hy j hj => ?_) hn hy j)
    by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hunit
      refine ⟨0, fun T _ hgen => ?_⟩
      rw [h.scatterSeries_single_weighted a hD hg hw i hgen.1]
      exact ⟨_, hrat i j⟩
    · push Not at hunit
      obtain ⟨T₀, hT₀⟩ := hfar0 n hn hunit y hy j hj
      exact ⟨T₀, fun T hT hgen => by rw [hT₀ T hT hgen]; exact zero_mem _⟩
  have hone : ∀ n y, PowerSeries.constantCoeff (F₀ n y) = 1 := fun n y => by
    refine ratLaurentHom_injective ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_scatterSeries hg, map_one]
    exact Function.invFun_eq ⟨1, map_one φ⟩
  set ev : ℚ[T;T⁻¹] →+* k := LaurentPolynomial.eval₂ (algebraMap ℚ k) 1
  have hev : Units.map ev.toMonoidHom v = 1 := by
    rw [hv, map_zpow, show Units.map ev.toMonoidHom (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit = 1
      from Units.ext ?_, one_zpow]
    show ev (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
  have hF := (IsConsistentFamily.of_map ratLaurentHom_injective hfam hone hmem).map ev
  rw [hev] at hF
  refine hF.exists_isClusterDiagram hd hB h.wallExponent_injective (fun i y hy => ?_)
    fun n hn hunit y hy j hj => ?_
  · rw [show rescaleExponent d (Finsupp.single i 1 : ex →₀ ℕ) = (a i : ℚ) / D from rfl]
    refine PowerSeries.ext fun j => ?_
    rw [PowerSeries.coeff_map, show PowerSeries.coeff j (F₀ (Finsupp.single i 1) y) =
      LaurentPolynomial.C (PowerSeries.coeff j
        (ratPower (1 + PowerSeries.X : PowerSeries ℚ) ((a i : ℚ) / D))) from ?_,
      LaurentPolynomial.eval₂_C, ← map_ratPower_one_add_X (algebraMap ℚ k) (a i) hD,
      PowerSeries.coeff_map]
    refine ratLaurentHom_injective ?_
    rw [hmem _ (gcd_single_one i) y hy, h.scatterSeries_single_weighted a hD hg hw i hy.1]
    exact (hrat i j).symm
  · obtain ⟨T₀, hT₀⟩ := hfar0 n hn hunit y hy j hj.ne'
    refine ⟨T₀, fun T hT hgen => ?_⟩
    rw [PowerSeries.coeff_map, show PowerSeries.coeff j
      (F₀ n (y + T • fun i => (wallExponent B n i : ℝ))) = 0 from ratLaurentHom_injective (by
        rw [hmem n hn _ hgen, hT₀ T hT hgen, map_zero]), map_zero]

end Cluster
