/-
Laurent polynomials that are units times tails, and their normalisations.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.Lemmas.ColoredJones.Tail.VertexStable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# From vertex sums to normalised brackets

A Laurent polynomial in `A` that is the vertex sum of an `A`-adequate diagram, read in the
Laurent series in a square root of `A⁻¹` where `η` exists, is a sign and a monomial times the tail
in `A ^ (-4)`.  Its normalisation at the top is therefore the tail with `q` replaced by the fourth
power of `A⁻¹`.

## Main results

* `LinkPoly.topNormalised_C_mul_T_mul`: a sign and a power of `A` do not change the normalisation.
* `Diagram.PD.topNormalised_eq_expand_vertexTail`: the normalisation of a vertex sum.
-/

open PowerSeries LaurentPolynomial

namespace LinkPoly

/-- The top exponent of a Laurent polynomial is where the coefficients stop. -/
theorem topExponent_eq {f : ℤ[T;T⁻¹]} {M : ℤ} (hM : f.coeff M ≠ 0)
    (h : ∀ i, M < i → f.coeff i = 0) : topExponent f = M := by
  have hmax : f.coeff.support.max = (M : WithBot ℤ) := by
    refine le_antisymm (Finset.max_le fun i hi => ?_) (Finset.le_max (Finsupp.mem_support_iff.2 hM))
    by_contra hlt
    exact (Finsupp.mem_support_iff.1 hi) (h i (WithBot.coe_lt_coe.1 (not_le.1 hlt)))
  rw [topExponent, hmax, WithBot.unbotD_coe]

/-- A Laurent polynomial whose coefficients below `M` are a sign times those of a series starting
with `1` has that series as its normalisation. -/
theorem topNormalised_eq_of_coeff {f : ℤ[T;T⁻¹]} {M : ℤ} (ε : ℤˣ) {t : PowerSeries ℤ}
    (ht : constantCoeff t = 1)
    (h : ∀ i : ℤ, f.coeff (M - i) = ε * if i < 0 then 0 else PowerSeries.coeff i.natAbs t) :
    topNormalised f = t := by
  have h0 : f.coeff M = ε := by simpa [ht] using h 0
  have htop : topExponent f = M := topExponent_eq (h0 ▸ ε.ne_zero) fun i hi => by
    have := h (M - i)
    rwa [sub_sub_cancel, if_pos (by omega), mul_zero] at this
  ext j
  rw [topNormalised, coeff_mk, htop, h0, h j, if_neg (by omega), Int.natAbs_natCast]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- **A sign and a power of `A` do not change the normalisation.** -/
theorem topNormalised_C_mul_T_mul (ε : ℤˣ) (k : ℤ) (f : ℤ[T;T⁻¹]) :
    topNormalised (LaurentPolynomial.C (ε : ℤ) * T k * f) = topNormalised f := by
  have hc : ∀ i, (LaurentPolynomial.C (ε : ℤ) * T k * f).coeff i = ε * f.coeff (i - k) := by
    intro i
    conv_lhs => rw [← single_eq_C_mul_T, show i = k + (i - k) by ring,
      AddMonoidAlgebra.coeff_single_mul_add]
  by_cases hf : f = 0
  · subst hf
    rw [mul_zero]
  set M := f.coeff.support.max' (Finsupp.support_nonempty_iff.2 (by simpa using hf))
  have hM : f.coeff M ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ _)
  have hhi : ∀ i, M < i → f.coeff i = 0 := fun i hi => Finsupp.notMem_support_iff.1 fun hmem =>
    hi.not_ge (Finset.le_max' _ i hmem)
  have h1 : topExponent f = M := topExponent_eq hM hhi
  have h2 : topExponent (LaurentPolynomial.C (ε : ℤ) * T k * f) = M + k :=
    topExponent_eq (by rw [hc, add_sub_cancel_right]; exact mul_ne_zero ε.ne_zero hM)
      fun i hi => by rw [hc, hhi _ (by omega), mul_zero]
  ext j
  rw [topNormalised, topNormalised, coeff_mk, coeff_mk, h1, h2, hc, hc, add_sub_cancel_right,
    show M + k - (j : ℤ) - k = M - j by ring]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Int.sign_neg]

/-- The coefficients of a Laurent polynomial read at the inverse square of the variable of
Laurent series. -/
theorem coeff_eval₂_single_neg_two (A : (LaurentSeries ℂ)ˣ)
    (hA : ∀ n : ℤ, ((A ^ n : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.single (-2 * n) 1)
    (g : ℤ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A g).coeff (-2 * k) =
      ((g.coeff k : ℤ) : ℂ) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Int.cast_add]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, hA, ← single_eq_C_mul_T, eq_intCast,
      show ((a : ℤ) : LaurentSeries ℂ) = HahnSeries.single 0 (a : ℂ) from
        (map_intCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ) a).symm,
      HahnSeries.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
      HahnSeries.coeff_single, Finsupp.single_apply]
    by_cases h : n = k
    · simp [h]
    · rw [if_neg (by omega), if_neg h, Int.cast_zero]

/-- The leading unit of a vertex sum is a sign times a power of `A`. -/
theorem val_zpow_mul_zpow_eq {R : Type*} [CommRing R] (η A : Rˣ) (h : η ^ 4 = -A ^ 2) (a : ℤ)
    (s : ℕ) : ((A ^ a * η ^ (4 * (s : ℤ)) : Rˣ) : R) =
      ((((-1 : ℤˣ) ^ s : ℤˣ) : ℤ) : R) * ((A ^ (a + 2 * s) : Rˣ) : R) := by
  have h1 : η ^ (4 * (s : ℤ)) = (-A ^ 2) ^ s := by
    rw [zpow_mul, zpow_natCast, show η ^ (4 : ℤ) = η ^ 4 from zpow_natCast η 4, h]
  rw [h1, zpow_add, show A ^ (2 * (s : ℤ)) = (A ^ 2) ^ s from by
    rw [← pow_mul, ← zpow_natCast]; push_cast; rfl]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rw [neg_pow]
  ring

/-- A series in `q` read in the eighth power of the variable of Laurent series. -/
theorem coeff_ofPowerSeries_expand_eight (t : PowerSeries ℤ) (i : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.expand 8 (by norm_num) t))).coeff (2 * i) =
      ((if i < 0 then 0 else
        PowerSeries.coeff i.natAbs (PowerSeries.expand 4 (by norm_num) t) : ℤ) : ℂ) := by
  rw [PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [if_pos (by omega), if_pos hi, Int.cast_zero]
  · rw [if_neg (by omega), if_neg hi, PowerSeries.coeff_map, Int.natAbs_mul,
      show Int.natAbs 2 = 2 from rfl]
    rw [eq_intCast]
    refine congrArg (Int.cast : ℤ → ℂ) ?_
    rw [coeff_expand, coeff_expand]
    by_cases h4 : 4 ∣ i.natAbs
    · rw [if_pos (by omega), if_pos h4, show 2 * i.natAbs / 8 = i.natAbs / 4 by omega]
    · rw [if_neg (by omega), if_neg h4]

/-- The Laurent series in a square root of `A⁻¹` have an `η` and a copy of the series in
`q = A ^ (-4)`. -/
theorem exists_turn_data :
    ∃ (η A : (LaurentSeries ℂ)ˣ) (φ : PowerSeries ℤ →+* LaurentSeries ℂ), η ^ 4 = -A ^ 2 ∧
      φ PowerSeries.X = ((A ^ (-4 : ℤ) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ∧
      (∀ n : ℤ, ((A ^ n : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
        HahnSeries.single (-2 * n) 1) ∧
      ∀ (t : PowerSeries ℤ), φ t = HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.expand 8 (by norm_num) t)) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by norm_num)
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  let unitOf : ∀ (n : ℤ) (z : ℂ), z ≠ 0 → (LaurentSeries ℂ)ˣ := fun n z hz =>
    ⟨HahnSeries.single n z, HahnSeries.single (-n) z⁻¹,
      by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hz,
        HahnSeries.single_zero_one],
      by rw [HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hz,
        HahnSeries.single_zero_one]⟩
  let A := unitOf (-2) 1 one_ne_zero
  have hA : ∀ n : ℤ, ((A ^ n : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.single (-2 * n) 1 := by
    have hv : (A : LaurentSeries ℂ) = HahnSeries.single (-2) 1 := rfl
    have hi : ((A⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.single 2 (1 : ℂ) := by
      show HahnSeries.single (- -2 : ℤ) ((1 : ℂ)⁻¹) = _
      norm_num
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, Units.val_mul, ih, hv, HahnSeries.single_mul_single, mul_one]
      congr 1
      ring_nf
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, hi, HahnSeries.single_mul_single, mul_one]
      congr 1
      ring_nf
  refine ⟨unitOf (-1) ζ hζ0, A,
    ((HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ))).comp
      (PowerSeries.expand 8 (by norm_num)).toRingHom, ?_, ?_, hA, fun _ => rfl⟩
  · refine Units.ext ?_
    show (HahnSeries.single (-1) ζ : LaurentSeries ℂ) ^ 4 = -(HahnSeries.single (-2) 1) ^ 2
    rw [HahnSeries.single_pow, HahnSeries.single_pow, hζ, one_pow, HahnSeries.single_neg]
    norm_num
  · rw [hA]
    simp [HahnSeries.single_pow]

end LinkPoly

namespace Diagram

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-- **The normalisation of a Laurent polynomial that is the vertex sum** of an `A`-adequate
diagram, in every ring with `η` and `φ`, is the tail in `A ^ (-4)`. -/
theorem topNormalised_eq_expand_vertexTail (hτ : D.IsStateTurning τ) (hA : D.IsAAdequate)
    {f : ℤ[T;T⁻¹]} {N : ℕ}
    (hf : ∀ (η A : (LaurentSeries ℂ)ˣ) (φ : PowerSeries ℤ →+* LaurentSeries ℂ),
      η ^ 4 = -A ^ 2 → φ PowerSeries.X = ((A ^ (-4 : ℤ) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) →
      LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A f = D.vertexSum η A φ τ N) :
    LinkPoly.topNormalised f = PowerSeries.expand 4 (by norm_num) (vertexTail τ N) := by
  obtain ⟨η, A, φ, hη, hφ, hApow, hφt⟩ := LinkPoly.exists_turn_data
  have key := hf η A φ hη hφ
  set s : ℕ := N * D.numCircles fun _ => false
  set M : ℤ := (D.numCrossings : ℤ) * N ^ 2 + 2 * s with hM
  have hU := LinkPoly.val_zpow_mul_zpow_eq η A hη ((D.numCrossings : ℤ) * N ^ 2) s
  rw [show (s : ℤ) = (N : ℤ) * (D.numCircles fun _ => false : ℕ) by simp [s]] at hU
  refine LinkPoly.topNormalised_eq_of_coeff ((-1) ^ s : ℤˣ) (M := M) ?_ fun i => ?_
  · rw [← coeff_zero_eq_constantCoeff_apply]
    show PowerSeries.coeff (4 * 0) _ = 1
    rw [coeff_expand_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_vertexTail hτ hA]
  have h := LinkPoly.coeff_eval₂_single_neg_two A hApow f (M - i)
  rw [key, vertexSum_eq_mul_vertexTail hτ hA η A φ hη hφ N, hU,
    show (D.numCrossings : ℤ) * N ^ 2 + 2 * ((N : ℤ) * (D.numCircles fun _ => false : ℕ)) = M by
      simp [hM, s], mul_assoc, hApow,
    show (((((-1 : ℤˣ) ^ s : ℤˣ) : ℤ) : LaurentSeries ℂ)) =
      HahnSeries.C ((((-1 : ℤˣ) ^ s : ℤˣ) : ℤ) : ℂ) from (map_intCast _ _).symm,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    show -2 * (M - i) = 2 * i + -2 * M by ring, HahnSeries.coeff_single_mul_add, one_mul, hφt,
    LinkPoly.coeff_ofPowerSeries_expand_eight] at h
  exact_mod_cast h.symm

end PD

end Diagram
