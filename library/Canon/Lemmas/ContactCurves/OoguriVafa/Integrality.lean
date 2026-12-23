/-
The sum of the coloured unknot values times the closed idempotents is not integral in `z`.
-/
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.UnknotCauchy
import Canon.Lemmas.Homfly.FramedSkein.Cables.Bands
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ClosureSkein
import Mathlib.RingTheory.LaurentSeries

/-!
# Winding two of the unknot series needs rational coefficients

With `a = v⁻¹` and `z = s - s⁻¹`, the part of winding two of `∑ ev(Q_λ) Q_λ` is written in the
closed braid `σ₁` and the square of the core, and the coefficient at the first satisfies
`z (4 + z²) α = a² - a⁻²`.  No Laurent series in `z` over `ℤ[a^±]` satisfies this equation.  So
signed counts of curves, whose coefficients are such series, cannot give the formula.

## Main results

* `ContactCurves.exists_unknotSeries_two_eq`: the expansion and the equation.
* `ContactCurves.not_exists_integral_windingTwo`: the equation has no integral solution.
-/

noncomputable section

namespace ContactCurves

open LowDimensionalTopology.OoguriVafa Homfly Homfly.FramedAnnulus MvPolynomial SkeinStructure

/-- The equation `z (4 + z²) α = a² - a⁻²` has no solution among Laurent series in `z` with
coefficients in `ℤ[a^±]`. -/
theorem not_exists_integral_windingTwo :
    ¬ ∃ α : LaurentSeries (LaurentPolynomial ℤ),
      HahnSeries.single 1 1 * (4 + HahnSeries.single 2 1) * α =
        HahnSeries.C (LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) := by
  rintro ⟨α, hα⟩
  have hc : ∀ m : ℤ, (HahnSeries.single (1 : ℤ) (4 : LaurentPolynomial ℤ) * α).coeff (m + 1) +
      (HahnSeries.single (3 : ℤ) 1 * α).coeff (m + 1) =
        if m + 1 = 0 then LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) else 0 := fun m => by
    have h := congrArg (fun x => x.coeff (m + 1)) hα
    rw [show (4 : LaurentSeries (LaurentPolynomial ℤ)) = HahnSeries.C 4 from (map_ofNat _ _).symm,
      HahnSeries.C_apply, mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      add_mul] at h
    split_ifs with hm <;> simpa [HahnSeries.C_apply, HahnSeries.coeff_single, hm] using h
  simp only [HahnSeries.coeff_single_mul, one_mul] at hc
  have hne : α ≠ 0 := by
    rintro rfl
    have h := hc (-1)
    simp at h
    have h' := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 2) h
    simp at h'
  have hlow := hc α.order
  rw [show α.order + 1 - 1 = α.order by ring, show α.order + 1 - 3 = α.order - 2 by ring,
    HahnSeries.coeff_eq_zero_of_lt_order (by omega : α.order - 2 < α.order), add_zero] at hlow
  split_ifs at hlow with h
  · have h' := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 2) hlow
    rw [show (4 : LaurentPolynomial ℤ) = LaurentPolynomial.C 4 from (map_ofNat _ _).symm,
      ← LaurentPolynomial.smul_eq_C_mul] at h'
    simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply,
      Finsupp.sub_apply, LaurentPolynomial.T_apply, smul_eq_mul] at h'
    norm_num at h'
    omega
  · exact hne (HahnSeries.coeff_order_eq_zero.1 ((mul_eq_zero.1 hlow).resolve_left fun h4 => by
      have h4' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h4
      rw [map_ofNat, map_zero] at h4'
      exact absurd h4' (by norm_num)))

variable {R : Type} [Field R] [Algebra ℚ R] [Algebra (MvPolynomial (Fin 2) ℚ) R]
  [IsFractionRing (MvPolynomial (Fin 2) ℚ) R] (s v : Rˣ)

/-- Over `ℚ(s, v)` the part of winding two of the series of the unknot is a combination of the
closure of `σ₁` and of the square of the core, the coefficient `α` of the first satisfying
`z (4 + z²) α = a² - a⁻²`, with `a = v⁻¹`, `z = s - s⁻¹`; the two elements are independent, so
the combination is unique. -/
theorem exists_unknotSeries_two_eq
    (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev) :
    ∃ (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s) (α β : R),
      (∀ μ, IsIdempotentClosure v s μ (ι (SymmetricFunction.schur R μ))) ∧
      LinearIndependent R ![FramedAnnulus.closure (↑v⁻¹ : R) ((s : R) - ↑s⁻¹)
          (((↑v⁻¹ : R) - v) / ((s : R) - ↑s⁻¹)) (crossingWord 2 1),
        powerSum v s 1 * powerSum v s 1] ∧
      ((s : R) - ↑s⁻¹) * (4 + ((s : R) - ↑s⁻¹) ^ 2) * α = (↑v⁻¹ : R) ^ 2 - (v : R) ^ 2 ∧
      unknotSeries ev ι 2 = α • FramedAnnulus.closure (↑v⁻¹ : R) _ _ (crossingWord 2 1) +
        β • (powerSum v s 1 * powerSum v s 1) := by
  have := charZero_of_algebra_mvPolynomial R
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, hinj, -, hQ⟩ := exists_schurEmbedding_parameters s v hs hv
  have hι := fun k hk => SkeinStructure.map_powerSum τ hτ htr hblock ι hQ
    (exists_subfield_transcendental_parameters hs hv).1 k hk
  have hord : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  have hs2 : (s : R) ^ 2 + 1 ≠ 0 := fun h => by
    refine zpow_parameter_ne_one hs (n := 4) (by norm_num) (Units.ext ?_)
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((s : R) ^ 2 - 1) * h
  have hs2' : (s : R) ^ 2 - 1 ≠ 0 := fun h => by
    refine zpow_parameter_ne_one hs (n := 2) (by norm_num) (Units.ext ?_)
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination h
  have hz : (s : R) - ↑s⁻¹ ≠ 0 := fun h => hs2' (by
    have hs0 := s.ne_zero
    rw [Units.val_inv_eq_inv_val] at h
    field_simp at h
    linear_combination h)
  have hv2 : (v : R) ^ 2 ≠ 1 := fun h => by
    have h' : s ^ (0 : ℤ) * v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_ofNat] using h)
    exact two_ne_zero ((zpow_mul_zpow_eq_one_iff hs hv).1 h').2
  have hpow : ∀ k, 0 < k → ev (powerSum v s k) = unknotPowerSum v s k := fun k hk =>
    UnknotEvaluation.apply_powerSum_of_skeinTrace hord hv2
      ((UnknotEvaluation.existsUnique_isUnknotEvaluation hz hv2).2 ev hev) hk
  have h0 := unknotSeries_zero hev hpow ι hι
  have hsucc := unknotSeries_succ hev hpow ι hι
  have hcast : SkeinAlgebra.castBraid (le_refl 1 |>.trans (Nat.le_succ 1))
      (1 : Braid.BraidGroup 1) * SkeinAlgebra.cycleBraid 1 1 = 1 := by
    simp [SkeinAlgebra.cycleBraid, List.finRange_succ]
  have hsq : FramedAnnulus.closure (↑v⁻¹ : R) _ _ (n := 2) ([] : List (Fin (2 - 1) × Bool)) =
      powerSum v s 1 * powerSum v s 1 := by
    have h := hblock 1 1 le_rfl 1
    rw [hcast] at h
    have h1 := hτ 1 []
    have h2 := hτ 2 []
    rw [← FreeGroup.one_eq_mk, map_one] at h1 h2
    erw [h1, h2] at h
    rw [h, Homfly.Cables.powerSum_one]
    simp [windingClosure]
  have hneg : FramedAnnulus.closure (↑v⁻¹ : R) _ _ (crossingWord 2 0) =
      FramedAnnulus.closure (↑v⁻¹ : R) _ _ (crossingWord 2 1) -
        ((s : R) - ↑s⁻¹) • (powerSum v s 1 * powerSum v s 1) := by
    rw [← hsq, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
    exact (closure_sub_closure _ _ _ [] [] (0 : Fin (2 - 1))).symm.trans (by
      simp [crossingWord])
  have h2 := hsucc 1
  have h1 := hsucc 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero,
    h0, mul_one, Nat.cast_zero, one_smul, Nat.cast_one] at h1 h2
  rw [h1, mul_smul_comm, smul_smul] at h2
  rw [powerSum_eq_smul_sum v s 2, Finset.sum_range_succ, Finset.sum_range_one, hneg] at h2
  set u₁ := unknotPowerSum v s 1 with hu₁
  set u₂ := unknotPowerSum v s 2 with hu₂
  set q := QuantumGroup.qInt s (2 : ℤ) with hq
  have hq' : q = (s : R) + ↑s⁻¹ := by
    simp [hq, QuantumGroup.qInt, Finset.sum_range_succ, zpow_ofNat, Int.sign_eq_one_of_pos]
  have hind : LinearIndependent R ![FramedAnnulus.closure (↑v⁻¹ : R) ((s : R) - ↑s⁻¹)
      (((↑v⁻¹ : R) - v) / ((s : R) - ↑s⁻¹)) (crossingWord 2 1),
      powerSum v s 1 * powerSum v s 1] := by
    have hq0 : q ≠ 0 := by
      rw [hq', Units.val_inv_eq_inv_val]
      field_simp
      simpa [sq] using hs2
    have h2' : q • powerSum v s 2 = (2 : R) • FramedAnnulus.closure (↑v⁻¹ : R) _ _
        (crossingWord 2 1) - ((s : R) - ↑s⁻¹) • (powerSum v s 1 * powerSum v s 1) := by
      rw [powerSum_eq_smul_sum v s 2, Finset.sum_range_succ, Finset.sum_range_one, hneg,
        Nat.cast_two, ← hq, smul_inv_smul₀ hq0]
      module
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e : ι (C (a * q / 2) * SymmetricFunction.powerSum R 2 +
        C (a * ((s : R) - ↑s⁻¹) / 2 + b) *
          (SymmetricFunction.powerSum R 1 * SymmetricFunction.powerSum R 1)) = ι 0 := by
      rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, map_mul,
        hι 1 one_pos, hι 2 two_pos, map_zero, mul_div_right_comm, mul_smul, h2', ← hab]
      match_scalars <;> field_simp <;> ring
    have e' := hinj e
    have c1 := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) e'
    have c0 := congrArg (MvPolynomial.coeff (Finsupp.single 0 2)) e'
    have p1 : SymmetricFunction.powerSum R 1 = X 0 := by
      rw [SymmetricFunction.powerSum]
      simp [SymmetricFunction.complete]
    have p2 : SymmetricFunction.powerSum R 2 = C 2 * X 1 - X 0 * X 0 := by
      rw [SymmetricFunction.powerSum, Fin.sum_univ_one, show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl, p1]
      simp [SymmetricFunction.complete, map_ofNat]
    have e11 : (Finsupp.single (1 : ℕ) 1 : ℕ →₀ ℕ) ≠ Finsupp.single 0 2 := fun h => by
      simpa using congrArg (fun f : ℕ →₀ ℕ => f 1) h
    rw [p1, p2, show (X 0 * X 0 : MvPolynomial ℕ R) = monomial (Finsupp.single 0 2) 1 by
        rw [← sq, X_pow_eq_monomial],
      show (X 1 : MvPolynomial ℕ R) = monomial (Finsupp.single 1 1) 1 from rfl] at c1 c0
    simp only [mul_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, e11, e11.symm, ↓reduceIte] at c1 c0
    have ha : a = 0 := by simpa [hq0] using c1
    refine ⟨ha, ?_⟩
    simpa [ha] using c0
  refine ⟨ι, u₂ * q⁻¹, (u₁ * u₁ - u₂ * q⁻¹ * ((s : R) - ↑s⁻¹)) / 2, hQ, hind, ?_, ?_⟩
  · have hs0 := s.ne_zero
    have hsinv : (s : R) + (s : R)⁻¹ ≠ 0 := by
      field_simp
      simpa [sq] using hs2
    have hd : (s : R) ^ 2 - (s : R)⁻¹ ^ 2 ≠ 0 := by
      intro h
      field_simp at h
      exact mul_ne_zero hs2 hs2' (by linear_combination h)
    rw [hq', hu₂, unknotPowerSum, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    rw [show ((s : R) - (s : R)⁻¹) * (4 + ((s : R) - (s : R)⁻¹) ^ 2) =
      ((s : R) ^ 2 - (s : R)⁻¹ ^ 2) * ((s : R) + (s : R)⁻¹) by field_simp; ring]
    generalize (s : R) ^ 2 - (s : R)⁻¹ ^ 2 = d at hd ⊢
    generalize (s : R) + (s : R)⁻¹ = e at hsinv ⊢
    field_simp
  · have e : unknotSeries ev ι 2 = (2 : R)⁻¹ • ((2 : R) • unknotSeries ev ι 2) := by
      rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [e, show (2 : R) = 1 + 1 by norm_num, h2]
    match_scalars <;> field_simp <;> ring

end ContactCurves
