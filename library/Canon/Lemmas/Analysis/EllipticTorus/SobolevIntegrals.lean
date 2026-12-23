/-
Sobolev norms of smooth periodic functions as integrals of their derivatives.
-/
import Canon.Lemmas.Analysis.EllipticTorus.ModeMap

/-!
# Sobolev norms of periodic functions as integrals

The Sobolev norm of order `k` of the Fourier coefficients of a smooth periodic function is
comparable to the square root of the integral of the squares of its derivatives up to order `k`.

## Main results

* `EllipticTorus.exists_sobNorm_sq_le`, `EllipticTorus.exists_lintegral_sq_le`: the two estimates.
* `EllipticTorus.exists_enorm_iteratedFDeriv_le`: Sobolev's inequality for the derivatives.
* `EllipticTorus.exists_setLIntegral_le`: integrals of periodic functions over bounded sets.
-/

open scoped ContDiff ENNReal
open Set MeasureTheory

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial derivatives are bounded by the iterated derivative. -/
private theorem norm_iteratedFDeriv_partialList_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (ι → ℝ) → F} (hf : ContDiff ℝ ∞ f) (l : List ι) (j : ℕ) (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ j (partialList l f) x‖ ≤ ‖iteratedFDeriv ℝ (j + l.length) f x‖ := by
  induction l generalizing j with
  | nil => exact le_rfl
  | cons i l ih =>
    have h1 : ContDiff ℝ ∞ (partialList l f) :=
      contDiffOn_univ.1 (contDiffOn_partialList isOpen_univ hf.contDiffOn l)
    refine (norm_iteratedFDeriv_clm_apply_const (N := ∞) (h1.fderiv_right (by simp)).contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by simp [Pi.norm_single])).trans
      ((ih (j + 1)).trans_eq ?_)
    rw [List.length_cons, add_assoc, add_comm 1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The square of a sum and the sum of the squares. -/
theorem sq_sum_le_card_mul {β : Type*} (s : Finset β) (f : β → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s f one_le_two
  norm_num at h
  exact_mod_cast h

omit [DecidableEq ι] in
/-- The square of the norm of order zero. -/
private theorem sobNorm_zero_sq {f : (ι → ℝ) → E} (hf : Continuous f) :
    sobNorm 0 (coeff f) ^ 2 = ∫⁻ x in unitCube ι, ‖f x‖ₑ ^ 2 := by
  rw [sobNorm_zero_coeff_eq_eLpNorm (memLp_two_of_continuous hf)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume.restrict (unitCube ι)) (p := 2)
    two_ne_zero
  norm_num at h
  exact_mod_cast h

/-- **The Sobolev norm is bounded by the integrals** of the squares of the derivatives. -/
theorem exists_sobNorm_sq_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : (ι → ℝ) → E, IsPeriodic f →
    ContDiff ℝ ∞ f → sobNorm k (coeff f) ^ 2 ≤
      C * ∑ j ∈ Finset.range (k + 1), ∫⁻ x in unitCube ι, ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨C, hC, h⟩ := exists_sobNorm_le_deriv (ι := ι) (V := E) 0 k
  refine ⟨C ^ 2 * (Fintype.card (Option ι) * Fintype.card (Option ι)), by finiteness,
    fun f hf hd => ?_⟩
  set S := ∑ j ∈ Finset.range (k + 1), ∫⁻ x in unitCube ι, ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2
  have hS {j : ℕ} (hj : j ≤ k) : ∫⁻ x in unitCube ι, ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun j => ∫⁻ x in unitCube ι, ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  let a (o : Option ι) : ℝ≥0∞ := o.elim (sobNorm 0 (coeff f))
    fun i => sobNorm 0 (deriv (Pi.single i k) (coeff f))
  have ha (o : Option ι) : a o ^ 2 ≤ S := by
    cases o with
    | none =>
      refine (sobNorm_zero_sq hd.continuous).trans_le ((lintegral_mono fun x => ?_).trans
        (hS k.zero_le))
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
    | some i =>
      have h1 : ContDiff ℝ ∞ (multiPartial (Pi.single i k) f) :=
        contDiffOn_univ.1 (contDiffOn_multiPartial isOpen_univ hd.contDiffOn _)
      show sobNorm 0 (deriv (Pi.single i k) (coeff f)) ^ 2 ≤ S
      rw [← coeff_multiPartial hf hd, sobNorm_zero_sq h1.continuous]
      refine (lintegral_mono fun x => ?_).trans (hS le_rfl)
      have h2 := norm_iteratedFDeriv_partialList_le hd (indexList (Pi.single i k)) 0 x
      rw [norm_iteratedFDeriv_zero, length_indexList, zero_add,
        show degree (Pi.single i k : ι → ℕ) = k by simp [degree]] at h2
      gcongr
      exact enorm_le_iff_norm_le.2 h2
  have h1 : sobNorm k (coeff f) ≤ C * ∑ o, a o := by
    simpa [a, Fintype.sum_option] using h (coeff f)
  calc sobNorm k (coeff f) ^ 2 ≤ (C * ∑ o, a o) ^ 2 := by gcongr
    _ ≤ C ^ 2 * (Fintype.card (Option ι) * ∑ o, a o ^ 2) := by
        rw [mul_pow]
        gcongr
        exact sq_sum_le_card_mul _ _
    _ ≤ C ^ 2 * (Fintype.card (Option ι) * (Fintype.card (Option ι) * S)) := by
        gcongr
        exact (Finset.sum_le_card_nsmul _ _ S fun o _ => ha o).trans_eq (nsmul_eq_mul _ _)
    _ = _ := by ring

omit [FiniteDimensional ℂ E] in
/-- A derivative along a coordinate loses one order. -/
private theorem sobNorm_coeff_fderiv_le (k : ℕ) {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) (i : ι) : sobNorm k (coeff fun x => fderiv ℝ f x (Pi.single i 1)) ≤
      ENNReal.ofReal (2 * Real.pi) * sobNorm (k + 1 : ℕ) (coeff f) := by
  refine sobNorm_le_of_le _ fun n => ?_
  have h0 := weight_pos n
  have h1 : |(n i : ℝ)| ≤ weight n := by
    have := Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    rw [weight]
    linarith
  have h2 : ∑ j, (n j : ℂ) * ((Pi.single i 1 : ι → ℝ) j : ℂ) = n i := by
    rw [Finset.sum_eq_single i (by simp +contextual) (by simp)]
    simp
  have h3 : ‖2 * Real.pi * Complex.I * (n i : ℂ)‖ = 2 * Real.pi * |(n i : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [coeff_fderiv_apply hf (hd.of_le (by exact_mod_cast le_top)), h2, enorm_smul, ← mul_assoc,
    ← mul_assoc, ← ofReal_norm (_ : ℂ), h3, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [zpow_natCast, zpow_natCast, pow_succ, mul_left_comm]
  gcongr

/-- The next iterated derivative is bounded by those of the partial derivatives. -/
private theorem enorm_iteratedFDeriv_succ_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {f : (ι → ℝ) → F} (hd : ContDiff ℝ ∞ f) (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ (k + 1) f x‖ₑ ≤
      ∑ i, ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ f x (Pi.single i 1)) x‖ₑ := by
  let T (i : ι) : F →L[ℝ] (ι → ℝ) →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F (ContinuousLinearMap.proj i)
  have hT (i : ι) : ‖T i‖ ≤ 1 := (T i).opNorm_le_bound zero_le_one fun v => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simpa [T, norm_smul, mul_comm] using
      mul_le_mul_of_nonneg_right (norm_le_pi_norm w i) (norm_nonneg v)
  have he : fderiv ℝ f = fun y => ∑ i, T i (fderiv ℝ f y (Pi.single i 1)) := by
    funext y
    refine ContinuousLinearMap.ext fun w => ?_
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    simp [T]
  have hp (i : ι) : ContDiff ℝ ∞ fun x => fderiv ℝ f x (Pi.single i 1) :=
    (hd.fderiv_right (by simp)).clm_apply contDiff_const
  have hs (i : ι) : ContDiff ℝ ∞ fun y => T i (fderiv ℝ f y (Pi.single i 1)) :=
    (T i).contDiff.comp (hp i)
  have h1 : ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ f x (Pi.single i 1)) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, congrArg (fun g => ‖iteratedFDeriv ℝ k g x‖) he,
      iteratedFDeriv_sum fun i _ => (hs i).of_le (by exact_mod_cast le_top), Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact ((T i).norm_iteratedFDeriv_comp_left (f := fun y => fderiv ℝ f y (Pi.single i 1))
      (hp i).contDiffAt (WithTop.coe_le_coe.2 le_top)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hT i))
  simp only [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal h1

/-- **The integrals** of the squares of the derivatives are bounded by the Sobolev norm. -/
theorem exists_lintegral_sq_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : (ι → ℝ) → E, IsPeriodic f →
    ContDiff ℝ ∞ f →
      ∫⁻ x in unitCube ι, ‖iteratedFDeriv ℝ k f x‖ₑ ^ 2 ≤ C * sobNorm k (coeff f) ^ 2 := by
  induction k with
  | zero =>
    refine ⟨1, by simp, fun f _ hd => ?_⟩
    rw [one_mul, Nat.cast_zero, sobNorm_zero_sq hd.continuous]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨Fintype.card ι * (Fintype.card ι * (C * ENNReal.ofReal (2 * Real.pi) ^ 2)),
      by finiteness, fun f hf hd => ?_⟩
    have hp (i : ι) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (Pi.single i 1)) :=
      contDiff_fderiv_apply hd _
    calc ∫⁻ x in unitCube ι, ‖iteratedFDeriv ℝ (k + 1) f x‖ₑ ^ 2
        ≤ ∫⁻ x in unitCube ι, Fintype.card ι *
          ∑ i, ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ f x (Pi.single i 1)) x‖ₑ ^ 2 :=
          lintegral_mono fun x => (pow_le_pow_left'
            (enorm_iteratedFDeriv_succ_le k hd x) 2).trans (sq_sum_le_card_mul _ _)
      _ = Fintype.card ι * ∑ i, ∫⁻ x in unitCube ι,
          ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ f x (Pi.single i 1)) x‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum]
          exact fun i _ => ((hp i).continuous_iteratedFDeriv
            (by exact_mod_cast le_top)).enorm.measurable.pow_const 2
      _ ≤ Fintype.card ι * (Fintype.card ι *
          (C * (ENNReal.ofReal (2 * Real.pi) * sobNorm (k + 1 : ℕ) (coeff f)) ^ 2)) := by
          gcongr
          refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _)
          refine (h _ (hf.fderiv_apply _) (hp i)).trans ?_
          gcongr
          exact sobNorm_coeff_fderiv_le k hf hd i
      _ = _ := by ring

omit [DecidableEq ι] in
/-- **Sobolev's inequality** for the derivatives of a smooth periodic function. -/
theorem exists_enorm_iteratedFDeriv_le (j : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : (ι → ℝ) → E,
    IsPeriodic f → ContDiff ℝ ∞ f → ∀ x, ‖iteratedFDeriv ℝ j f x‖ₑ ≤
      C * sobNorm (j + Fintype.card ι) (coeff f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨C, hC, h⟩ := exists_kerNorm_le_sobNorm (ι := ι) E j
  refine ⟨ENNReal.ofReal ((2 * Real.pi) ^ j) * C, by finiteness, fun f hf hd x => ?_⟩
  have hr := fun r => kerNorm_coeff_ne_top r hf hd
  have h1 := norm_iteratedFDeriv_fourierSeries_le hr j x
  rw [← eq_fourierSeries hf hd.continuous (hr 0)] at h1
  rw [← ofReal_norm, mul_assoc]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hr j)]
  gcongr
  exact h _

omit [DecidableEq ι] in
/-- The integral of a periodic function over a bounded set is bounded by that over the cube. -/
theorem exists_setLIntegral_le {K : Set (ι → ℝ)} (hK : Bornology.IsBounded K) :
    ∃ N : ℕ, ∀ g : (ι → ℝ) → ℝ≥0∞, IsPeriodic g →
      ∫⁻ x in K, g x ≤ N * ∫⁻ x in unitCube ι, g x := by
  classical
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  let S : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1)
  let s (n : S) : Set (ι → ℝ) := (fun x => x - fun i => (n.1 i : ℝ)) ⁻¹' unitCube ι
  have hs : K ⊆ ⋃ n, s n := fun x hx => by
    have h1 (i : ι) : |x i| ≤ R := (norm_le_pi_norm x i).trans (by simpa using hR hx)
    refine mem_iUnion.2 ⟨⟨fun i => ⌈x i⌉ - 1, Fintype.mem_piFinset.2 fun i => ?_⟩, fun i _ => ?_⟩
    · have h2 := abs_le.1 (h1 i)
      have h3 : ⌈x i⌉ ≤ ⌈R⌉ := Int.ceil_mono h2.2
      have h4 : ⌈-R⌉ ≤ ⌈x i⌉ := Int.ceil_mono h2.1
      rw [Int.ceil_neg] at h4
      have h5 := Int.floor_le_ceil R
      exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
    · have h2 := Int.le_ceil (x i)
      have h3 := Int.ceil_lt_add_one (x i)
      simp only [Pi.sub_apply, Int.cast_sub, Int.cast_one]
      exact ⟨by linarith, by linarith⟩
  refine ⟨S.card, fun g hg => (lintegral_mono_set hs).trans ((lintegral_iUnion_le _ _).trans ?_)⟩
  have h1 (n : S) : ∫⁻ x in s n, g x = ∫⁻ x in unitCube ι, g x := by
    refine (lintegral_congr fun x => ?_).trans
      ((measurePreserving_sub_right volume fun i => (n.1 i : ℝ)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_subRight _) g (unitCube ι))
    have := hg (x - fun i => (n.1 i : ℝ)) n
    rwa [sub_add_cancel] at this
  simp [h1, tsum_fintype]

end EllipticTorus
