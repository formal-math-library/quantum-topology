/-
The expansion of the coloured Jones function of a knot at large colours, in series.
-/
import Canon.Lemmas.HomogeneousBraid.LargeColour
import Canon.Lemmas.HomogeneousBraid.Recursion

/-!
# Large colours of a word, and recursions on series

The lemmas of `Canon.Lemmas.HomogeneousBraid` that need homogeneity only for Laurent polynomial
coefficients, here for every word and for series in `ħ` as coefficients.

* `sum_shifted_series_eq_zero`: an operator that kills a series in `θ` and `ħ` kills the
  coefficients of its expansion at `z = 0`.
* `exists_numerators_colourSeries`: the large colour expansion of a word whose permutation is one
  cycle.
-/

namespace ConjectureProofs.GukovManolescu.Recovers

open PowerSeries Finset HomogeneousBraid MelvinMorton

/-- **Recursions pass to the expansion at `z = 0`.**  If the operator kills `W`, the
series `h i` in `ħ` of the expansions at `z = 0` satisfy the same recursion at `s = e ^ (ħ / 2)`.
This is `HomogeneousBraid.sum_shifted_eq_zero` for series in place of Laurent polynomials. -/
theorem sum_shifted_series_eq_zero {α : Type*} (A : Finset α) (c : α → ℚ) (k l e : α → ℤ)
    {Δ : LaurentPolynomial ℚ} (hΔ : Δ ≠ 0) (W : PowerSeries (PowerSeries ℚ))
    (S : ℕ → LaurentSeries ℚ) (h : ℤ → PowerSeries ℚ)
    (hS : ∀ j, IsLinked Δ (coeff j W) (S j))
    (hcoef : ∀ j i, (S j).coeff i = coeff j (h i))
    (hW : applyOperator A c k l e W = 0) (i : ℤ) :
    ∑ a ∈ A, PowerSeries.C (c a) *
      ((expUnitB (((e a + k a * (i - 2 * l a) : ℤ) : ℚ) / 2) : (PowerSeries ℚ)ˣ) :
        PowerSeries ℚ) * h (i - 2 * l a) = 0 := by
  ext J
  set T' : LaurentSeries ℚ := ∑ a ∈ A, ∑ u ∈ Finset.HasAntidiagonal.antidiagonal J,
    HahnSeries.C (c a * (((e a : ℚ) / 2) ^ u.1 / u.1.factorial)) *
      (expandAtZero (LaurentPolynomial.T (2 * l a)) * ∑ p ∈ range (u.2 + 1),
        HahnSeries.C ((k a : ℚ) ^ p / p.factorial) * eulerSeries^[p] (S (u.2 - p))) with hT'
  have hlink : IsLinked Δ (coeff J (applyOperator A c k l e W)) T' := by
    rw [applyOperator, map_sum]
    refine isLinked_sum A fun a _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_mul, Finset.mul_sum]
    refine isLinked_sum _ fun u _ => ?_
    have hterm : PowerSeries.C (c a) * expandAtExp (LaurentPolynomial.T (2 * l a)) *
          (coeff u.1 (qPower ((e a : ℚ) / 2)) * coeff u.2 (shiftColour (k a) W)) =
        PowerSeries.C (c a * (((e a : ℚ) / 2) ^ u.1 / u.1.factorial)) *
          (expandAtExp (LaurentPolynomial.T (2 * l a)) * ∑ p ∈ range (u.2 + 1),
            PowerSeries.C ((k a : ℚ) ^ p / p.factorial) *
              (derivative ℚ)^[p] (coeff (u.2 - p) W)) := by
      rw [qPower, PowerSeries.coeff_map, coeff_coe_expUnit, shiftColour, coeff_mk, map_mul]
      ring
    rw [hterm]
    exact ((isLinked_sum _ fun p _ => ((hS _).derivative_iterate p).const_mul _).mul_left _
      ).const_mul _
  rw [hW, map_zero] at hlink
  have hzero := congrArg (fun x : LaurentSeries ℚ => x.coeff i) (hlink.eq_zero hΔ)
  rw [map_zero]
  simp only [hT', HahnSeries.coeff_zero, HahnSeries.coeff_sum, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, expandAtZero_T, one_mul, coeff_eulerSeries_iterate,
    hcoef] at hzero
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hzero
  rw [show ((e a + k a * (i - 2 * l a) : ℤ) : ℚ) / 2 =
      (e a : ℚ) / 2 + (k a : ℚ) * (((i - 2 * l a : ℤ) : ℚ) / 2) by push_cast; ring, expUnit_add,
    Units.val_mul, mul_assoc, mul_assoc, coeff_C_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_coe_expUnit, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_coe_expUnit, mul_pow]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The numerator of `ħ ^ j` in the large colour expansion, from the numerators in powers of
`q - 1`. -/
noncomputable def colourNumerator (R : ℕ → Polynomial ℤ) (Δ : LaurentPolynomial ℤ) (j : ℕ) :
    LaurentPolynomial ℚ :=
  ∑ n ∈ Finset.range (j + 1), LaurentPolynomial.C ((-1) ^ j * expSubOneCoeff j n) *
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * (j - n)) *
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (R n))

/-- The first numerator is that in powers of `q - 1`. -/
theorem colourNumerator_zero {R : ℕ → Polynomial ℤ} (hR : R 0 = 1) (Δ : LaurentPolynomial ℤ) :
    colourNumerator R Δ 0 = 1 := by
  simp [colourNumerator, expSubOneCoeff, hR]

/-- An integral expansion with numerators `R` over the powers of the Alexander polynomial becomes
at `q = e ^ ħ` a series in `θ` and `ħ` with the numerators `colourNumerator`. -/
theorem exists_colourSeries {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    {R : ℕ → Polynomial ℤ} {d : Polynomial ℤ} {dinv : PowerSeries ℤ}
    (hdinv : (d : PowerSeries ℤ) * dinv = 1)
    (hd : Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
      Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))
    (hF : IsIntegralExpansion (m + 1) w (ratSeries R dinv)) :
    (∀ j, LaurentPolynomial.invert
        (colourNumerator R (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) j) =
      colourNumerator R (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) j) ∧
    ∃ W : PowerSeries (PowerSeries ℚ),
      (∀ j, coeff j W * expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * j + 1) =
          expandColour
          (colourNumerator R (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) j)) ∧
      (∀ j, rescale (-1) (coeff j W) = coeff j W) ∧
      ∀ N : ℕ, 1 ≤ N →
        rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
          evalColour N W := by
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  set Δ := Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) with hΔ
  set Rh : ℕ → LaurentPolynomial ℤ := fun n => Polynomial.aeval
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (R n) with hRh
  have hinvert : ∀ p : LaurentPolynomial ℤ,
      LaurentPolynomial.invert (φ p) = φ (LaurentPolynomial.invert p) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T k a =>
      simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, hφ,
        LaurentPolynomial.mapRingHom_intCast_T]
      rw [eq_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a]
      simp
  have hsymR : ∀ n, LaurentPolynomial.invert (φ (Rh n)) = φ (Rh n) := fun n => by
    rw [hinvert, hRh, LaurentPolynomial.invert_aeval_T_add_T_neg_sub_two]
  have hsymΔ : LaurentPolynomial.invert (φ Δ) = φ Δ := by
    rw [hinvert, ← hd, LaurentPolynomial.invert_aeval_T_add_T_neg_sub_two]
  -- the inverse of the Alexander polynomial at `x = e ^ θ`
  set V := expSubstSeries (dinv.subst (alphaSq 1)) with hV
  have hΔV : ∀ N : ℕ, rescale (N : ℚ) (expandColour (φ Δ)) *
      expSubstSeries (dinv.subst (alphaSq N)) = 1 := by
    intro N
    have h := congrArg expSubstSeries (expandAtPow_aeval_mul_subst N d dinv hdinv)
    rw [map_mul, map_one, expSubstSeries_expandAtPow, hd, Int.cast_natCast] at h
    exact h
  have hV1 : expandColour (φ Δ) * V = 1 := by
    have h := hΔV 1
    rwa [Nat.cast_one, rescale_one, RingHom.id_apply] at h
  have hVN : ∀ N : ℕ, expSubstSeries (dinv.subst (alphaSq N)) = rescale (N : ℚ) V := by
    intro N
    refine (left_inv_eq_right_inv ?_ (hΔV N)).symm
    rw [← map_mul, mul_comm, hV1, map_one]
  -- numerators and series
  set G : ℕ → PowerSeries ℚ := fun n => expandColour (φ (Rh n)) * V ^ (2 * n + 1) with hG
  set W : PowerSeries (PowerSeries ℚ) := PowerSeries.mk fun j => ∑ n ∈ Finset.range (j + 1),
    PowerSeries.C ((-1) ^ j * expSubOneCoeff j n) * G n with hW
  have hGeven : ∀ n, rescale (-1) (G n) = G n := by
    intro n
    have hV' : rescale (-1) V = V := by
      refine left_inv_eq_right_inv ?_ hV1
      rw [← hsymΔ, ← rescale_neg_one_expandColour, ← map_mul, mul_comm, hV1, map_one]
    rw [hG]
    simp only [map_mul, map_pow, hV', rescale_neg_one_expandColour, hsymR]
  have hWeven : ∀ j, rescale (-1) (coeff j W) = coeff j W := by
    intro j
    simp only [hW, coeff_mk, map_sum, map_mul, hGeven, rescale_constant]
  -- the coloured Jones polynomials
  obtain ⟨J, hJ, hJF⟩ := hF
  have hJones : ∀ N : ℕ, 1 ≤ N →
      rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
        evalColour N W := by
    intro N hN
    rw [← hJ N hN, LaurentPolynomial.rescale_expSubst,
      LaurentPolynomial.expExpansion_mapDomain_mul,
      show ((4 : ℤ) : ℚ) * (-1 / 4) = -1 by norm_num, ← LaurentPolynomial.rescale_expSubst,
      ← expSubstSeries_expandAtOne, ← hJF N hN, specialize_ratSeries]
    have hterm : ∀ n, expSubstSeries (expandAtPow (N : ℤ) (Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (R n)) *
        dinv.subst (alphaSq N) ^ (2 * n + 1)) = rescale (N : ℚ) (G n) := by
      intro n
      rw [map_mul, map_pow, hVN, expSubstSeries_expandAtPow, Int.cast_natCast, hG, map_mul,
        map_pow]
    ext k
    rw [coeff_rescale, coeff_expSubstSeries_diagonalHom, coeff_evalColour, Finset.mul_sum]
    simp only [hterm, hW, coeff_mk, map_sum, coeff_C_mul, Finset.mul_sum]
    simp only [coeff_mul, coeff_rescale, Finset.mul_sum]
    have hmem : ∀ x y, x ∈ Finset.range (k + 1) ∧ y ∈ Finset.range (x + 1) ↔
        x ∈ Finset.Icc y k ∧ y ∈ Finset.range (k + 1) := fun x y => by
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
    rw [Finset.sum_comm' hmem]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.sum_subset (s₁ := Finset.Icc n k) (fun a ha => ?_) fun a ha ha' => ?_).symm.trans
      (Finset.sum_congr rfl fun a ha => ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
      omega
    · simp only [Finset.mem_Icc, Finset.mem_range] at ha ha'
      rw [coeff_exp_sub_one_pow_of_lt (by omega : a < n)]
      ring
    · simp only [Finset.mem_Icc] at ha
      have hev := congrArg (coeff (k - a)) (hGeven n)
      rw [coeff_rescale] at hev
      have hk : (-1 : ℚ) ^ k = (-1) ^ a * (-1) ^ (k - a) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [expSubOneCoeff]
      linear_combination (N : ℚ) ^ (k - a) * coeff a ((exp ℚ - 1 : PowerSeries ℚ) ^ n) *
        coeff (k - a) (G n) * hk +
        (N : ℚ) ^ (k - a) * coeff a ((exp ℚ - 1 : PowerSeries ℚ) ^ n) * (-1) ^ a * hev
  refine ⟨fun j => ?_, W, fun j => ?_, hWeven, hJones⟩
  · simp only [colourNumerator, map_sum, map_mul, map_pow, LaurentPolynomial.invert_C, ← hφ,
      hsymΔ]
    exact Finset.sum_congr rfl fun n _ => by rw [hsymR n]
  · rw [hW, coeff_mk, Finset.sum_mul, colourNumerator, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp only [map_mul, map_pow, expandColour_C, hG]
    rw [show 2 * j + 1 = 2 * n + 1 + 2 * (j - n) by omega, pow_add]
    have hu : (V * expandColour (φ Δ)) ^ (2 * n + 1) = 1 := by rw [mul_comm, hV1, one_pow]
    linear_combination PowerSeries.C (-1 : ℚ) ^ j * PowerSeries.C (expSubOneCoeff j n) *
      expandColour (φ (Rh n)) * expandColour (φ Δ) ^ (2 * (j - n)) * hu

/-- **The large colour expansion of a word.**  With `q` the inverse of the fourth power of the
variable of `ColoredJones.normalized`, a word whose permutation is one cycle has symmetric
Laurent polynomials `P j`, `P 0 = 1`, and a series `W` in `θ` and `ħ` with
`W j * Δ (e ^ θ) ^ (2 * j + 1) = P j (e ^ θ)` that takes at `θ = n ħ` the coloured Jones polynomial
at `q = e ^ ħ`. -/
theorem exists_numerators_colourSeries {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : (Braid.strandPerm w).IsCycleOn Set.univ) :
    ∃ (P : ℕ → LaurentPolynomial ℚ) (W : PowerSeries (PowerSeries ℚ)),
      P 0 = 1 ∧ (∀ j, LaurentPolynomial.invert (P j) = P j) ∧
      (∀ j, coeff j W * expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * j + 1) =
          expandColour (P j)) ∧
      (∀ j, rescale (-1) (coeff j W) = coeff j W) ∧
      ∀ N : ℕ, 1 ≤ N →
        rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
          evalColour N W := by
  obtain ⟨R, d, dinv, hR0, hdinv, hd, hF⟩ :=
    exists_isIntegralExpansion_ratSeries (Nat.succ_pos m) w hw
  obtain ⟨hinv, W, hW, hWeven, hJ⟩ := exists_colourSeries w hdinv hd hF
  exact ⟨_, W, colourNumerator_zero hR0 _, hinv, hW, hWeven, hJ⟩

end ConjectureProofs.GukovManolescu.Recovers
