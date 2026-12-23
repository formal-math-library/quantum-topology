import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.LevelEleven
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.PeriodCocycle

/-!
# The Petersson product at level eleven

For cusp forms `f`, `g` of weight two for `Γ₀(11)` with periods `a`, `b` and `a'`, `b'` at the
matrices `(7 -2; 11 -3)` and `(8 -3; 11 -4)`, the Petersson product is given by
`8 π² i ⟨f, g⟩ = b conj(a') - a conj(b')`.

## Main results

* `ComplementaryLemmas.Haberland.peterssonProduct_eleven`
* `ComplementaryLemmas.Haberland.peterssonProduct_self_eleven`
-/

open Complex Function
open UpperHalfPlane hiding I
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Real ComplexConjugate MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- A sum over the cosets `H g` may be computed with any system of representatives. -/
theorem finsum_coset_eq {G ι : Type*} [Group G] (H : Subgroup G) {v : G → ℂ}
    (hv : ∀ h ∈ H, ∀ g, v (h * g) = v g) {r : ι → G}
    (hr : Bijective fun i ↦ (((r i)⁻¹ : G) : G ⧸ H)) :
    ∑ᶠ q : G ⧸ H, v q.out⁻¹ = ∑ᶠ i, v (r i) := by
  refine (finsum_eq_of_bijective _ hr fun i ↦ ?_).symm
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (r i)⁻¹
  rw [hh, mul_inv_rev, inv_inv, hv _ (H.inv_mem h.2)]

/-- The lower unipotent matrices `(1 0; u 1)`. -/
def lowerUnipotent (u : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; u, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- Representatives of the twelve cosets of `Γ₀(11)` in `SL(2, ℤ)`, in four orbits of `S T`. -/
def elevenRep (i : Fin 4 × Fin 3) : SL(2, ℤ) :=
  lowerUnipotent (![0, 2, 3, 4] i.1) * (ModularGroup.S * ModularGroup.T) ^ (i.2 : ℕ)

/-- Every point of the projective line over the field with eleven elements is orthogonal to the
lower row of one of the representatives. -/
theorem exists_elevenRep_mul_eq_zero : ∀ a c : ZMod 11, ∃ i,
    ((elevenRep i 1 0 : ℤ) : ZMod 11) * a + ((elevenRep i 1 1 : ℤ) : ZMod 11) * c = 0 := by
  decide

/-- The twelve matrices represent the cosets of `Γ₀(11)`, each once. -/
theorem bijective_elevenRep :
    Bijective fun i ↦ (((elevenRep i)⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 11) := by
  constructor
  · intro i j h
    rw [QuotientGroup.eq, inv_inv, Gamma0_mem] at h
    revert i j
    decide
  · refine fun q ↦ QuotientGroup.induction_on q fun g ↦ ?_
    obtain ⟨i, hi⟩ := exists_elevenRep_mul_eq_zero ((g 0 0 : ℤ) : ZMod 11) ((g 1 0 : ℤ) : ZMod 11)
    refine ⟨i, QuotientGroup.eq.2 ?_⟩
    rw [inv_inv, Gamma0_mem, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    exact hi

variable (f g : CuspForm (Gamma0 11) 2)

/-- Two matrices whose quotient lies in `Γ₀(11)` have the same period. -/
theorem cuspPeriod_eleven_eq {s t : SL(2, ℤ)} (h : ((s * t⁻¹ : SL(2, ℤ)) 1 0 : ZMod 11) = 0) :
    cuspPeriod f s = cuspPeriod f t := by
  have h1 : s * t⁻¹ ∈ (Gamma0 11 : Subgroup (GL (Fin 2) ℝ)).comap (mapGL ℝ) := by
    rw [comap_gamma0]
    exact Gamma0_mem.2 h
  rw [← cuspPeriod_mul_left f h1 t, inv_mul_cancel_right]

/-- The periods at `1` and at `S` are opposite, and so are those at a matrix with lower row
`(3, 11)`. -/
theorem cuspPeriod_eleven_add {s : SL(2, ℤ)}
    (h : ((s * ModularGroup.S⁻¹ : SL(2, ℤ)) 1 0 : ZMod 11) = 0) :
    cuspPeriod f ModularGroup.T + cuspPeriod f s = 0 := by
  rw [cuspPeriod_eleven_eq f h, ← one_mul ModularGroup.S, cuspPeriod_mul_S,
    cuspPeriod_eleven_eq f (s := ModularGroup.T) (t := 1) (by decide), add_neg_cancel]

/-- The period at `(7 -2; 11 -3)`. -/
theorem eichlerPeriod_elevenA :
    f.eichlerPeriod ⟨WeightTwoPeriods.elevenA, WeightTwoPeriods.elevenA_mem⟩ =
      -cuspPeriod f (lowerUnipotent 4) := by
  have hA : WeightTwoPeriods.elevenA = ModularGroup.T * (ModularGroup.S * (ModularGroup.T ^ 3 *
      (ModularGroup.S * (ModularGroup.T ^ 4 * ModularGroup.S)))) := by decide
  have h1 : primitive f (ModularGroup.T * ModularGroup.S * ModularGroup.T ^ 3 * ModularGroup.S *
      ModularGroup.T ^ 4 * ModularGroup.S) = primitive f 1 := by
    rw [← primitive_mul_left f (h := WeightTwoPeriods.elevenA) (by
      rw [comap_gamma0]; exact WeightTwoPeriods.elevenA_mem) 1, mul_one, hA]
    simp only [mul_assoc]
  rw [eichlerPeriod_eq_primitive_sub f _ UpperHalfPlane.I]
  simp only [hA, mul_smul]
  rw [primitive_T_smul, one_mul, primitive_S_smul, primitive_T_pow_smul, primitive_S_smul,
    primitive_T_pow_smul, primitive_S_smul, h1]
  have h2 := cuspPeriod_eleven_add f (s := ModularGroup.T * ModularGroup.S * ModularGroup.T ^ 3 *
    ModularGroup.S * ModularGroup.T ^ 4) (by decide)
  rw [cuspPeriod_eleven_eq f (s := ModularGroup.T * ModularGroup.S * ModularGroup.T ^ 3)
    (t := lowerUnipotent 4) (by decide)]
  linear_combination -h2

/-- The period at `(8 -3; 11 -4)`. -/
theorem eichlerPeriod_elevenB :
    f.eichlerPeriod ⟨WeightTwoPeriods.elevenB, WeightTwoPeriods.elevenB_mem⟩ =
      -cuspPeriod f (lowerUnipotent 3) := by
  have hB : WeightTwoPeriods.elevenB = ModularGroup.T * (ModularGroup.S * (ModularGroup.T ^ 4 *
      (ModularGroup.S * (ModularGroup.T ^ 3 * ModularGroup.S)))) := by decide
  have h1 : primitive f (ModularGroup.T * ModularGroup.S * ModularGroup.T ^ 4 * ModularGroup.S *
      ModularGroup.T ^ 3 * ModularGroup.S) = primitive f 1 := by
    rw [← primitive_mul_left f (h := WeightTwoPeriods.elevenB) (by
      rw [comap_gamma0]; exact WeightTwoPeriods.elevenB_mem) 1, mul_one, hB]
    simp only [mul_assoc]
  rw [eichlerPeriod_eq_primitive_sub f _ UpperHalfPlane.I]
  simp only [hB, mul_smul]
  rw [primitive_T_smul, one_mul, primitive_S_smul, primitive_T_pow_smul, primitive_S_smul,
    primitive_T_pow_smul, primitive_S_smul, h1]
  have h2 := cuspPeriod_eleven_add f (s := ModularGroup.T * ModularGroup.S * ModularGroup.T ^ 4 *
    ModularGroup.S * ModularGroup.T ^ 3) (by decide)
  rw [cuspPeriod_eleven_eq f (s := ModularGroup.T * ModularGroup.S * ModularGroup.T ^ 4)
    (t := lowerUnipotent 3) (by decide)]
  linear_combination -h2

/-- The terms of Haberland's formula at the three points of an orbit of `R = S T`. -/
theorem orbit_sum_eq {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f g : CuspForm Γ 2)
    (s : SL(2, ℤ)) :
    ∑ j : Fin 3, cuspPeriod f (s * (ModularGroup.S * ModularGroup.T) ^ (j : ℕ)) *
        conj (cuspPeriod g (s * (ModularGroup.S * ModularGroup.T) ^ (j : ℕ) *
          (ModularGroup.S * ModularGroup.T)) -
          cuspPeriod g (s * (ModularGroup.S * ModularGroup.T) ^ (j : ℕ) *
            (ModularGroup.S * ModularGroup.T) ^ 2)) =
      3 * (cuspPeriod f s * conj (cuspPeriod g (s * (ModularGroup.S * ModularGroup.T))) -
        cuspPeriod f (s * (ModularGroup.S * ModularGroup.T)) * conj (cuspPeriod g s)) := by
  set R := ModularGroup.S * ModularGroup.T with hR
  have h3 : s * R ^ 3 = -s := by rw [S_mul_T_pow_three, mul_neg, mul_one]
  have h4 : s * R ^ 4 = -(s * R) := by rw [pow_succ R 3, ← mul_assoc, h3, neg_mul]
  have hneg (t : SL(2, ℤ)) : cuspPeriod g (-t) = cuspPeriod g t := by
    simp only [cuspPeriod, slash_neg]
  have hf := cuspPeriod_add_add f s
  have hg := congrArg conj (cuspPeriod_add_add g s)
  rw [map_add, map_add, map_zero] at hg
  rw [← hR] at hf hg
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one,
    mul_assoc, ← pow_succ, ← pow_add, Nat.reduceAdd, h3, h4, hneg, map_sub]
  linear_combination (conj (cuspPeriod g s) - conj (cuspPeriod g (s * R))) * hf +
    (cuspPeriod f (s * R) - cuspPeriod f s) * hg

/-- **The Petersson product at level eleven.** -/
theorem peterssonProduct_eleven :
    8 * π ^ 2 * I * CuspForm.peterssonProduct (Gamma0 11) 2 f g =
      f.eichlerPeriod ⟨WeightTwoPeriods.elevenB, WeightTwoPeriods.elevenB_mem⟩ *
          conj (g.eichlerPeriod ⟨WeightTwoPeriods.elevenA, WeightTwoPeriods.elevenA_mem⟩) -
        f.eichlerPeriod ⟨WeightTwoPeriods.elevenA, WeightTwoPeriods.elevenA_mem⟩ *
          conj (g.eichlerPeriod ⟨WeightTwoPeriods.elevenB, WeightTwoPeriods.elevenB_mem⟩) := by
  set v : SL(2, ℤ) → ℂ := fun s ↦ cuspPeriod f s *
    conj (cuspPeriod g (s * (ModularGroup.S * ModularGroup.T)) -
      cuspPeriod g (s * (ModularGroup.S * ModularGroup.T) ^ 2)) with hv
  have h1 : 48 * π ^ 2 * I * CuspForm.peterssonProduct (Gamma0 11) 2 f g =
      ∑ᶠ q : SL(2, ℤ) ⧸ (Gamma0 11 : Subgroup (GL (Fin 2) ℝ)).comap (mapGL ℝ), v q.out⁻¹ :=
    peterssonProduct_eq_finsum_cuspPeriod f g
  have hinv : ∀ h ∈ (Gamma0 11 : Subgroup (GL (Fin 2) ℝ)).comap (mapGL ℝ), ∀ s,
      v (h * s) = v s := fun h hh s ↦ by
    simp only [hv, mul_assoc, cuspPeriod_mul_left f hh, cuspPeriod_mul_left g hh]
  have hbij : Bijective fun i ↦ (((elevenRep i)⁻¹ : SL(2, ℤ)) :
      SL(2, ℤ) ⧸ (Gamma0 11 : Subgroup (GL (Fin 2) ℝ)).comap (mapGL ℝ)) := by
    rw [comap_gamma0]
    exact bijective_elevenRep
  rw [finsum_coset_eq _ hinv hbij, finsum_eq_sum_of_fintype, Fintype.sum_prod_type] at h1
  simp only [hv, elevenRep, orbit_sum_eq, Fin.sum_univ_four] at h1
  have hR (h : CuspForm (Gamma0 11) 2) :
      cuspPeriod h (lowerUnipotent 0 * (ModularGroup.S * ModularGroup.T)) = 0 := by
    have h2 := cuspPeriod_add_add h (lowerUnipotent 0)
    have h3 := cuspPeriod_mul_S h (lowerUnipotent 0)
    rw [cuspPeriod_eleven_eq h (s := lowerUnipotent 0 * (ModularGroup.S * ModularGroup.T) ^ 2)
      (t := lowerUnipotent 0 * ModularGroup.S) (by decide)] at h2
    linear_combination h2 - h3
  have hR2 (h : CuspForm (Gamma0 11) 2) :
      cuspPeriod h (lowerUnipotent 2 * (ModularGroup.S * ModularGroup.T)) = 0 := by
    rw [cuspPeriod_eleven_eq h (t := lowerUnipotent 0 * (ModularGroup.S * ModularGroup.T) *
      ModularGroup.S) (by decide), cuspPeriod_mul_S, hR, neg_zero]
  have hR3 (h : CuspForm (Gamma0 11) 2) :
      cuspPeriod h (lowerUnipotent 3 * (ModularGroup.S * ModularGroup.T)) =
        -cuspPeriod h (lowerUnipotent 2) := by
    rw [cuspPeriod_eleven_eq h (t := lowerUnipotent 2 * ModularGroup.S) (by decide),
      cuspPeriod_mul_S]
  have hR4 (h : CuspForm (Gamma0 11) 2) :
      cuspPeriod h (lowerUnipotent 4 * (ModularGroup.S * ModularGroup.T)) =
        -cuspPeriod h (lowerUnipotent 3) := by
    rw [cuspPeriod_eleven_eq h (t := lowerUnipotent 3 * ModularGroup.S) (by decide),
      cuspPeriod_mul_S]
  have h2 (h : CuspForm (Gamma0 11) 2) : cuspPeriod h (lowerUnipotent 2) =
      cuspPeriod h (lowerUnipotent 3) - cuspPeriod h (lowerUnipotent 4) := by
    have h3 := cuspPeriod_add_add h (lowerUnipotent 3)
    rw [hR3, cuspPeriod_eleven_eq h (s := lowerUnipotent 3 * (ModularGroup.S * ModularGroup.T) ^ 2)
      (t := lowerUnipotent 4 * ModularGroup.S) (by decide), cuspPeriod_mul_S] at h3
    linear_combination -h3
  simp only [Matrix.cons_val, hR, hR2, hR3, hR4, h2, map_neg, map_sub, map_zero] at h1
  rw [eichlerPeriod_elevenA, eichlerPeriod_elevenB, eichlerPeriod_elevenA, eichlerPeriod_elevenB,
    map_neg, map_neg]
  linear_combination h1 / 6

/-- **The Petersson norm at level eleven**: `4 π² ⟨f, f⟩` is the area of the parallelogram of the
two periods. -/
theorem peterssonProduct_self_eleven :
    4 * π ^ 2 * CuspForm.peterssonProduct (Gamma0 11) 2 f f =
      ((conj (f.eichlerPeriod ⟨WeightTwoPeriods.elevenA, WeightTwoPeriods.elevenA_mem⟩) *
        f.eichlerPeriod ⟨WeightTwoPeriods.elevenB, WeightTwoPeriods.elevenB_mem⟩).im : ℂ) := by
  set a := f.eichlerPeriod ⟨WeightTwoPeriods.elevenA, WeightTwoPeriods.elevenA_mem⟩
  set b := f.eichlerPeriod ⟨WeightTwoPeriods.elevenB, WeightTwoPeriods.elevenB_mem⟩
  have h1 : 8 * π ^ 2 * I * CuspForm.peterssonProduct (Gamma0 11) 2 f f = b * conj a - a * conj b :=
    peterssonProduct_eleven f f
  have h2 := sub_conj (conj a * b)
  rw [map_mul, conj_conj] at h2
  push_cast at h2
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  linear_combination h1 + h2

end ComplementaryLemmas.Haberland
