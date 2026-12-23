/-
The Macdonald polynomials as orthogonal polynomials for an integral scalar product.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.NormBoxes
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ScalarProduct
import Canon.Lemmas.DAHA.TypeA.UnitriangularFamily
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The integral scalar product of Macdonald

For `t = q^β` the scalar product of two polynomials in `N` variables is
`⟨f, g⟩ = ∫ Δ f(e^(i x)) g(e^(-i x)) dx` over `[0, 2π]^N`, with the density
`Δ = ∏ (e^(i (x_I - x_J) / 2) - q^m e^(i (x_J - x_I) / 2))` over `I ≠ J` and `0 ≤ m < β`.  If `q` is
not a root of unity, the Macdonald polynomials are the only family of symmetric polynomials that is
orthogonal for it and of the form `m_μ` plus lower terms.  The norms are computed.

## Main definitions

* `DAHA.TypeA.integralScalarProduct β q f g`: the scalar product.

## Main results

* `DAHA.TypeA.integralScalarProduct_eq`: the scalar product as a constant term.
* `DAHA.TypeA.integralScalarProduct_of_isMacdonaldSpecialization`: the Macdonald polynomials are
  orthogonal, with the norms `macdonaldNormRatio`.
* `DAHA.TypeA.isMacdonaldSpecialization_iff_orthogonal`, `DAHA.TypeA.existsUnique_orthogonal`: they
  are the only orthogonal family.
-/

noncomputable section

open Finset MeasureTheory Real SkeinStructure.Macdonald SymmetricFunction
open Complex (I)

namespace DAHA.TypeA

variable {n β : ℕ} {q : ℂˣ}

/-- The point `(e^(i x_1), …, e^(i x_N))`. -/
def expPoint (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℂˣ :=
  Units.mk0 (Complex.exp (I * x j)) (Complex.exp_ne_zero _)

/-- The Macdonald measure for `t = q^β`. -/
def macdonaldMeasure (n β : ℕ) (q : ℂˣ) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∏ m ∈ range β, ∏ p ∈ univ.offDiag,
    (Complex.exp (I * (x p.1 - x p.2) / 2) - (q : ℂ) ^ m * Complex.exp (I * (x p.2 - x p.1) / 2))

/-- The integral scalar product of Macdonald for `t = q^β`. -/
def integralScalarProduct (β : ℕ) (q : ℂˣ) (f g : Laurent ℂ n) : ℂ :=
  ∫ x in Set.Icc (0 : Fin (n + 1) → ℝ) fun _ => 2 * π,
    macdonaldMeasure n β q x * evalPoint (expPoint x) f * evalPoint (expPoint (-x)) g

/-- The value of a monomial at a point of the torus. -/
theorem evalPoint_expPoint_mon (x : Fin (n + 1) → ℝ) (a : Exponent n) :
    evalPoint (expPoint x) (mon a) = ∏ j, Complex.exp (I * a j * x j) := by
  rw [evalPoint_mon, Units.coe_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [expPoint, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul]
  congr 1
  ring

/-- The measure is the value of the density. -/
theorem macdonaldMeasure_eq (x : Fin (n + 1) → ℝ) :
    macdonaldMeasure n β q x = evalPoint (expPoint x) (finiteDensity n β q) := by
  have h : ∀ p ∈ (univ : Finset (Fin (n + 1))).offDiag,
      evalPoint (expPoint x) (mon (eps p.1 - eps p.2)) = Complex.exp (I * (x p.1 - x p.2)) :=
    fun p hp => by
      have hne := (mem_offDiag.1 hp).2.2
      rw [evalPoint_expPoint_mon, Fintype.prod_eq_mul p.1 p.2 hne fun j hj => by
        simp [eps, hj.1, hj.2], ← Complex.exp_add]
      congr 1
      simp only [eps, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
        Pi.single_eq_of_ne hne.symm]
      push_cast
      ring
  have h1 : ∏ p ∈ (univ : Finset (Fin (n + 1))).offDiag, Complex.exp (I * (x p.1 - x p.2) / 2) =
      1 := by
    rw [← Complex.exp_sum, ← Finset.sum_div, ← mul_sum, sum_sub_distrib]
    have : ∑ p ∈ (univ : Finset (Fin (n + 1))).offDiag, (x p.1 : ℂ) =
        ∑ p ∈ (univ : Finset (Fin (n + 1))).offDiag, (x p.2 : ℂ) :=
      sum_equiv (Equiv.prodComm _ _) (fun p => by simp [eq_comm]) fun p _ => rfl
    simp [this]
  simp only [finiteDensity, map_prod, map_sub, map_one, map_smul, smul_eq_mul, macdonaldMeasure]
  refine prod_congr rfl fun m _ => ?_
  calc _ = ∏ p ∈ (univ : Finset (Fin (n + 1))).offDiag, Complex.exp (I * (x p.1 - x p.2) / 2) *
        (1 - ((q ^ m : ℂˣ) : ℂ) * Complex.exp (I * (x p.2 - x p.1))) :=
      prod_congr rfl fun p _ => by
        have e : Complex.exp (I * (x p.2 - x p.1) / 2) =
            Complex.exp (I * (x p.1 - x p.2) / 2) * Complex.exp (I * (x p.2 - x p.1)) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [e, Units.val_pow_eq_pow_val]
        ring
    _ = _ := by
      rw [prod_mul_distrib, h1, one_mul]
      exact prod_equiv (Equiv.prodComm _ _) (fun p => by simp [eq_comm]) fun p hp => by
        rw [h _ (by simpa [eq_comm] using hp)]
        rfl

/-- **The integral over the torus is the constant term.** -/
theorem integral_evalPoint (F : Laurent ℂ n) :
    ∫ x in Set.Icc (0 : Fin (n + 1) → ℝ) fun _ => 2 * π, evalPoint (expPoint x) F =
      (2 * π) ^ (n + 1) * F.coeff 0 := by
  have hmon : ∀ a : Exponent n, ∫ x in Set.Icc (0 : Fin (n + 1) → ℝ) fun _ => 2 * π,
      evalPoint (expPoint x) (mon a) = if a = 0 then (2 * π : ℂ) ^ (n + 1) else 0 := fun a => by
    simp only [evalPoint_expPoint_mon]
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun j (y : ℝ) => Complex.exp (I * a j * y))]
    have h : ∀ j, ∫ y in Set.Icc ((0 : Fin (n + 1) → ℝ) j) (2 * π), Complex.exp (I * a j * y) =
        if a j = 0 then (2 * π : ℂ) else 0 := fun j => by
      rw [integral_Icc_eq_integral_Ioc, Pi.zero_apply,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      split_ifs with h0
      · simp [h0]
      · rw [integral_exp_mul_complex (by simp [h0])]
        have : Complex.exp (I * a j * (2 * π : ℝ)) = 1 := by
          rw [Complex.exp_eq_one_iff]
          exact ⟨a j, by push_cast; ring⟩
        rw [this]
        simp
    rw [prod_congr rfl fun j _ => h j]
    split_ifs with h0
    · simp [h0]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  have hF' : F = ∑ a ∈ F.coeff.support, F.coeff a • (mon a : Laurent ℂ n) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum]
    exact sum_congr rfl fun a _ => by simp [mon]
  conv_lhs => rw [hF']
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, hmon]
    simp +contextual [mul_comm]
  · intro a _
    refine Integrable.const_mul (Continuous.integrableOn_Icc (f := fun x : Fin (n + 1) → ℝ =>
      evalPoint (expPoint x) (mon a)) ?_) _
    simp only [evalPoint_expPoint_mon]
    fun_prop

/-- **The scalar product as a constant term.** -/
theorem integralScalarProduct_eq (f g : Laurent ℂ n) :
    integralScalarProduct β q f g =
      (2 * π) ^ (n + 1) * (f * invertVars g * finiteDensity n β q).coeff 0 := by
  rw [← integral_evalPoint, integralScalarProduct]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h : evalPoint (expPoint (-x)) g = evalPoint (expPoint x) (invertVars g) := by
    rw [evalPoint_invertVars_inv]
    congr 2
    funext j
    refine Units.ext ?_
    simp [expPoint, Complex.exp_neg]
  dsimp only
  rw [h, macdonaldMeasure_eq, map_mul, map_mul]
  ring

/-- The density is symmetric. -/
theorem simpleSwap_finiteDensity (i : Fin n) :
    simpleSwap i (finiteDensity n β q) = finiteDensity n β q := by
  simp only [finiteDensity, map_prod, map_sub, map_one, map_smul, simpleSwap_mon, swapExponent_eps]
  refine prod_congr rfl fun m _ => ?_
  exact prod_equiv (Equiv.prodCongr (Equiv.swap i.castSucc i.succ) (Equiv.swap i.castSucc i.succ))
    (fun p => by simp) fun p _ => rfl

/-- The constant term of the density, as upper and lower products. -/
theorem coeff_zero_finiteDensity_eq (hβ : 0 < β)
    (hq : ∀ d : ℕ, 0 < d → d < β * (n + 1) → q ^ d ≠ 1) :
    (finiteDensity n β q).coeff 0 = ((n + 1).factorial : ℂ) *
      ((∏ x ∈ indexPairs n, upperFactors q β (pairExponent β ⊥ x.1 x.2)) /
        ∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β ⊥ x.1 x.2)) := by
  rw [coeff_zero_finiteDensity hβ fun j h0 hj => hq j h0 (by rw [mul_add]; omega), prod_div_distrib]
  simp [pairExponent, rowLen_bot]

/-- The constant term of the density is not zero. -/
theorem coeff_zero_finiteDensity_ne_zero (hβ : 0 < β)
    (hq : ∀ d : ℕ, 0 < d → d < β * (n + 1) → q ^ d ≠ 1) :
    (finiteDensity n β q).coeff 0 ≠ (0 : ℂ) := by
  have h := prod_factors_ne_zero (K := ℂ) (n := n) (β := β) (μ := ⊥) (by simp [rowLen_bot]) hq
  rw [coeff_zero_finiteDensity_eq hβ hq]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (div_ne_zero h.1 h.2)

/-! ### Macdonald polynomials -/

variable {r v : ℂˣ} {μ ν : YoungDiagram} {P Q : Laurent ℂ n}

/-- A specialised Macdonald polynomial is symmetric, monic and triangular. -/
theorem IsMacdonaldSpecialization.isUnitriangular (h : IsMacdonaldSpecialization r v μ P) :
    IsUnitriangular μ P := by
  obtain ⟨R, V, G, -, -, hG, hv⟩ := h
  refine ⟨fun i => AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_), ?_, fun a ha =>
    hG.triangular a ((hv a).ne_zero ha)⟩
  · have h1 := hv ((swapExponent i).symm a)
    have h2 := congrArg (fun F => F.coeff a) (hG.symmetric i)
    simp only [simpleSwap, AddMonoidAlgebra.coeff_domCongr] at h2 ⊢
    rw [h2] at h1
    exact h1.unique (hv a)
  · have h1 := hv (partitionExponent n μ)
    rw [hG.monic] at h1
    exact h1.unique (MvPolynomial.isRationalValue_one _)

/-- **The specialised Macdonald polynomials for `t = q^β`** exist if `q` is not a root of unity of
small order. -/
theorem exists_isMacdonaldSpecialization_of_pow_ne_one (hβ : 0 < β) (hn : μ.colLen 0 ≤ n + 1)
    (hr : ∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → (r ^ 2) ^ d ≠ 1) :
    ∃ P : Laurent ℂ n, IsMacdonaldSpecialization r (r ^ β) μ P := by
  obtain ⟨R, V, hR, hV⟩ := exists_variable_units
  obtain ⟨J₀, J, hJ, hG, -⟩ :=
    exists_specialised_integralForm (independentParameters_variables hR hV) r (r ^ β) μ hn
  have hR' : MvPolynomial.IsRationalValue ![(r : ℂ), ((r ^ β : ℂˣ) : ℂ)]
      (R : FractionRing (MvPolynomial (Fin 2) ℚ)) r :=
    hR ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), ((r ^ β : ℂˣ) : ℂ)] 0
  have hV' : MvPolynomial.IsRationalValue ![(r : ℂ), ((r ^ β : ℂˣ) : ℂ)]
      (V : FractionRing (MvPolynomial (Fin 2) ℚ)) ((r ^ β : ℂˣ) : ℂ) :=
    hV ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), ((r ^ β : ℂˣ) : ℂ)] 1
  have hne : boxNorm (r ^ 2) (r ^ β) μ ≠ 0 := prod_ne_zero_iff.2 fun b hb h => by
    have h1 := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have h2 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have h3 := μ.rowLen_anti 0 b.1 (Nat.zero_le _)
    have h4 := Nat.mul_le_mul_left β (show μ.colLen b.2 - b.1 ≤ n + 1 by
      have := μ.colLen_anti 0 b.2 (Nat.zero_le _)
      omega)
    have h5 := Nat.mul_le_mul_left β (show 1 ≤ μ.colLen b.2 - b.1 by omega)
    refine hr (μ.rowLen b.1 - b.2 - 1 + β * (μ.colLen b.2 - b.1)) (by omega) (by omega) ?_
    rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
      zpow_neg, inv_eq_iff_mul_eq_one] at h
    rw [pow_add, ← h, ← zpow_natCast (r ^ 2) (μ.rowLen b.1 - b.2 - 1), Nat.cast_sub (by omega),
      Nat.cast_sub h2.le]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  refine ⟨(boxNorm (r ^ 2) (r ^ β) μ)⁻¹ • J, R, V, _, hR, hV, hG, fun a => ?_⟩
  have h := (isRationalValue_of_mem_parameterPairs hR' hV' (hJ a)).div
    (isRationalValue_of_mem_parameterPairs hR' hV' (boxNorm_mem_parameterPairs R V r (r ^ β) μ)) hne
  simpa [div_eq_inv_mul] using h

/-- **Macdonald polynomials are orthogonal for the integral scalar product**, and their norms are
those of `1` times `macdonaldNormRatio`. -/
theorem integralScalarProduct_of_isMacdonaldSpecialization (hβ : 0 < β)
    (hP : IsMacdonaldSpecialization r (r ^ β) μ P) (hQ : IsMacdonaldSpecialization r (r ^ β) ν Q) :
    (μ ≠ ν → integralScalarProduct β (r ^ 2) P Q = 0) ∧
      ((∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → (r ^ 2) ^ d ≠ 1) →
        integralScalarProduct β (r ^ 2) P P =
          macdonaldNormRatio n β (r ^ 2) μ *
            integralScalarProduct β (r ^ 2) (1 : Laurent ℂ n) 1) := by
  have h := coeff_mul_finiteDensity hβ hP hQ
  refine ⟨fun hne => ?_, fun hr => ?_⟩
  · rw [integralScalarProduct_eq, h.1 hne, mul_zero]
  · rw [integralScalarProduct_eq, integralScalarProduct_eq, h.2 hr, map_one, one_mul, one_mul]
    ring

/-- The norm of the Macdonald polynomial of `μ`. -/
theorem integralScalarProduct_self (hβ : 0 < β) (hP : IsMacdonaldSpecialization r (r ^ β) μ P)
    (hr : ∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → (r ^ 2) ^ d ≠ 1) :
    integralScalarProduct β (r ^ 2) P P = (2 * π) ^ (n + 1) * ((n + 1).factorial *
      ∏ i : Fin (n + 1), ∏ j ∈ Ioi i, ∏ m ∈ range β,
        (1 - (((r ^ 2) ^ ((μ.rowLen i : ℤ) - μ.rowLen j + β * ((j : ℤ) - i) + m) : ℂˣ) : ℂ)) /
        (1 - (((r ^ 2) ^ ((μ.rowLen i : ℤ) - μ.rowLen j + β * ((j : ℤ) - i) - m) : ℂˣ) : ℂ))) := by
  have h := prod_factors_ne_zero (K := ℂ) (n := n) (β := β) (μ := ⊥) (by simp [rowLen_bot]) hr
  rw [← prod_finset_product' (indexPairs n) univ Ioi (fun p => by simp [indexPairs]),
    integralScalarProduct_eq, (coeff_mul_finiteDensity hβ hP hP).2 hr,
    coeff_zero_finiteDensity_eq hβ fun d h0 hd => hr d h0 (by omega), macdonaldNormRatio_eq]
  simp only [prod_div_distrib]
  obtain ⟨h2, h3⟩ := h
  obtain ⟨-, h4⟩ := prod_factors_ne_zero (K := ℂ) (n := n) (β := β) le_rfl hr
  change _ = _ * (_ * ((∏ x ∈ indexPairs n, upperFactors (r ^ 2) β (pairExponent β μ x.1 x.2)) /
    ∏ x ∈ indexPairs n, lowerFactors (r ^ 2) β (pairExponent β μ x.1 x.2)))
  field_simp

/-- **The Macdonald polynomials are the orthogonal polynomials of the integral scalar product**: if
`q` is not a root of unity, a family of symmetric polynomials of the form `m_μ` plus lower terms is
orthogonal if and only if it consists of the specialised Macdonald polynomials. -/
theorem isMacdonaldSpecialization_iff_orthogonal (hβ : 0 < β)
    (hr : ∀ d : ℕ, 0 < d → (r ^ 2) ^ d ≠ 1)
    {M : {μ : YoungDiagram // μ.colLen 0 ≤ n + 1} → Laurent ℂ n}
    (hM : ∀ μ, IsUnitriangular μ.1 (M μ)) :
    (∀ μ, IsMacdonaldSpecialization r (r ^ β) μ.1 (M μ)) ↔
      Pairwise fun μ ν => integralScalarProduct β (r ^ 2) (M μ) (M ν) = 0 := by
  refine ⟨fun h μ ν hne => (integralScalarProduct_of_isMacdonaldSpecialization hβ (h μ)
    (h ν)).1 fun e => hne (Subtype.ext e), fun h => ?_⟩
  choose! P hP using fun (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n + 1) =>
    exists_isMacdonaldSpecialization_of_pow_ne_one (r := r) hβ hμ fun d hd _ => hr d hd
  set φ : YoungDiagram → Laurent ℂ n →ₗ[ℂ] ℂ := fun κ =>
    { toFun := fun f => (f * (invertVars (P κ) * finiteDensity n β (r ^ 2))).coeff 0
      map_add' := fun f g => by simp [add_mul]
      map_smul' := fun c f => by simp }
  have hφ' : ∀ κ f, φ κ f = (f * invertVars (P κ) * finiteDensity n β (r ^ 2)).coeff 0 :=
    fun κ f => by rw [mul_assoc]; rfl
  have hπ : (2 * π : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  rintro ⟨μ, hμ⟩
  induction hd : rowPotential μ using Nat.strong_induction_on generalizing μ with
  | _ d ih =>
    suffices hD : M ⟨μ, hμ⟩ - P μ = 0 by
      rw [sub_eq_zero.1 hD]
      exact hP μ hμ
    have hD : ∀ a, (M ⟨μ, hμ⟩ - P μ).coeff a ≠ 0 → (M ⟨μ, hμ⟩).coeff a ≠ 0 ∨ (P μ).coeff a ≠ 0 := by
      intro a ha
      by_contra h'
      push Not at h'
      exact ha (by simp [h'.1, h'.2])
    have hPμ := (hP μ hμ).isUnitriangular
    refine eq_zero_of_apply_eq_zero (P := P) (φ := φ) (fun ν hν => (hP ν hν).isUnitriangular)
      (fun κ hκ a σ => ?_) (fun κ ν hκ hν hne => ?_) (fun κ hκ => ?_)
      (fun i => by rw [map_sub, (hM ⟨μ, hμ⟩).symmetric, hPμ.symmetric])
      (fun a ha => (hD a ha).elim (fun h => ((hM ⟨μ, hμ⟩).triangular a h).1)
        fun h => (hPμ.triangular a h).1) fun κ hκ hne => ?_
    · have hG : ∀ i, simpleSwap i (invertVars (P κ) * finiteDensity n β (r ^ 2)) =
          invertVars (P κ) * finiteDensity n β (r ^ 2) := fun i => by
        rw [map_mul, simpleSwap_finiteDensity,
          simpleSwap_invertVars (hP κ hκ).isUnitriangular.symmetric]
      have h1 : ∀ b : Exponent n, φ κ (mon b) =
          (invertVars (P κ) * finiteDensity n β (r ^ 2)).coeff (-b) := fun b => by
        show (mon b * (invertVars (P κ) * finiteDensity n β (r ^ 2))).coeff 0 = _
        rw [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_zero]
      rw [h1, h1, ← coeff_comp_perm hG (-a) σ]
      rfl
    · rw [hφ', (coeff_mul_finiteDensity hβ (hP ν hν) (hP κ hκ)).1 hne]
    · rw [hφ', (coeff_mul_finiteDensity hβ (hP κ hκ) (hP κ hκ)).2 fun d hd _ => hr d hd]
      exact mul_ne_zero (macdonaldNormRatio_ne_zero_of_pow_ne_one fun d hd _ => hr d hd)
        (coeff_zero_finiteDensity_ne_zero hβ fun d hd _ => hr d hd)
    · have hne' : κ ≠ μ := fun e => hne (by simp [e, (hM ⟨μ, hμ⟩).monic, hPμ.monic])
      have hle : DominanceLE κ μ := dominanceLE_of_isDominated hκ hμ ((hD _ hne).elim
        (fun h => ((hM ⟨μ, hμ⟩).triangular _ h).2) fun h => (hPμ.triangular _ h).2)
      have hlt : rowPotential κ < rowPotential μ :=
        lt_of_not_ge fun h' => hne' ((rowPotential_le hle).2 h')
      have h1 := @h ⟨μ, hμ⟩ ⟨κ, hκ⟩ fun e => hne' (congrArg Subtype.val e).symm
      dsimp only at h1
      rw [(ih _ (hd ▸ hlt) κ hκ rfl).unique (hP κ hκ), integralScalarProduct_eq, mul_eq_zero] at h1
      rw [map_sub, hφ', hφ', h1.resolve_left hπ,
        (coeff_mul_finiteDensity hβ (hP μ hμ) (hP κ hκ)).1 hne'.symm, sub_zero]

/-- **There is exactly one orthogonal family** of symmetric polynomials of the form `m_μ` plus lower
terms, if `q` is not a root of unity. -/
theorem existsUnique_orthogonal (hβ : 0 < β) (hr : ∀ d : ℕ, 0 < d → (r ^ 2) ^ d ≠ 1) :
    ∃! M : {μ : YoungDiagram // μ.colLen 0 ≤ n + 1} → Laurent ℂ n,
      (∀ μ, IsUnitriangular μ.1 (M μ)) ∧
        Pairwise fun μ ν => integralScalarProduct β (r ^ 2) (M μ) (M ν) = 0 := by
  choose M hM using fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n + 1} =>
    exists_isMacdonaldSpecialization_of_pow_ne_one (r := r) hβ μ.2 fun d hd _ => hr d hd
  have hM' := fun μ => (hM μ).isUnitriangular
  exact ⟨M, ⟨hM', (isMacdonaldSpecialization_iff_orthogonal hβ hr hM').1 hM⟩, fun M' h => funext
    fun μ => ((isMacdonaldSpecialization_iff_orthogonal hβ hr h.1).2 h.2 μ).unique (hM μ)⟩

end DAHA.TypeA

end
