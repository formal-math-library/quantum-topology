import Canon.KZ.Associator
import Canon.Associator.Drinfeld
import Canon.Lemmas.KZ.WordCoeff
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Series
import Mathlib.Analysis.Analytic.Basic

/-!
# The coefficients of the Knizhnik–Zamolodchikov associator

The associator `KZ.phi` of the reduced equation has the coefficients `Canon.FiniteType.KZ.coeff`
of Le and Murakami. Series in two letters are evaluated at the two letter operators on functions
of short words; the images of the two normalised solutions are the tangential solutions there, so
the image of `KZ.phi` is the associator of the two operators.

## Main results

* `Bridge.KZ.wordCoeff_phi`: the coefficient of a word.
* `Bridge.KZ.coeff_eval_phi`: the part of each degree of a value of the associator.
-/

open Filter Topology Set Finset
open scoped Real

noncomputable section

namespace Bridge.KZ

open Canon.FiniteType.KZ (WordOperator ShortWord letterOperator wordValue isWordCoeff_wordValue
  isNilpotentSpace_lengthRaising letterOperator_mem lengthRaising prod_map_eq_zero)
open Canon.NilpotentODE (IsTangentialSolution kzBase kzRegular logExp poleCoeff)

local instance shortWordFintype (N : ℕ) : Fintype (ShortWord N) :=
  (List.finite_length_lt (Fin 2) N).fintype

variable (N : ℕ)

/-- Scalars associate with products of operators on short words. -/
local instance isScalarTower_wordOperator : IsScalarTower ℂ (WordOperator N) (WordOperator N) :=
  ⟨fun c x y => by ext v; simp⟩

/-- Scalars commute with products of operators on short words. -/
local instance smulCommClass_wordOperator : SMulCommClass ℂ (WordOperator N) (WordOperator N) :=
  ⟨fun c x y => by ext v; simp⟩

/-- The value of a polynomial in two letters at the two letter operators on short words. -/
def polyValue : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] WordOperator N :=
  FreeAlgebra.lift ℂ ![letterOperator N 0, letterOperator N 1]

/-- The value at a word is the product of its letters. -/
theorem polyValue_basis (w : FreeMonoid (Fin 2)) :
    polyValue N (FreeAlgebra.basisFreeMonoid ℂ (Fin 2) w) =
      (w.toList.map ![letterOperator N 0, letterOperator N 1]).prod := by
  rw [FreeAlgebra.basisFreeMonoid_apply]
  induction w using FreeMonoid.recOn with
  | one => simp
  | of_mul x w hw => simp [polyValue, FreeMonoid.toList_mul, ← hw]

/-- The values at short words read off the coefficients of a polynomial. -/
theorem wordValue_polyValue {u : List (Fin 2)} (hu : u.length < N) (a : FreeAlgebra ℂ (Fin 2)) :
    wordValue N u (polyValue N a) =
      (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr a (FreeMonoid.ofList u) := by
  classical
  refine LinearMap.congr_fun (f := (wordValue N u).toLinearMap ∘ₗ (polyValue N).toLinearMap)
    (g := (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord (FreeMonoid.ofList u))
    ((FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).ext fun v => ?_) a
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ContinuousLinearMap.coe_coe,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, polyValue_basis,
    (isWordCoeff_wordValue N).apply_prod _ hu]
  exact if_congr (by rw [eq_comm]; exact FreeMonoid.ofList.eq_symm_apply)
    rfl rfl

/-- The value of a polynomial is the sum over short words of its coefficients times the products
of the letters. -/
theorem polyValue_eq_sum (a : FreeAlgebra ℂ (Fin 2)) :
    polyValue N a = ∑ w : ShortWord N,
      (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr a (FreeMonoid.ofList w.1) •
        (w.1.map ![letterOperator N 0, letterOperator N 1]).prod := by
  classical
  have h : (polyValue N).toLinearMap = ∑ w : ShortWord N,
      ((FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord (FreeMonoid.ofList w.1)).smulRight
        (w.1.map ![letterOperator N 0, letterOperator N 1]).prod := by
    refine (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).ext fun v => ?_
    simp only [AlgHom.toLinearMap_apply, polyValue_basis, LinearMap.sum_apply,
      LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    rcases lt_or_ge v.toList.length N with hv | hv
    · rw [Fintype.sum_eq_single ⟨v.toList, hv⟩ fun w hw => by
        rw [if_neg fun (e : v = FreeMonoid.ofList w.1) =>
          hw (Subtype.ext (congrArg FreeMonoid.toList e).symm)]
        exact zero_smul ℂ _]
      simp
    · rw [prod_map_eq_zero (isNilpotentSpace_lengthRaising N) (letterOperator_mem N 0)
        (letterOperator_mem N 1) hv]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [if_neg fun (e : v = FreeMonoid.ofList w.1) => absurd w.2 (by
        have : v.toList = w.1 := congrArg FreeMonoid.toList e
        rw [this] at hv
        omega)]
      exact zero_smul ℂ _
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun h a

/-- The value of a series at the two letter operators on short words. -/
def seriesValue : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) →ₗ[ℂ] WordOperator N :=
  ∑ d ∈ range N, (polyValue N).toLinearMap ∘ₗ GradedCompletion.component _ d

/-- The value of a series, degree by degree. -/
theorem seriesValue_apply (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    seriesValue N x = ∑ d ∈ range N, polyValue N (GradedCompletion.component _ d x) := by
  simp [seriesValue, LinearMap.sum_apply]

/-- Polynomials of degree at least `N` vanish on short words. -/
theorem polyValue_eq_zero {d : ℕ} {a : FreeAlgebra ℂ (Fin 2)}
    (ha : a ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) (hd : N ≤ d) : polyValue N a = 0 := by
  rw [polyValue_eq_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  have h : (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr a (FreeMonoid.ofList w.1) = 0 := by
    refine FreeAlgebra.repr_eq_zero_of_mem_gradedPart ha ?_
    have := w.2
    simp only [FreeMonoid.length, FreeMonoid.toList_ofList]
    omega
  exact smul_eq_zero_of_left (M₀ := ℂ) h (_ : WordOperator N)

/-- The value of a series is the sum over short words of its coefficients times the products of
the letters. -/
theorem seriesValue_eq_sum (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    seriesValue N x = ∑ w : ShortWord N, _root_.KZ.wordCoeff (FreeMonoid.ofList w.1) x •
      (w.1.map ![letterOperator N 0, letterOperator N 1]).prod := by
  simp only [seriesValue_apply, polyValue_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_eq_single w.1.length (fun d _ hd =>
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart (GradedCompletion.component_mem d x)
      (w := FreeMonoid.ofList w.1) hd.symm) (fun h => absurd (Finset.mem_range.2 w.2) h)]
  rfl

/-- The values of a product are the products of the values. -/
theorem seriesValue_mul (x y : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    seriesValue N (x * y) = seriesValue N x * seriesValue N y := by
  simp only [seriesValue_apply, GradedCompletion.component_mul, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.2.1, p.2.2)) ?_ ?_ ?_ fun _ _ _ => rfl
  · intro p hp _
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨d, i, j⟩ hp _ ⟨d', i', j'⟩ hp' _ e
    simp only [Prod.mk.injEq] at e
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp hp'
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : d = d' := hp.2.symm.trans hp'.2
    rfl
  · rintro ⟨i, j⟩ _ hne
    refine ⟨⟨i + j, i, j⟩, Finset.mem_sigma.2 ⟨?_, Finset.mem_antidiagonal.2 rfl⟩, hne, rfl⟩
    rw [Finset.mem_range]
    by_contra hij
    refine hne ?_
    rw [← map_mul, polyValue_eq_zero N (SetLike.mul_mem_graded
      (GradedCompletion.component_mem i x) (GradedCompletion.component_mem j y)) (not_lt.1 hij)]

/-- The value of one is one. -/
theorem seriesValue_one (hN : 0 < N) : seriesValue N 1 = 1 := by
  rw [seriesValue_apply, Finset.sum_eq_single 0 (fun d _ hd => by
    rw [GradedCompletion.component_one, if_neg hd, map_zero])
    (fun h => absurd (by simpa using hN) h)]
  simp

/-- The values at short words read off the coefficients of a series. -/
theorem wordValue_seriesValue {u : List (Fin 2)} (hu : u.length < N)
    (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordValue N u (seriesValue N x) = _root_.KZ.wordCoeff (FreeMonoid.ofList u) x := by
  rw [seriesValue_apply, map_sum, Finset.sum_congr rfl fun d _ => wordValue_polyValue N hu _,
    Finset.sum_eq_single u.length (fun d _ hd =>
      FreeAlgebra.repr_eq_zero_of_mem_gradedPart (GradedCompletion.component_mem d x)
        (w := FreeMonoid.ofList u) hd.symm) (fun h => absurd (Finset.mem_range.2 hu) h)]
  rfl

/-- The value of a letter is its operator. -/
theorem seriesValue_gen (i : Fin 2) (hN : 1 < N) :
    seriesValue N (_root_.KZ.gen i) = letterOperator N i := by
  rw [seriesValue_apply, Finset.sum_eq_single 1 (fun d _ hd => by
      rw [_root_.KZ.gen, GradedCompletion.component_ofHomogeneous, if_neg hd, map_zero])
    (fun h => absurd (Finset.mem_range.2 hN) h)]
  rw [_root_.KZ.gen, GradedCompletion.component_ofHomogeneous, if_pos rfl, polyValue,
    FreeAlgebra.lift_ι_apply]
  fin_cases i <;> rfl

/-- The value of the exponential of a multiple of a letter. -/
theorem seriesValue_exp (i : Fin 2) (c : ℂ) :
    seriesValue N (GradedCompletion.exp (c • _root_.KZ.gen i)) =
      NormedSpace.exp (c • letterOperator N i) := by
  rw [(isNilpotentSpace_lengthRaising N).exp_smul_eq_sum (letterOperator_mem N i) c,
    Finset.sum_range_succ, (isNilpotentSpace_lengthRaising N).pow_eq_zero (letterOperator_mem N i)
      le_rfl, smul_zero, add_zero, seriesValue_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [_root_.KZ.gen, ← map_smul, GradedCompletion.component_exp_ofHomogeneous_one]
  simp only [Submodule.coe_smul, map_smul, map_pow, polyValue, FreeAlgebra.lift_ι_apply]
  rw [smul_pow, smul_smul]
  congr 1
  · simp
  · fin_cases i <;> rfl

/-- A solution of the reduced equation on the lens, at the operators on short words. -/
theorem hasDerivAt_seriesValue {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hG : _root_.KZ.IsSolution G) (hN : 1 < N)
    {z : ℂ} (hz : z ∈ _root_.KZ.lens) :
    HasDerivAt (fun w => seriesValue N (G w))
      ((z⁻¹ • letterOperator N 0 + (z - 1)⁻¹ • letterOperator N 1) * seriesValue N (G z)) z := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (w : ShortWord N) _ =>
    (hG z hz (FreeMonoid.ofList w.1)).smul_const
      (w.1.map ![letterOperator N 0, letterOperator N 1]).prod
  simp only [← seriesValue_eq_sum] at h
  refine h.congr_deriv ?_
  rw [seriesValue_mul, map_add, map_smul, map_smul, seriesValue_gen N 0 hN,
    seriesValue_gen N 1 hN]

/-- A function analytic at zero with value one there is one up to a multiple of the variable. -/
theorem isBigO_seriesValue_sub_one {f : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hf : _root_.KZ.IsAnalyticNearZero f)
    (h0 : f 0 = 1) (hN : 0 < N) :
    (fun t : ℝ => seriesValue N (f t) - 1) =O[𝓝[>] 0] fun t : ℝ => t := by
  obtain ⟨r, hr, hf⟩ := hf
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (w : ShortWord N) _ =>
    (hf (FreeMonoid.ofList w.1) 0 (Metric.mem_ball_self hr)).differentiableAt.hasDerivAt.smul_const
      (w.1.map ![letterOperator N 0, letterOperator N 1]).prod
  simp only [← seriesValue_eq_sum] at h
  have h' := (h.scomp_of_eq (0 : ℝ) (hasDerivAt_id (0 : ℝ)).ofReal_comp rfl).isBigO_sub
  simp only [Function.comp_def, id_eq, Complex.ofReal_zero, h0, seriesValue_one N hN,
    sub_zero] at h'
  exact h'.mono nhdsWithin_le_nhds

/-- The value of a solution `f(t) t ^ A` near zero is asymptotic to the power of the operator. -/
theorem tendsto_logExp_mul (i : Fin 2)
    {f : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hf : _root_.KZ.IsAnalyticNearZero f)
    (h0 : f 0 = 1) (hN : 0 < N) :
    Tendsto (fun t : ℝ => logExp (-letterOperator N i) t *
        seriesValue N (f t * GradedCompletion.exp (Complex.log t • _root_.KZ.gen i)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨K, hK0, hK⟩ :=
    (isNilpotentSpace_lengthRaising N).exists_norm_logConj_le (letterOperator_mem N i)
  obtain ⟨M, hM⟩ := (isBigO_seriesValue_sub_one N hf h0 hN).bound
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun t : ℝ => K * M * √t)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
  · filter_upwards [hM, Ioo_mem_nhdsGT one_pos] with t ht ht'
    refine le_trans (le_of_eq ?_) ((hK t ht'.1 ht'.2.le (seriesValue N (f t) - 1)).trans ?_)
    · rw [mul_sub, sub_mul, mul_one, Canon.NilpotentODE.exp_neg_smul_mul, seriesValue_mul,
        seriesValue_exp, ← Complex.ofReal_log ht'.1.le, Canon.NilpotentODE.logExp_neg_eq,
        ← mul_assoc]
    · rw [Real.norm_of_nonneg ht'.1.le] at ht
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hK0)
        (Real.rpow_nonneg ht'.1.le _)).trans (le_of_eq ?_)
      rw [mul_assoc, mul_assoc, mul_assoc, Real.sqrt_eq_rpow]
      nth_rewrite 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht'.1]
      norm_num
  · have : Tendsto (fun t : ℝ => K * M * √t) (𝓝 0) (𝓝 (K * M * √0)) :=
      (Real.continuous_sqrt.const_mul _).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

/-- The solution normalised at zero is the tangential solution at zero on short words. -/
theorem eqOn_seriesValue_atZero {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hG : _root_.KZ.IsSolutionAtZero G)
    (hN : 1 < N) :
    EqOn (fun t : ℝ => seriesValue N (G t))
      (kzBase (letterOperator N 0) (letterOperator N 1)) (Ioo 0 1) := by
  obtain ⟨hsol, f, hf, h0, hGf⟩ := hG
  refine IsTangentialSolution.eqOn (isNilpotentSpace_lengthRaising N) (letterOperator_mem N 0)
    (fun t _ => Canon.NilpotentODE.kzRegular_mem (letterOperator_mem N 1) t) ⟨fun t ht => ?_, ?_⟩
    (Canon.NilpotentODE.isTangentialSolution_kzBase (isNilpotentSpace_lengthRaising N)
      (letterOperator_mem N 0) (letterOperator_mem N 1))
  · have h := (hasDerivAt_seriesValue N hsol hN
      (KZAssociator.ofReal_mem_lens ht.1 ht.2)).scomp t (hasDerivAt_id t).ofReal_comp
    simpa [Function.comp_def, poleCoeff, kzRegular] using h
  · refine (tendsto_logExp_mul N 0 hf h0 (by omega)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [hGf t (KZAssociator.ofReal_mem_lens ht.1 ht.2)]

/-- The solution normalised at one is, read backwards, the tangential solution at zero of the
exchanged operators. -/
theorem eqOn_seriesValue_atOne {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hG : _root_.KZ.IsSolutionAtOne G) (hN : 1 < N) :
    EqOn (fun t : ℝ => seriesValue N (G (1 - t)))
      (kzBase (letterOperator N 1) (letterOperator N 0)) (Ioo 0 1) := by
  obtain ⟨hsol, g, hg, h0, hGg⟩ := hG
  refine IsTangentialSolution.eqOn (isNilpotentSpace_lengthRaising N) (letterOperator_mem N 1)
    (fun t _ => Canon.NilpotentODE.kzRegular_mem (letterOperator_mem N 0) t) ⟨fun t ht => ?_, ?_⟩
    (Canon.NilpotentODE.isTangentialSolution_kzBase (isNilpotentSpace_lengthRaising N)
      (letterOperator_mem N 1) (letterOperator_mem N 0))
  · have hmem : (1 : ℂ) - (t : ℂ) ∈ _root_.KZ.lens :=
      KZAssociator.one_sub_mem_lens (KZAssociator.ofReal_mem_lens ht.1 ht.2)
    have h := (hasDerivAt_seriesValue N hsol hN hmem).scomp t
      ((hasDerivAt_id t).ofReal_comp.const_sub 1)
    refine h.congr_deriv ?_
    have e₁ : ((1 : ℂ) - t - 1)⁻¹ = -(t : ℂ)⁻¹ := by rw [← inv_neg]; ring_nf
    have e₂ : ((t : ℂ) - 1)⁻¹ = -(1 - (t : ℂ))⁻¹ := by rw [← inv_neg, neg_sub]
    simp only [poleCoeff, kzRegular, Complex.ofReal_one, e₁, e₂, smul_mul_assoc, add_mul]
    module
  · refine (tendsto_logExp_mul N 1 hg h0 (by omega)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [hGg _ (KZAssociator.one_sub_mem_lens (KZAssociator.ofReal_mem_lens ht.1 ht.2)),
      sub_sub_cancel]

/-- The value of the associator on short words is the associator of the two operators. -/
theorem seriesValue_phi (hN : 1 < N) :
    seriesValue N _root_.KZ.phi =
      Canon.NilpotentODE.phi (letterOperator N 0) (letterOperator N 1) := by
  obtain ⟨h₀, -⟩ := _root_.KZ.exists_isSolutionAtZero.choose_spec
  obtain ⟨h₁, hu, -⟩ := _root_.KZ.exists_isSolutionAtOne.choose_spec
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have e₀ := eqOn_seriesValue_atZero N h₀ hN hm
  have e₁ := eqOn_seriesValue_atOne N h₁ hN hm
  simp only [show ((1 / 2 : ℝ) : ℂ) = 2⁻¹ by norm_num,
    show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num] at e₀ e₁
  rw [_root_.KZ.phi, seriesValue_mul, Canon.NilpotentODE.phi, ← e₀, ← e₁]
  congr 1
  have hm' := hu 2⁻¹ KZAssociator.half_mem_lens
  refine (left_inv_eq_right_inv ?_ (Ring.mul_inverse_cancel _ ?_))
  · rw [← seriesValue_mul, Ring.inverse_mul_cancel _ hm', seriesValue_one N (by omega)]
  · refine ⟨⟨_, seriesValue N (Ring.inverse (_root_.KZ.exists_isSolutionAtOne.choose 2⁻¹)), ?_, ?_⟩,
      rfl⟩
    · rw [← seriesValue_mul, Ring.mul_inverse_cancel _ hm', seriesValue_one N (by omega)]
    · rw [← seriesValue_mul, Ring.inverse_mul_cancel _ hm', seriesValue_one N (by omega)]

/-- **The coefficients of the associator.** -/
theorem wordCoeff_phi (w : FreeMonoid (Fin 2)) :
    _root_.KZ.wordCoeff w _root_.KZ.phi = Canon.FiniteType.KZ.coeff w.toList := by
  have hw : w.toList.length < w.toList.length + 2 := by omega
  have h := wordValue_seriesValue (w.toList.length + 2) hw _root_.KZ.phi
  rw [seriesValue_phi _ (by omega), Canon.FiniteType.KZ.wordValue_phi hw,
    Canon.FiniteType.KZ.phiCoeff_eq_coeff, FreeMonoid.ofList_toList] at h
  exact h.symm

/-- The part of degree `n` of a value of the associator. -/
theorem coeff_eval_phi {S : Type*} [Ring S] [Algebra ℂ S] (a b : S) (n : ℕ) :
    PowerSeries.coeff n (Associator.eval _root_.KZ.phi a b) =
      ∑ f : Fin n → Fin 2,
        Canon.FiniteType.KZ.coeff (List.ofFn f) • (List.ofFn fun i => ![a, b] (f i)).prod := by
  classical
  rw [Associator.eval, PowerSeries.coeff_map]
  have hx := GradedCompletion.component_mem n _root_.KZ.phi
  have h := (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).linearCombination_repr
    (GradedCompletion.component _ n _root_.KZ.phi)
  rw [← GradedCompletion.component_apply, ← h, Finsupp.linearCombination_apply, map_finsuppSum,
    Finsupp.sum_of_support_subset _ (s := Finset.univ.image fun f : Fin n → Fin 2 =>
      FreeMonoid.ofList (List.ofFn f)) ?_ _ (by simp),
    Finset.sum_image fun f _ g _ e => List.ofFn_injective (FreeMonoid.ofList.injective e)]
  · refine Finset.sum_congr rfl fun f _ => ?_
    have hc : (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
        (GradedCompletion.component _ n _root_.KZ.phi) (FreeMonoid.ofList (List.ofFn f)) =
        Canon.FiniteType.KZ.coeff (List.ofFn f) := by
      have := wordCoeff_phi (FreeMonoid.ofList (List.ofFn f))
      rw [_root_.KZ.wordCoeff] at this
      simpa [FreeMonoid.length] using this
    rw [hc]
    simp [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod,
      List.map_ofFn, Function.comp_def]
  · intro w hw
    have := (FreeAlgebra.mem_gradedPart_iff ℂ (Fin 2)).1 hx w (Finsupp.mem_support_iff.1 hw)
    obtain rfl : w.toList.length = n := this
    exact Finset.mem_image.2 ⟨w.toList.get, Finset.mem_univ _, by simp [List.ofFn_get]⟩

end Bridge.KZ
