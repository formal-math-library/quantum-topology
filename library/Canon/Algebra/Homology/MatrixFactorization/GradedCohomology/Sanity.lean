import Canon.Algebra.Homology.MatrixFactorization.GradedCohomology
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

universe u

section CompanionRows

open KhovanovRozansky Polynomial

namespace TwoPeriodicComplex

variable {K : Type u} [CommRing K] {C : TwoPeriodicComplex.{u} K}

/-- With both differentials zero, `H⁰(C) ≅ C⁰`. -/
noncomputable def cohomologyZeroEquivOfZero (h₀ : C.d₀ = 0) (h₁ : C.d₁ = 0) :
    C.cohomologyZero ≃ₗ[K] C.X₀ :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [h₁, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofTop _ (by rw [h₀, LinearMap.ker_zero]))

/-- With both differentials zero, `H¹(C) ≅ C¹`. -/
noncomputable def cohomologyOneEquivOfZero (h₀ : C.d₀ = 0) (h₁ : C.d₁ = 0) :
    C.cohomologyOne ≃ₗ[K] C.X₁ :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [h₀, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofTop _ (by rw [h₁, LinearMap.ker_zero]))

end TwoPeriodicComplex

section QuasiHomogeneous

open MvPowerSeries

namespace GradedCohomologySanity

/-- The variable of `ℚ⟦x⟧` lies in the maximal ideal `m`. -/
theorem X_mem_maximalIdeal : (X () : MvPowerSeries Unit ℚ) ∈ IsLocalRing.maximalIdeal _ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_X]
  exact not_isUnit_zero

/-- In `ℚ⟦x⟧`, `m ⊆ (x)`. -/
theorem maximalIdeal_le_span_X :
    IsLocalRing.maximalIdeal (MvPowerSeries Unit ℚ) ≤ Ideal.span {X ()} := by
  intro f hf
  rw [Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff]
  intro m hm
  have hm0 : m = 0 := Finsupp.ext fun u => by cases u; exact hm
  rw [hm0, coeff_zero_eq_constantCoeff_apply]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not] at hf
  exact hf

/-- In `ℚ⟦x⟧`, `x ∉ (x²)`. -/
theorem X_notMem_span_X_sq : (X () : MvPowerSeries Unit ℚ) ∉ Ideal.span {X () ^ 2} := by
  classical
  rw [Ideal.mem_span_singleton, MvPowerSeries.X_pow_dvd_iff]
  intro h
  have := h (Finsupp.single () 1) (by rw [Finsupp.single_apply, if_pos rfl]; exact one_lt_two)
  rw [MvPowerSeries.coeff_X, if_pos rfl] at this
  exact one_ne_zero this

/-- `ℚ⟦x⟧ / I` is finite-dimensional when `x ∈ I`. -/
theorem finite_quotient_of_X_mem {I : Ideal (MvPowerSeries Unit ℚ)} (h : X () ∈ I) :
    Module.Finite ℚ (MvPowerSeries Unit ℚ ⧸ I) := by
  refine Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ ℚ I).toLinearMap ∘ₗ Algebra.linearMap ℚ (MvPowerSeries Unit ℚ)) ?_
  intro q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨constantCoeff f, ?_⟩
  change Ideal.Quotient.mk I (algebraMap ℚ _ (constantCoeff f)) = Ideal.Quotient.mk I f
  rw [Ideal.Quotient.eq, ← neg_sub, ← c_eq_algebraMap]
  refine I.neg_mem ((Ideal.span_singleton_le_iff_mem I).mpr h
    (GradedCohomologySanity.maximalIdeal_le_span_X ?_))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, map_sub,
    constantCoeff_C, sub_self]
  exact not_isUnit_zero

end GradedCohomologySanity

/-- The standing potential `x²` (`n = 1`) in one variable is quasi-homogeneous (weight `1`,
degree `2`, no change of variables; its Jacobian algebra is `ℚ⟦x⟧ / (2x) ≅ ℚ`). -/
theorem isQuasiHomogeneous_X_sq : IsQuasiHomogeneous (X () ^ 2 : MvPowerSeries Unit ℚ) := by
  refine ⟨⟨Ideal.pow_mem_pow GradedCohomologySanity.X_mem_maximalIdeal 2,
    GradedCohomologySanity.finite_quotient_of_X_mem ?_⟩, AlgEquiv.refl, fun _ => 1, 2,
    MvPolynomial.X () ^ 2, ?_, ?_⟩
  · have hd : pderiv ℚ () (X () ^ 2 : MvPowerSeries Unit ℚ) = MvPowerSeries.C 2 * X () := by
      rw [pderiv_pow, pderiv_X_self, mul_one, pow_one, map_ofNat MvPowerSeries.C 2, Nat.cast_ofNat]
    have hX : (X () : MvPowerSeries Unit ℚ) =
        MvPowerSeries.C (2⁻¹ : ℚ) * pderiv ℚ () (X () ^ 2 : MvPowerSeries Unit ℚ) := by
      rw [hd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    have hmem : MvPowerSeries.C (2⁻¹ : ℚ) * pderiv ℚ () (X () ^ 2 : MvPowerSeries Unit ℚ) ∈
        jacobianIdeal (X () ^ 2 : MvPowerSeries Unit ℚ) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩)
    rwa [← hX] at hmem
  · exact (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Unit => ((1 : ℕ+) : ℕ)) ()).pow 2
  · rw [MvPolynomial.coe_pow, MvPolynomial.coe_X]
    rfl

/-- Non-instance: the linear series `x` in one variable is not a quasi-homogeneous potential,
although `x` is weighted homogeneous of degree `1` for the weight `1`: `x` lies in `m` but not in
`m²`, so it is not a potential. -/
theorem not_isQuasiHomogeneous_X : ¬ IsQuasiHomogeneous (X () : MvPowerSeries Unit ℚ) :=
  fun h => by
    have hle : IsLocalRing.maximalIdeal (MvPowerSeries Unit ℚ) ^ 2 ≤ Ideal.span {X () ^ 2} := by
      rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono GradedCohomologySanity.maximalIdeal_le_span_X 2
    exact GradedCohomologySanity.X_notMem_span_X_sq (hle h.1.1)

/-- Characterisation: a polynomial potential that is weighted homogeneous of positive degree for
positive weights is quasi-homogeneous, with no change of variables. -/
theorem isQuasiHomogeneous_of_isWeightedHomogeneous {σ K : Type*} [Field K] [Finite σ]
    (p : MvPolynomial σ K) (wt : σ → ℕ+) (d : ℕ+)
    (hp : p.IsWeightedHomogeneous (fun i => (wt i : ℕ)) (d : ℕ))
    (hw : IsPotential (p : MvPowerSeries σ K)) : IsQuasiHomogeneous (p : MvPowerSeries σ K) :=
  ⟨hw, AlgEquiv.refl, wt, d, p, hp, rfl⟩

/-- Non-instance: the unit `1` is not quasi-homogeneous, in any finite number of variables (a
weighted homogeneous polynomial of positive degree has zero constant term). -/
theorem not_isQuasiHomogeneous_one {σ : Type*} [Finite σ] :
    ¬ IsQuasiHomogeneous (1 : MvPowerSeries σ ℚ) := by
  classical
  rintro ⟨-, φ, wt, d, p, hp, h⟩
  rw [map_one] at h
  have h0 := hp.coeff_eq_zero 0 (by rw [map_zero]; exact (PNat.ne_zero d).symm)
  have h1 := congrArg (MvPowerSeries.coeff 0) h
  rw [MvPolynomial.coeff_coe, h0, MvPowerSeries.coeff_one, if_pos rfl] at h1
  exact one_ne_zero h1

end QuasiHomogeneous

/-- `ε(X^{n-1}) = ζ` (for `n ≥ 1`). -/
theorem traceMap_X_pow_pred (K : Type u) [CommRing K] [Nontrivial K] {n : ℕ} (hn : 1 ≤ n)
    (ζ : Kˣ) : traceMap K n ζ (Ideal.Quotient.mk _ (X ^ (n - 1))) = ζ := by
  show (ζ : K) * (X ^ (n - 1) %ₘ X ^ n).coeff (n - 1) = ζ
  rw [(modByMonic_eq_self_iff (monic_X_pow n)).2 (by
    rw [degree_X_pow, degree_X_pow]; exact_mod_cast (by omega : n - 1 < n)),
    coeff_X_pow_self, mul_one]

/-- `ε(1) = 0` when `n ≥ 2` (the trace does not read the constant term). -/
theorem traceMap_one (K : Type u) [CommRing K] [Nontrivial K] {n : ℕ} (hn : 2 ≤ n) (ζ : Kˣ) :
    traceMap K n ζ (Ideal.Quotient.mk _ 1) = 0 := by
  show (ζ : K) * ((1 : K[X]) %ₘ X ^ n).coeff (n - 1) = 0
  rw [(modByMonic_eq_self_iff (monic_X_pow n)).2 (by
    rw [degree_one, degree_X_pow]; exact_mod_cast (by omega : 0 < n)),
    coeff_one, if_neg (by omega), mul_zero]

/-- `ε(Xⁱ) = 0` for every `i < n` other than `n - 1`. -/
theorem traceMap_X_pow_of_ne (K : Type u) [CommRing K] [Nontrivial K] {n i : ℕ} (hi : i < n)
    (hne : i ≠ n - 1) (ζ : Kˣ) : traceMap K n ζ (Ideal.Quotient.mk _ (X ^ i)) = 0 := by
  show (ζ : K) * (X ^ i %ₘ X ^ n).coeff (n - 1) = 0
  rw [(modByMonic_eq_self_iff (monic_X_pow n)).2 (by
    rw [degree_X_pow, degree_X_pow]; exact_mod_cast hi),
    coeff_X_pow, if_neg (fun h => hne h.symm), mul_zero]

/-- The trace of the class of a polynomial of degree below `n` is `ζ` times its coefficient of
`X^(n-1)`. -/
theorem traceMap_mk_of_degree_lt (K : Type u) [CommRing K] [Nontrivial K] (n : ℕ) (ζ : Kˣ)
    (p : K[X]) (hp : p.degree < n) :
    traceMap K n ζ (Ideal.Quotient.mk _ p) = ζ * p.coeff (n - 1) := by
  show (ζ : K) * (p %ₘ X ^ n).coeff (n - 1) = ζ * p.coeff (n - 1)
  rw [(modByMonic_eq_self_iff (monic_X_pow n)).2 (by rw [degree_X_pow]; exact hp)]

/-- A value over `ℚ`: for `n = 3` and `ζ = 5`, `ε(2 + 3X + 7X²) = 5 · 7 = 35`. -/
theorem traceMap_rat_three :
    traceMap ℚ 3 (Units.mk0 5 (by norm_num))
      (Ideal.Quotient.mk _ (C 2 + C 3 * X + C 7 * X ^ 2)) = 35 := by
  have hc : (C 2 + C 3 * X + C 7 * X ^ 2 : ℚ[X]).coeff (3 - 1) = 7 := by
    simp
  rw [traceMap_mk_of_degree_lt, hc]
  · rw [Units.val_mk0]; norm_num
  · have h := degree_quadratic_le (a := (7 : ℚ)) (b := 3) (c := 2)
    have h' : (C 2 + C 3 * X + C 7 * X ^ 2 : ℚ[X]) = C 7 * X ^ 2 + C 3 * X + C 2 := by ring
    rw [h']
    exact lt_of_le_of_lt h (by norm_num)

/-- The trace is determined by its values on the monomials `1, X, …, X^(n-1)`: a linear map that
sends `X^(n-1)` to `ζ` and the lower powers to `0` is the trace. -/
theorem traceMap_unique (K : Type u) [CommRing K] [Nontrivial K] {n : ℕ} (hn : 1 ≤ n) (ζ : Kˣ)
    (f : (K[X] ⧸ Ideal.span {(X ^ n : K[X])}) →ₗ[K] K)
    (htop : f (Ideal.Quotient.mk _ (X ^ (n - 1))) = ζ)
    (hlow : ∀ i, i + 2 ≤ n → f (Ideal.Quotient.mk _ (X ^ i)) = 0) :
    f = traceMap K n ζ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmod : Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) p =
      Ideal.Quotient.mk _ (p %ₘ X ^ n) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨p /ₘ X ^ n, by
      have h := modByMonic_add_div p (X ^ n)
      rw [sub_eq_iff_eq_add, add_comm]
      exact h.symm⟩
  rw [hmod]
  have hdeg : (p %ₘ X ^ n).degree < n := by
    have h := degree_modByMonic_lt p (monic_X_pow (R := K) n)
    rwa [degree_X_pow] at h
  have hnat : (p %ₘ X ^ n).natDegree < n := by
    by_cases h0 : p %ₘ X ^ n = 0
    · rw [h0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).2 hdeg
  rw [traceMap_mk_of_degree_lt K n ζ _ hdeg]
  generalize p %ₘ X ^ n = r at hnat
  have hmk : ∀ (a : K) (i : ℕ), Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) (monomial i a) =
      a • Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) (X ^ i) := by
    intro a i
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    exact map_smul (Ideal.Quotient.mkₐ K (Ideal.span {(X ^ n : K[X])})) a (X ^ i)
  conv_lhs => rw [as_sum_range' r n hnat]
  rw [map_sum, map_sum, Finset.sum_eq_single (n - 1)]
  · rw [hmk, map_smul, htop, smul_eq_mul, mul_comm]
  · intro i hi hne
    rw [hmk, map_smul, hlow i (by have := Finset.mem_range.1 hi; omega), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

namespace GradedMatrixFactorization

/-- The trivial grading of `ℚ`, everything in degree `0`. -/
def trivialGrading : ℤ → Submodule ℚ ℚ := fun j => if j = 0 then ⊤ else ⊥

/-- `ℚ --0--> ℚ --0--> ℚ`, a graded factorization of `0` (`δ = 1`) with `M⁰` generated in
degree `0` and `M¹` in degree `5`. -/
noncomputable def example05 : GradedMatrixFactorization.{0} trivialGrading 1 (0 : ℚ) where
  X₀ := ModuleCat.of ℚ ℚ
  X₁ := ModuleCat.of ℚ ℚ
  d₀ := 0
  d₁ := 0
  d₁_comp_d₀ := by rw [LinearMap.zero_comp, zero_smul]
  d₀_comp_d₁ := by rw [LinearMap.zero_comp, zero_smul]
  ι₀ := PUnit
  ι₁ := PUnit
  basis₀ := Module.Basis.singleton PUnit ℚ
  basis₁ := Module.Basis.singleton PUnit ℚ
  deg₀ := fun _ => 0
  deg₁ := fun _ => 5
  d₀_isHomogeneous := fun _ _ _ _ => by
    simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _
  d₁_isHomogeneous := fun _ _ _ _ => by
    simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _

/-- The reduced differential `d₀` of `example05` vanishes. -/
lemma example05_d₀ : (example05.reduction (RingHom.id ℚ) (map_zero _)).d₀ = 0 :=
  LinearMap.baseChange_zero

/-- The reduced differential `d₁` of `example05` vanishes. -/
lemma example05_d₁ : (example05.reduction (RingHom.id ℚ) (map_zero _)).d₁ = 0 :=
  LinearMap.baseChange_zero

/-- Each reduced module of `example05` is one-dimensional. -/
lemma example05_finrank_X₀ :
    Module.finrank ℚ (example05.reduction (RingHom.id ℚ) (map_zero _)).X₀ = 1 := by
  let _ := (RingHom.id ℚ).toAlgebra
  exact (Module.finrank_eq_card_basis
    (Algebra.TensorProduct.basis ℚ (Module.Basis.singleton PUnit.{1} ℚ))).trans
    Fintype.card_punit

/-- Each reduced module of `example05` is one-dimensional. -/
lemma example05_finrank_X₁ :
    Module.finrank ℚ (example05.reduction (RingHom.id ℚ) (map_zero _)).X₁ = 1 := by
  let _ := (RingHom.id ℚ).toAlgebra
  exact (Module.finrank_eq_card_basis
    (Algebra.TensorProduct.basis ℚ (Module.Basis.singleton PUnit.{1} ℚ))).trans
    Fintype.card_punit

/-- `dim H^{0,j}` of `example05` is `1` in degree `j = 0` and `0` elsewhere. -/
theorem finrank_gradedCohomologyZero_example05 (j : ℤ) :
    Module.finrank ℚ (example05.gradedCohomologyZero (RingHom.id ℚ) (map_zero _) j) =
      if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj
    have htop : example05.gradedCohomologyZero (RingHom.id ℚ) (map_zero _) 0 = ⊤ := by
      rw [eq_top_iff]
      rintro q -
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      refine Submodule.mem_map_of_mem ?_
      rw [Submodule.mem_comap]
      let _ := (RingHom.id ℚ).toAlgebra
      simp only [reductionPieceZero]
      refine Submodule.span_mono ?_ ((Algebra.TensorProduct.basis ℚ example05.basis₀).mem_span _)
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k, rfl⟩, rfl⟩
    rw [htop, finrank_top,
      (TwoPeriodicComplex.cohomologyZeroEquivOfZero example05_d₀ example05_d₁).finrank_eq,
      example05_finrank_X₀]
  · have hpiece : example05.reductionPieceZero (RingHom.id ℚ) (map_zero _) j = ⊥ := by
      simp only [reductionPieceZero]
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      exact (hj k.2.symm).elim
    rw [gradedCohomologyZero, hpiece, Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot,
      finrank_bot]

/-- `dim H^{1,j}` of `example05` is `1` in degree `j = 5` and `0` elsewhere. -/
theorem finrank_gradedCohomologyOne_example05 (j : ℤ) :
    Module.finrank ℚ (example05.gradedCohomologyOne (RingHom.id ℚ) (map_zero _) j) =
      if j = 5 then 1 else 0 := by
  split_ifs with hj
  · subst hj
    have htop : example05.gradedCohomologyOne (RingHom.id ℚ) (map_zero _) 5 = ⊤ := by
      rw [eq_top_iff]
      rintro q -
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      refine Submodule.mem_map_of_mem ?_
      rw [Submodule.mem_comap]
      let _ := (RingHom.id ℚ).toAlgebra
      simp only [reductionPieceOne]
      refine Submodule.span_mono ?_ ((Algebra.TensorProduct.basis ℚ example05.basis₁).mem_span _)
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k, rfl⟩, rfl⟩
    rw [htop, finrank_top,
      (TwoPeriodicComplex.cohomologyOneEquivOfZero example05_d₀ example05_d₁).finrank_eq,
      example05_finrank_X₁]
  · have hpiece : example05.reductionPieceOne (RingHom.id ℚ) (map_zero _) j = ⊥ := by
      simp only [reductionPieceOne]
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      exact (hj k.2.symm).elim
    rw [gradedCohomologyOne, hpiece, Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot,
      finrank_bot]

/-- `gdim example05 = 1 + s q⁵`. -/
theorem gradedDim_example05 :
    example05.gradedDim (RingHom.id ℚ) (map_zero _) =
      1 + LaurentPolynomial.C paritySign * LaurentPolynomial.T 5 := by
  rw [gradedDim]
  simp only [finrank_gradedCohomologyZero_example05, finrank_gradedCohomologyOne_example05]
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 5}) ?_]
  · rw [Finset.sum_pair (by norm_num)]
    simp
  · intro j hj
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    exact hj (by simp [h.1, h.2])

/-- `gdim example05 = 1 + s q⁵` along `ε = id`, which is onto and kills the nonzero
degrees of the trivial grading. -/
theorem gdim_example05 :
    example05.gdim (RingHom.id ℚ) (map_zero _)
      (fun j hj a ha => by
        simp only [trivialGrading, if_neg hj, Submodule.mem_bot] at ha
        exact ha)
      (fun a => ⟨a, rfl⟩) =
      1 + LaurentPolynomial.C paritySign * LaurentPolynomial.T 5 :=
  gradedDim_example05

/-- `dim example05 = 2` (the dimension, `s = 1`, not the Euler characteristic `0`). -/
theorem dim_example05 :
    example05.dim (RingHom.id ℚ) (map_zero _)
      (fun j hj a ha => by
        simp only [trivialGrading, if_neg hj, Submodule.mem_bot] at ha
        exact ha)
      (fun a => ⟨a, rfl⟩) = 2 := by
  unfold dim
  rw [gdim_example05, map_add, map_one, map_mul, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, mul_one, paritySign, parityEval,
    Ideal.Quotient.lift_mk, coe_evalRingHom, eval_X]
  rfl

end GradedMatrixFactorization

namespace GradedCohomologySanity

open MvPolynomial
open scoped TensorProduct

/-- Base change of multiplication by `a` along `ε` is multiplication by `ε a`. -/
theorem baseChange_mulLeft_apply {R K : Type} [CommRing R] [CommRing K] (ε : R →+* K) (a : R)
    (x : letI := ε.toAlgebra; K ⊗[R] R) :
    letI := ε.toAlgebra; (LinearMap.mulLeft R a).baseChange K x = ε a • x := by
  let _ := ε.toAlgebra
  rw [show LinearMap.mulLeft R a = a • LinearMap.id from LinearMap.ext fun _ => rfl,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply]
  exact (algebraMap_smul K a x).symm

section Zero

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}
  {K : Type} [Field K] (ε : R →+* K) (hw : ε w = 0) (M : GradedMatrixFactorization.{0} 𝒜 δ w)

/-- With one basis vector of `M⁰`, of degree `0`, and zero reduced differentials,
`dim H^{0,j} = 1` for `j = 0` and `0` otherwise. -/
theorem finrank_gradedCohomologyZero_of_zero [Unique M.ι₀] (h : ∀ k, M.deg₀ k = 0)
    (hd₀ : (M.reduction ε hw).d₀ = 0) (hd₁ : (M.reduction ε hw).d₁ = 0) (j : ℤ) :
    Module.finrank K (M.gradedCohomologyZero ε hw j) = if j = 0 then 1 else 0 := by
  let _ := ε.toAlgebra
  split_ifs with hj
  · subst hj
    have htop : M.gradedCohomologyZero ε hw 0 = ⊤ := by
      have ht : M.reductionPieceZero ε hw 0 = ⊤ := by
        unfold GradedMatrixFactorization.reductionPieceZero
        change Submodule.span K (Set.range fun k : {k // M.deg₀ k = 0} =>
          (Algebra.TensorProduct.basis K M.basis₀ (k : M.ι₀) : K ⊗[R] M.X₀)) = ⊤
        rw [eq_top_iff, ← (Algebra.TensorProduct.basis K M.basis₀).span_eq]
        apply Submodule.span_mono
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨k, h k⟩, rfl⟩
      unfold GradedMatrixFactorization.gradedCohomologyZero
      rw [ht, Submodule.comap_top, Submodule.map_top, Submodule.range_mkQ]
    rw [htop, finrank_top, (TwoPeriodicComplex.cohomologyZeroEquivOfZero hd₀ hd₁).finrank_eq]
    exact (Module.finrank_eq_card_basis (Algebra.TensorProduct.basis K M.basis₀)).trans
      Fintype.card_unique
  · have hpiece : M.reductionPieceZero ε hw j = ⊥ := by
      unfold GradedMatrixFactorization.reductionPieceZero
      rw [Submodule.span_eq_bot]
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      exact absurd (hk.symm.trans (h k)) hj
    rw [GradedMatrixFactorization.gradedCohomologyZero, hpiece, Submodule.comap_bot,
      Submodule.ker_subtype, Submodule.map_bot, finrank_bot]

/-- With one basis vector of `M¹`, of degree `0`, and zero reduced differentials,
`dim H^{1,j} = 1` for `j = 0` and `0` otherwise. -/
theorem finrank_gradedCohomologyOne_of_zero [Unique M.ι₁] (h : ∀ k, M.deg₁ k = 0)
    (hd₀ : (M.reduction ε hw).d₀ = 0) (hd₁ : (M.reduction ε hw).d₁ = 0) (j : ℤ) :
    Module.finrank K (M.gradedCohomologyOne ε hw j) = if j = 0 then 1 else 0 := by
  let _ := ε.toAlgebra
  split_ifs with hj
  · subst hj
    have htop : M.gradedCohomologyOne ε hw 0 = ⊤ := by
      have ht : M.reductionPieceOne ε hw 0 = ⊤ := by
        unfold GradedMatrixFactorization.reductionPieceOne
        change Submodule.span K (Set.range fun k : {k // M.deg₁ k = 0} =>
          (Algebra.TensorProduct.basis K M.basis₁ (k : M.ι₁) : K ⊗[R] M.X₁)) = ⊤
        rw [eq_top_iff, ← (Algebra.TensorProduct.basis K M.basis₁).span_eq]
        apply Submodule.span_mono
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨k, h k⟩, rfl⟩
      unfold GradedMatrixFactorization.gradedCohomologyOne
      rw [ht, Submodule.comap_top, Submodule.map_top, Submodule.range_mkQ]
    rw [htop, finrank_top, (TwoPeriodicComplex.cohomologyOneEquivOfZero hd₀ hd₁).finrank_eq]
    exact (Module.finrank_eq_card_basis (Algebra.TensorProduct.basis K M.basis₁)).trans
      Fintype.card_unique
  · have hpiece : M.reductionPieceOne ε hw j = ⊥ := by
      unfold GradedMatrixFactorization.reductionPieceOne
      rw [Submodule.span_eq_bot]
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      exact absurd (hk.symm.trans (h k)) hj
    rw [GradedMatrixFactorization.gradedCohomologyOne, hpiece, Submodule.comap_bot,
      Submodule.ker_subtype, Submodule.map_bot, finrank_bot]

/-- A factorization with one basis vector in each parity, both of degree `0`, and zero
reduced differentials has `dim = 2`. -/
theorem dim_eq_two_of_zero (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) (hs : Function.Surjective ε)
    [i₀ : Unique M.ι₀] [i₁ : Unique M.ι₁] (h₀ : ∀ k, M.deg₀ k = 0) (h₁ : ∀ k, M.deg₁ k = 0)
    (hd₀ : (M.reduction ε hw).d₀ = 0) (hd₁ : (M.reduction ε hw).d₁ = 0) :
    M.dim ε hw hε hs = 2 := by
  unfold GradedMatrixFactorization.dim GradedMatrixFactorization.gdim
    GradedMatrixFactorization.gradedDim
  simp only [GradedCohomologySanity.finrank_gradedCohomologyZero_of_zero ε hw M h₀ hd₀ hd₁,
    GradedCohomologySanity.finrank_gradedCohomologyOne_of_zero ε hw M h₁ hd₀ hd₁]
  rw [finsum_eq_single _ 0 (fun j hj => by
    rw [if_neg hj, Nat.cast_zero, zero_mul, add_zero, zero_mul])]
  rw [if_pos rfl, Nat.cast_one, one_mul, map_mul, map_add, map_one, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T, zpow_zero, Units.val_one, mul_one, paritySign, parityEval,
    Ideal.Quotient.lift_mk, coe_evalRingHom, Polynomial.eval_X]
  rfl

end Zero

end GradedCohomologySanity

/-- Probe: for the Koszul factorization `{x, 0} = (ℚ[x] --x--> ℚ[x] --0--> ℚ[x])` of `0` (`x` of
degree `1`, `δ = 1`), every `ε` onto a field that kills the nonzero degrees sends `x` to `0`, both
reduced differentials vanish, and `dim = 2`. Along `x ↦ 1`, which kills `w = 0` but not `x`, the
reduced `d₀` is invertible and the cohomology is `0`. -/
theorem dim_koszulPair_X_zero (K : Type) [Field K] (ε : MvPolynomial (Fin 1) ℚ →+* K)
    (hw : ε (MvPolynomial.X 0 * 0) = 0) hε hs :
    (GradedMatrixFactorization.koszulPair (δ := 1) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) 0
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0))
      (zero_mem (MvPolynomial.positiveGrading ℚ (fun _ : Fin 1 => 1) 1)) (by norm_num)).dim
      ε hw hε hs = 2 := by
  have hx : ε (MvPolynomial.X 0) = 0 := hε 1 one_ne_zero _
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0))
  refine GradedCohomologySanity.dim_eq_two_of_zero ε hw _ hε hs
    (i₀ := inferInstanceAs (Unique PUnit))
    (i₁ := inferInstanceAs (Unique PUnit)) (fun _ => rfl)
    (fun _ => sub_self 1) (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · exact (GradedCohomologySanity.baseChange_mulLeft_apply ε (MvPolynomial.X 0) x).trans
      (by rw [hx]; exact zero_smul _ _)
  · exact (GradedCohomologySanity.baseChange_mulLeft_apply ε 0 x).trans
      (by rw [map_zero]; exact zero_smul _ _)

/-- The specialisation `s = -1`, `ℤ[s]/(s² - 1) → ℤ`. -/
noncomputable def parityEvalNeg : ParityRing →+* ℤ :=
  Ideal.Quotient.lift _ (evalRingHom (-1)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp

/-- Characterisation: `s² = 1` in `ℤ[s]/(s² - 1)`. -/
theorem paritySign_sq : paritySign ^ 2 = 1 := by
  rw [paritySign, ← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- Non-instance: `s ≠ 1` in `ℤ[s]/(s² - 1)` (it specialises to `-1` at `s = -1`). -/
theorem paritySign_ne_one : paritySign ≠ 1 := fun h => by
  have := congrArg parityEvalNeg h
  rw [paritySign, parityEvalNeg, Ideal.Quotient.lift_mk, map_one, coe_evalRingHom, eval_X] at this
  exact absurd this (by norm_num)

end CompanionRows
