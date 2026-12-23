/-
Delta functions on the line.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Operators
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Order
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.PointSupport
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Delta functions on the line

The differential operators from the densities on an open interval around the origin to a vector
space on which functions act by their value at the origin are the combinations of the derivatives of
the delta function.
-/

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module MulOpposite DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {V : Opens ℝ}

/-- Every open set of the line lies in the domain of the chart at the origin. -/
theorem subset_source (V : Opens ℝ) : (V : Set ℝ) ⊆ (chartAt ℝ (0 : ℝ)).source := by
  rw [chartAt_self_eq]
  exact subset_univ _

/-- The coordinate of the line. -/
def lineCoord (V : Opens ℝ) : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V :=
  chartFunctional 𝓘(ℝ, ℝ) 0 (subset_source V) Complex.ofRealCLM

/-- The derivative of functions on the line. -/
def lineDeriv (V : Opens ℝ) :
    Derivation ℂ (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) :=
  partialDeriv 𝓘(ℝ, ℝ) 0 (subset_source V) 1

/-- The derivative of the coordinate is one. -/
theorem lineDeriv_lineCoord : lineDeriv V (lineCoord V) = 1 :=
  Subtype.ext (funext fun y => by
    rw [lineDeriv, lineCoord, partialDeriv_chartFunctional 𝓘(ℝ, ℝ) (subset_source V),
      tangentCoordChange_self (by rw [extChartAt_source]; exact subset_source V y.2)]
    simp)

/-- The value of a function at the origin. -/
def evalZero (h0 : (0 : ℝ) ∈ V) : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : V => ℂ) ⟨0, h0⟩).comp (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V).val

/-- A function is its value at the origin plus a multiple of the coordinate. -/
theorem exists_eq_add_mul (h0 : (0 : ℝ) ∈ V) (f : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) :
    ∃ g, f = algebraMap ℂ _ (evalZero h0 f) + lineCoord V * g := by
  let F := chartRep 𝓘(ℝ, ℝ) 0 f.1
  have hF (y : V) : F y.1 = f.1 y := chartRep_extChartAt 𝓘(ℝ, ℝ) f.1 y (subset_source V y.2)
  have ha (y : ℝ) (hy : y ∈ V) : AnalyticAt ℝ F y :=
    analyticAt_chartRep 𝓘(ℝ, ℝ) f hy (subset_source V hy)
  have hG (y : ℝ) (hy : y ∈ V) : AnalyticAt ℝ (dslope F 0) y := by
    rcases eq_or_ne y 0 with rfl | h
    · obtain ⟨p, hp⟩ := ha 0 hy
      exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
    · refine AnalyticAt.congr ?_ (dslope_eventuallyEq_slope_of_ne F h).symm
      exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 h)).smul
        ((ha y hy).sub analyticAt_const)
  refine ⟨⟨_, mem_of_analyticAt 𝓘(ℝ, ℝ) (p := 0) (subset_source V) hG⟩,
    Subtype.ext (funext fun y => ?_)⟩
  change f.1 y = f.1 ⟨0, h0⟩ + (y.1 : ℂ) * dslope F 0 y.1
  have h := sub_smul_dslope F 0 y.1
  rw [sub_zero, Complex.real_smul, hF y, hF ⟨0, h0⟩] at h
  rw [h, add_sub_cancel]

/-- The derivative, as a differential operator on an open set of the line. -/
abbrev lineDerivOperator (V : Opens ℝ) : differentialOperatorSections 𝓘(ℝ, ℝ) ℝ V :=
  constantField 𝓘(ℝ, ℝ) 0 (subset_source V) 1

/-- The transpose of the derivative on the densities on an open set of the line. -/
def lineTranspose (V : Opens ℝ) : Module.End ℂ (densitySections 𝓘(ℝ, ℝ) ℝ V) :=
  (transpose 𝓘(ℝ, ℝ) V (lineDerivOperator V)).unop.1 ⟨V, le_rfl⟩

/-- The delta function at the origin: the value of the density at the origin. -/
def delta (h0 : (0 : ℝ) ∈ V) : densitySections 𝓘(ℝ, ℝ) ℝ V →ₗ[ℂ] ℂ where
  toFun s := s.1 ⟨0, h0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product of the coordinate and the delta function is zero. -/
theorem delta_lineCoord_smul (h0 : (0 : ℝ) ∈ V) (s : densitySections 𝓘(ℝ, ℝ) ℝ V) :
    delta h0 (lineCoord V • s) = 0 := by
  change ((0 : ℝ) : ℂ) * s.1 ⟨0, h0⟩ = 0
  rw [Complex.ofReal_zero, zero_mul]

/-- The derivatives of the delta function in terms of the coefficient of a density. -/
theorem delta_iterate (h0 : (0 : ℝ) ∈ V) (j : ℕ) (s : densitySections 𝓘(ℝ, ℝ) ℝ V) :
    delta h0 ((lineTranspose V)^[j] s) =
      (-1) ^ j * evalZero h0 ((lineDeriv V)^[j] (chartCoeff 𝓘(ℝ, ℝ) 0 (subset_source V) s)) := by
  induction j generalizing s with
  | zero =>
    rw [pow_zero, one_mul]
    change s.1 ⟨0, h0⟩ = s.1 ⟨0, h0⟩ * ((jacobian 𝓘(ℝ, ℝ) (0 : ℝ) 0 0 : ℝ) : ℂ)
    rw [jacobian_self 𝓘(ℝ, ℝ) (mem_chart_source ℝ (0 : ℝ)), Complex.ofReal_one, mul_one]
  | succ j ih =>
    have h : chartCoeff 𝓘(ℝ, ℝ) 0 (subset_source V) (lineTranspose V s) =
        -lineDeriv V (chartCoeff 𝓘(ℝ, ℝ) 0 (subset_source V) s) :=
      chartCoeff_transpose_constantField 𝓘(ℝ, ℝ) 0 (subset_source V) 1 s
    rw [Function.iterate_succ_apply, ih, h, iterate_map_neg, map_neg, Function.iterate_succ_apply]
    ring

variable {D : Type*} [AddCommGroup D] [Module ℂ D] [Module (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) D]
  [IsScalarTower ℂ (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) D]

/-- **The differential operators from densities to a point are the combinations of the derivatives
of the delta function.** -/
theorem exists_eq_sum_delta (h0 : (0 : ℝ) ∈ V)
    (hD : ∀ (a : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) (x : D), a • x = a.1 ⟨0, h0⟩ • x) {n : ℕ}
    {φ : densitySections 𝓘(ℝ, ℝ) ℝ V →ₗ[ℂ] D}
    (hφ : IsDifferentialOperatorLE (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) n φ) :
    ∃ x : ℕ → D, ∀ s, φ s =
      ∑ j ∈ Finset.range (n + 1), delta h0 ((lineTranspose V)^[j] s) • x j := by
  let e := chartCoeff 𝓘(ℝ, ℝ) 0 (subset_source V)
  let e' := e.symm.toLinearMap.restrictScalars ℂ
  have he : IsDifferentialOperatorLE (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) 0 e' :=
    fun a b => map_smul e.symm a b
  have hx (x : D) : lineCoord V • x = 0 := by
    rw [hD]
    change ((0 : ℝ) : ℂ) • x = 0
    rw [Complex.ofReal_zero, zero_smul]
  have h := PointSupport.eq_sum_of_isDifferentialOperatorLE (ε := evalZero h0) hx
    lineDeriv_lineCoord Complex.ofReal_zero (exists_eq_add_mul h0) (hφ.comp he)
  refine ⟨fun j => (-1 : ℂ) ^ j • (j.factorial : ℂ)⁻¹ • φ (e' (lineCoord V ^ j)), fun s => ?_⟩
  have h1 := h (e s)
  rw [LinearMap.comp_apply] at h1
  have h2 : e' (e s) = s := e.symm_apply_apply s
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [delta_iterate, smul_smul _ ((-1 : ℂ) ^ j), mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]
  rfl

omit [Module (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) D]
  [IsScalarTower ℂ (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) D] in
/-- **The derivatives of the delta function are linearly independent.** -/
theorem eq_zero_of_sum_delta_eq_zero (h0 : (0 : ℝ) ∈ V) {S : Finset ℕ} {x : ℕ → D}
    (h : ∀ s, ∑ j ∈ S, delta h0 ((lineTranspose V)^[j] s) • x j = 0) {j : ℕ} (hj : j ∈ S) :
    x j = 0 := by
  have h1 : (-1 : ℂ) ^ j • x j = 0 :=
    PointSupport.eq_zero_of_sum_eq_zero (ε := evalZero h0) (x := fun j => (-1 : ℂ) ^ j • x j)
      lineDeriv_lineCoord Complex.ofReal_zero (fun f => by
        have h2 := h ((chartCoeff 𝓘(ℝ, ℝ) 0 (subset_source V)).symm f)
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [delta_iterate, LinearEquiv.apply_symm_apply, smul_smul, mul_comm]) hj
  exact (smul_eq_zero_iff_right (pow_ne_zero j (neg_ne_zero.2 one_ne_zero))).1 h1

/-- The derivative of order `j` of the delta function is a differential operator of order at most
`j`. -/
theorem isDifferentialOperatorLE_delta (h0 : (0 : ℝ) ∈ V)
    (hD : ∀ (a : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) (x : D), a • x = a.1 ⟨0, h0⟩ • x) (j : ℕ)
    (x : D) : IsDifferentialOperatorLE (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) j
      ((delta h0 ∘ₗ lineTranspose V ^ j).smulRight x) := by
  let e := chartCoeff 𝓘(ℝ, ℝ) 0 (subset_source V)
  have he : IsDifferentialOperatorLE (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) 0
      (e.toLinearMap.restrictScalars ℂ) := fun a b => map_smul e a b
  have h := PointSupport.isDifferentialOperatorLE_eval_iterate (d := lineDeriv V)
    (ε := evalZero h0) hD j x
  have h1 : (delta h0 ∘ₗ lineTranspose V ^ j).smulRight x = (-1 : ℂ) ^ j •
      (((evalZero h0).toLinearMap ∘ₗ (lineDeriv V).toLinearMap ^ j).smulRight x ∘ₗ
        e.toLinearMap.restrictScalars ℂ) := by
    refine LinearMap.ext fun s => ?_
    change delta h0 ((lineTranspose V ^ j) s) • x =
      (-1 : ℂ) ^ j • evalZero h0 (((lineDeriv V).toLinearMap ^ j) (e s)) • x
    rw [Module.End.pow_apply, Module.End.pow_apply, delta_iterate, smul_smul]
    rfl
  rw [h1]
  exact (h.comp he).smul ((-1 : ℂ) ^ j)

end ComplementaryLemmas.DensityOperators
