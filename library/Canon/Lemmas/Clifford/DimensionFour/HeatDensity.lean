/-
The supertrace of the constant term of the heat kernel of a Dirac type operator in dimension four.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Recursion
import Canon.Lemmas.Clifford.DimensionFour.Basic

/-!
# The heat density in dimension four

The symbols of the square of a twisted Dirac operator at the centre of an adapted frame are the
Clifford two-form `E` of the twisting curvature, the antisymmetric matrix `B` of Clifford
two-forms of the Riemann curvature, and `Q j k = -¼ ∑ i, B i j * B i k`, which is minus the square
of the connection.  The supertraces of the polynomials of the parametrix below order four vanish,
and that of the fourth at the origin is a combination of two wedge products.
-/

open Finset HeatParametrix

noncomputable section

namespace CliffordFour

variable {A : Type*} [Ring A] [Algebra ℝ A] {γ : Fin 4 → A}
  {M : Type*} [AddCommGroup M] [Module ℝ M] {τ : A →ₗ[ℝ] M}

/-- The curvature two-forms of the spinors in the Clifford algebra: `½ ∑ R i j a b γ a γ b` over
pairs `a < b`. -/
def spinCurvature (γ : Fin 4 → A) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : A :=
  (2⁻¹ : ℝ) • twoForm γ fun a b => algebraMap ℝ A (R i j a b)

/-- The quadratic zeroth order symbol made from the first order one. -/
def quadSymbol (B : Fin 4 → Fin 4 → A) (j k : Fin 4) : A :=
  -((4⁻¹ : ℝ) • ∑ i, B i j * B i k)

/-- The sum over all pairs of generators of the squares of their curvature two-forms. -/
def curvatureWedge (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, wedge (R i j) (R i j)

/-- A real number is a coefficient. -/
theorem algebraMap_mem_coefficients (γ : Fin 4 → A) (r : ℝ) :
    algebraMap ℝ A r ∈ coefficients γ :=
  Subalgebra.algebraMap_mem _ r

/-- The curvature two-forms have degree two. -/
theorem spinCurvature_mem_filtration (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    spinCurvature γ R i j ∈ filtration γ 2 :=
  Submodule.smul_mem _ _ (twoForm_mem_filtration fun _ _ => algebraMap_mem_coefficients γ _)

/-- The curvature two-forms are antisymmetric in their two indices when `R` is. -/
theorem spinCurvature_antisymm {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i j a b, R j i a b = -R i j a b) (i j : Fin 4) :
    spinCurvature γ R j i = -spinCurvature γ R i j := by
  have e : (fun a b => algebraMap ℝ A (R j i a b)) = fun a b => -algebraMap ℝ A (R i j a b) := by
    funext a b
    rw [hR i j a b, map_neg]
  have h : ∀ G : Fin 4 → Fin 4 → A, twoForm γ (fun a b => -G a b) = -twoForm γ G := fun G => by
    simp only [twoForm, mul_neg]
    abel
  simp only [spinCurvature, e, h, smul_neg]

/-- The quadratic symbol has degree four. -/
theorem quadSymbol_mem_filtration {B : Fin 4 → Fin 4 → A} (hB : ∀ i j, B i j ∈ filtration γ 2)
    (j k : Fin 4) : quadSymbol B j k ∈ filtration γ 4 := by
  rw [quadSymbol]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have h := mul_mem_filtration (hB i j) (hB i k)
  exact h

/-- The wedge of two real two-forms, seen in the algebra. -/
theorem wedge_algebraMap (F G : Fin 4 → Fin 4 → ℝ) :
    wedge (fun a b => algebraMap ℝ A (F a b)) (fun a b => algebraMap ℝ A (G a b))
      = algebraMap ℝ A (wedge F G) := by
  simp [wedge]

variable (hγ : IsCliffordFamily γ) (hτ : IsSupertrace γ τ)
include hγ hτ

/-- The supertrace of the square of a curvature two-form. -/
theorem supertrace_spinCurvature_sq (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    τ (spinCurvature γ R i j * spinCurvature γ R i j)
      = (4⁻¹ * wedge (R i j) (R i j)) • τ (volume γ) := by
  rw [spinCurvature, smul_mul_smul_comm, map_smul,
    hτ.twoForm_mul_twoForm hγ (fun _ _ => algebraMap_mem_coefficients γ _)
      (fun _ _ => algebraMap_mem_coefficients γ _),
    wedge_algebraMap, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_smul]
  norm_num

/-- The supertrace of the trace of the quadratic symbol. -/
theorem supertrace_sum_quadSymbol (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    τ (∑ j, quadSymbol (spinCurvature γ R) j j)
      = -((16⁻¹ * curvatureWedge R) • τ (volume γ)) := by
  simp only [quadSymbol, sum_neg_distrib, map_neg, map_sum, map_smul,
    supertrace_spinCurvature_sq hγ hτ, ← sum_smul, smul_smul]
  rw [curvatureWedge, sum_comm (γ := Fin 4)]
  congr 2
  simp only [mul_sum, ← mul_assoc]
  norm_num

/-- **The supertrace of the symbols**: half the wedge square of the twisting curvature and one
forty-eighth of that of the Riemann curvature. -/
theorem supertrace_symbols {F : Fin 4 → Fin 4 → A} (hF : ∀ a b, F a b ∈ coefficients γ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    τ ((2⁻¹ : ℝ) • (twoForm γ F * twoForm γ F)
        - (3⁻¹ : ℝ) • ∑ j, quadSymbol (spinCurvature γ R) j j)
      = (2⁻¹ : ℝ) • τ (volume γ * wedge F F)
        + (48⁻¹ * curvatureWedge R) • τ (volume γ) := by
  rw [map_sub, map_smul, map_smul, hτ.twoForm_mul_twoForm hγ hF hF,
    supertrace_sum_quadSymbol hγ hτ, smul_neg, sub_neg_eq_add, smul_smul]
  norm_num [← mul_assoc]

/-- The supertraces of the polynomials of the parametrix below order four vanish. -/
theorem supertrace_coef_eq_zero {J : Jet A 4} (hJ : J.IsFiltered (filtration γ)) {n : ℕ}
    (hn : n < 4) (w : Fin 4 → ℝ) : τ (evalAt w (J.coef n)) = 0 :=
  hτ.eq_zero_of_mem hγ
    (filtration_mono γ (by omega : n ≤ 3) (evalAt_mem w (hJ.coef_mem n)))

/-- **The supertrace of the fourth polynomial at the origin.** -/
theorem supertrace_coef_four {F : Fin 4 → Fin 4 → A} (hF : ∀ a b, F a b ∈ coefficients γ)
    {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {J : Jet A 4}
    (hJ : J.HasSymbols (filtration γ) (twoForm γ F) (spinCurvature γ R)
      (quadSymbol (spinCurvature γ R))) :
    τ (evalAt 0 (J.coef 4)) = (2⁻¹ : ℝ) • τ (volume γ * wedge F F)
        + (48⁻¹ * curvatureWedge R) • τ (volume γ) := by
  have h := hτ.eq_zero_of_mem hγ (evalAt_mem (0 : Fin 4 → ℝ) hJ.coef_four)
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [h, ← supertrace_symbols hγ hτ hF R]
  congr 1
  simp only [map_sub, map_sum, evalAt_single, monoVal_zero, one_smul, monoVal_add,
    monoVal_single, Pi.zero_apply, zero_mul, zero_smul, sum_const_zero, sub_zero]

end CliffordFour
