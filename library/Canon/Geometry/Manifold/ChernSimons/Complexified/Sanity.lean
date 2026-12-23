/-
Tests of the perturbative expansion for SL(2, ℂ).
-/
import Canon.Geometry.Manifold.ChernSimons.Complexified
import Canon.Gauge.HolonomyRepresentation.Sanity

/-!
# Tests for `ChernSimons.PerturbativeExpansion`

* Eigenvalues: `diag (e^u, e^{-u})` has the eigenvalue `e^u`; the identity does not have `-1`.
* The trivial connection gives a saddle point for `u = 0` and is in the fixed gauge; the form of
  the fixed gauge has the period `u diag (1, -1)` around the core.
* Expansions with any nonnegative torsion and any coefficients exist.
* The action of a real value `S` is `k S / 4π`, and a purely imaginary one is seen by `σ` alone.
* A summand is `√T e^{iI} (1 + b₁₁ / (kσ) + …)`, the indices in this order.
-/

noncomputable section

namespace ChernSimons.ComplexifiedSanity

set_option maxSynthPendingDepth 3

open PerturbativeExpansion
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

/-- The unit sphere of `ℝ⁴`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- `diag (e^u, e^{-u})` has the eigenvalue `e^u`, and the identity has not `e^{iπ} = -1`. -/
theorem hasEigenvalueExp_values (u : ℂ) :
    HasEigenvalueExp u (Matrix.diagonal ![Complex.exp u, Complex.exp (-u)]) ∧
      ¬ HasEigenvalueExp (π * Complex.I) 1 := by
  refine ⟨by simp [HasEigenvalueExp, Matrix.det_fin_two], fun h => ?_⟩
  simp [HasEigenvalueExp, Complex.exp_pi_mul_I, Matrix.det_fin_two] at h

/-- Around the core the form of the fixed gauge has the period `u diag (1, -1)`, and along the
core it is `c diag (1, -1)`. -/
theorem boundaryForm_values (u c : ℂ) :
    boundaryForm u c 1 (0, 2 * π * Complex.I) = u • Matrix.diagonal ![(1 : ℂ), -1] ∧
      boundaryForm u c 1 (1, 0) = c • Matrix.diagonal ![(1 : ℂ), -1] := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨?_, by simp [boundaryForm]⟩
  rw [boundaryForm, show u / (2 * π) * (((2 * π * Complex.I : ℂ) / 1).im : ℂ) +
    c * ((0 : ℝ) : ℂ) = u by simp]

/-- The trivial connection gives a saddle point for `u = 0`, in the fixed gauge. -/
theorem exists_saddle (T : Knot.Tube K) :
    ∃ A : FlatConnectionWithHolonomy T 0, A.1 = Gauge.Connection.trivial (𝓡 3) K.complement _ ∧
      IsInBoundaryGauge T 0 A.1 := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (SaddlePointExpansion.meridianLoop T) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    refine (T.contMDiff 0).comp (contMDiff_const.prodMk ?_)
    exact ((((contDiff_const (c := (2 * π : ℂ))).mul Complex.ofRealCLM.contDiff).mul
      contDiff_const).cexp).contMDiff
  refine ⟨⟨_, Gauge.ConnectionSanity.isFlat_trivial, 1,
    Gauge.HolonomyRepresentationSanity.hasHolonomyAlong_trivial (G := sl2Group) hs.contMDiffOn,
    by simp [HasEigenvalueExp]⟩, rfl, 0, fun t w _ v => ?_⟩
  simp [boundaryForm, Gauge.Connection.trivial]

/-- Expansions with any nonnegative torsion and any coefficients exist. -/
theorem exists_expansion (T : Knot.Tube K) (u : ℂ) (τ : Saddle T u → NNReal)
    (b : Saddle T u → ℕ → ℕ → ℂ) :
    ∃ E : PerturbativeExpansion T u, E.torsion = τ ∧ E.coeff = b := by
  classical
  refine ⟨⟨fun α => if h : ∃ A, IsInBoundaryGauge T u A.1 ∧ Saddle.mk A = α then
    traceIntegral h.choose.1 else 0, τ, b,
    fun α h => ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩⟩, rfl, rfl⟩
  rw [dif_pos h]

/-- A real `S` has the action `k S / 4π`; for an imaginary one only `σ` enters. -/
theorem action_values (k : ℤ) (σ : ℂ) (x : ℝ) :
    action k σ x = k * x / (4 * π) ∧ action k σ (x * Complex.I) = σ * x * Complex.I / (4 * π) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor <;> simp [action] <;> field_simp <;> ring

/-- At order zero a summand with `T = 4` and `S = 4π²` at level one is `2 e^{iπ} = -2`. -/
theorem term_zero (σ : ℂ) (b : ℕ → ℕ → ℂ) : term 1 σ (4 * π ^ 2 : ℝ) 4 b 0 = -2 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [term, (action_values 1 σ _).1, show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide,
    show Complex.I * (((1 : ℤ) : ℂ) * ((4 * π ^ 2 : ℝ) : ℂ) / (4 * (π : ℂ))) =
      (π : ℂ) * Complex.I by push_cast; field_simp,
    Complex.exp_pi_mul_I, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp

/-- The coefficient `b₁₂` comes with `1 / (k σ²)`. -/
theorem term_two (k : ℤ) (σ z : ℂ) :
    term k σ 0 1 (fun m n => if m = 1 ∧ n = 2 then z else 0) 2 = 1 + z / (k * σ ^ 2) := by
  rw [term, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp [action]

/-- The sum adds the contributions of the classes: with one class it is that contribution. -/
theorem partialSum_of_unique (T : Knot.Tube K) (u : ℂ) [Unique (Saddle T u)]
    (E : PerturbativeExpansion T u) (k : ℤ) (σ : ℂ) (N : ℕ) :
    E.partialSum k σ N =
      term k σ (E.classicalValue default) (E.torsion default) (E.coeff default) N :=
  finsum_unique _

end ChernSimons.ComplexifiedSanity

end
