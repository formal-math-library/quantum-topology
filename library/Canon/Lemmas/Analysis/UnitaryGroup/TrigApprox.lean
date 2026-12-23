import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Trigonometric polynomials on the line

The functions `x ↦ exp (i t x)`, their finite combinations, and the approximation of a bounded
continuous function by a uniformly bounded sequence of them, pointwise on the line.

## Main results

* `TrigPoly.exists_tendsto`: bounded continuous functions are bounded pointwise limits of
  trigonometric polynomials.
-/

open scoped BoundedContinuousFunction Topology
open Filter

noncomputable section

namespace TrigPoly

/-- The bounded continuous function `x ↦ exp (i t x)`. -/
def char (t : ℝ) : ℝ →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun x : ℝ => Complex.exp ((t * x : ℝ) * Complex.I)) (by fun_prop) 1
    fun x => (Complex.norm_exp_ofReal_mul_I _).le

/-- The value of a character. -/
@[simp]
theorem char_apply (t x : ℝ) : char t x = Complex.exp ((t * x : ℝ) * Complex.I) := rfl

/-- Characters multiply by adding their frequencies. -/
theorem char_add (s t : ℝ) : char (s + t) = char s * char t := by
  ext x
  simp [add_mul, Complex.exp_add]

/-- The frequency `0` gives the constant function `1`. -/
theorem char_zero : char 0 = 1 := by
  ext x
  simp

/-- The evaluation of a formal combination of frequencies as a function on the line. -/
def eval : AddMonoidAlgebra ℂ ℝ →ₐ[ℂ] (ℝ →ᵇ ℂ) :=
  AddMonoidAlgebra.lift ℂ (ℝ →ᵇ ℂ) ℝ
    { toFun := fun t => char t.toAdd
      map_one' := char_zero
      map_mul' := fun s t => char_add s.toAdd t.toAdd }

/-- A single frequency evaluates to a multiple of its character. -/
theorem eval_single (t : ℝ) (a : ℂ) : eval (AddMonoidAlgebra.single t a) = a • char t := by
  rw [eval, AddMonoidAlgebra.lift_single]
  rfl

/-- A bounded continuous function is approximated on an interval by a trigonometric polynomial
whose sup norm is not much larger. -/
theorem exists_approx (f : ℝ →ᵇ ℂ) (n : ℕ) :
    ∃ P : AddMonoidAlgebra ℂ ℝ, ‖eval P‖ ≤ ‖f‖ + 1 ∧
      ∀ x : ℝ, |x| ≤ n → ‖eval P x - f x‖ ≤ 1 / (n + 1) := by
  set T : ℝ := 2 * (n + 2) with hT
  have : Fact (0 < T) := ⟨by positivity⟩
  set χ : ℝ → ℝ := fun x => max 0 (min 1 ((n : ℝ) + 1 - |x|)) with hχdef
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set g : ℝ → ℂ := fun x => (χ x : ℂ) * f x with hgdef
  have hgc : Continuous g := by fun_prop
  have hend : g (-T / 2) = g (-T / 2 + T) := by
    have h1 : χ (-T / 2) = 0 := by
      simp only [hχdef]
      rw [max_eq_left]
      refine (min_le_right _ _).trans ?_
      rw [abs_of_nonpos (by linarith [show (0 : ℝ) < T by positivity]), hT]
      linarith
    have h2 : χ (-T / 2 + T) = 0 := by
      simp only [hχdef]
      rw [max_eq_left]
      refine (min_le_right _ _).trans ?_
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) < T by positivity]), hT]
      linarith
    simp [hgdef, h1, h2]
  set F : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T (-T / 2) g, AddCircle.liftIco_continuous hend hgc.continuousOn⟩
    with hFdef
  have hF : ‖F‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun θ => ?_
    simp only [hFdef, ContinuousMap.coe_mk, AddCircle.liftIco, Function.comp_apply,
      Set.domRestrict_apply, hgdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hχ01 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2).trans (f.norm_coe_le_norm _)
  have hmem : F ∈ closure (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  obtain ⟨G, hG, hGF⟩ :=
    Metric.mem_closure_iff.1 hmem (1 / (n + 1 : ℝ)) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hGF
  obtain ⟨P, hP⟩ : ∃ P : AddMonoidAlgebra ℂ ℝ, ∀ x : ℝ, eval P x = G x := by
    clear hGF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨k, rfl⟩ := hG
      refine ⟨AddMonoidAlgebra.single (2 * Real.pi * k / T) 1, fun x => ?_⟩
      rw [eval_single, one_smul, char_apply, fourier_coe_apply]
      congr 1
      push_cast
      ring
    | zero => exact ⟨0, fun x => by simp⟩
    | add G₁ G₂ _ _ h₁ h₂ =>
      obtain ⟨P₁, h₁⟩ := h₁
      obtain ⟨P₂, h₂⟩ := h₂
      exact ⟨P₁ + P₂, fun x => by simp [h₁, h₂]⟩
    | smul a G _ h =>
      obtain ⟨P, h⟩ := h
      exact ⟨a • P, fun x => by simp [h]⟩
  refine ⟨P, (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_, fun x hx => ?_⟩
  · rw [hP]
    refine (G.norm_coe_le_norm _).trans ((norm_le_norm_add_norm_sub' G F).trans ?_)
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  · rw [hP]
    have hx' : x ∈ Set.Ico (-T / 2) (-T / 2 + T) := by
      rw [abs_le] at hx
      constructor <;> · rw [hT]; linarith
    have hχ1 : χ x = 1 := by
      simp only [hχdef]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hFx : F (x : AddCircle T) = f x := by
      rw [hFdef, ContinuousMap.coe_mk, AddCircle.liftIco_coe_apply hx', hgdef]
      simp [hχ1]
    rw [← hFx, ← ContinuousMap.sub_apply]
    exact ((G - F).norm_coe_le_norm _).trans hGF.le

/-- A bounded continuous function is the pointwise limit of a uniformly bounded sequence of
trigonometric polynomials. -/
theorem exists_tendsto (f : ℝ →ᵇ ℂ) :
    ∃ P : ℕ → AddMonoidAlgebra ℂ ℝ, (∃ C, ∀ n, ‖eval (P n)‖ ≤ C) ∧
      ∀ x, Tendsto (fun n => eval (P n) x) atTop (𝓝 (f x)) := by
  choose P hP1 hP2 using exists_approx f
  refine ⟨P, ⟨‖f‖ + 1, hP1⟩, fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
  exact hP2 n x ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))

end TrigPoly
