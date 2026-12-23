/-
Continuous arguments, read modulo `π`, of nowhere vanishing complex functions.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Continuous arguments

A continuous `α` is an argument modulo `π` of `f` when `f t` is a real multiple of `exp (i α t)`
for every `t`.  For the determinant of a real frame of a path of totally real subspaces such an
argument is independent of the frame up to an additive constant.

## Main results

* `FloerAnalysis.CR.exists_argument`: continuous arguments exist.
* `FloerAnalysis.CR.sub_eq_sub_of_real_mul`: their changes are independent of the choices.
* `FloerAnalysis.CR.argument_sub_eq_of_real_frame`: the change of the argument of the determinant
  is independent of the real frame.
-/

open Complex

namespace FloerAnalysis.CR

/-- A continuous function on the line without zeros has a continuous argument. -/
theorem exists_argument {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    ∃ α : ℝ → ℝ, Continuous α ∧ ∀ t, f t = ‖f t‖ * exp (α t * I) := by
  obtain ⟨L, hL, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩
    (a₀ := 0) (e₀ := Complex.log (f 0)) (Complex.exp_log (h0 0)) fun t => h0 t
  refine ⟨fun t => (L t).im, Complex.continuous_im.comp L.continuous, fun t => ?_⟩
  have h : exp (L t) = f t := congrFun hL.2 t
  rw [← h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- Two continuous functions on a preconnected space whose exponentials `exp (i α)`, `exp (i β)`
differ by real factors have the same changes. -/
theorem sub_eq_sub_of_real_mul {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {α β : X → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (h : ∀ x, ∃ c : ℝ, exp (α x * I) = c * exp (β x * I)) (x y : X) :
    α x - α y = β x - β y := by
  have hz : ∀ z, ∃ n : ℤ, n * Real.pi = α z - β z := fun z => by
    obtain ⟨c, hc⟩ := h z
    refine Real.sin_eq_zero_iff.1 ?_
    have : exp ((α z - β z : ℝ) * I) = c := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, mul_div_cancel_right₀]
      exact exp_ne_zero _
    have h2 := congrArg Complex.im this
    rwa [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h2
  choose n hn using hz
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ n = fun z => (α z - β z) / Real.pi := by
      funext z
      rw [Function.comp_apply, ← hn z, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    rw [this]
    fun_prop
  have h1 := hn x
  rw [PreconnectedSpace.constant ‹_› hc (y := y), hn y] at h1
  linarith

variable {d : ℕ}

/-- The change of an argument of the determinant of a frame of totally real subspaces does not
depend on the frame. -/
theorem argument_sub_eq_of_real_frame {g g' : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hg' : ∀ t, (g' t).det ≠ 0)
    (h : ∀ t, ∃ r : Matrix (Fin d) (Fin d) ℝ, g' t = g t * Complex.ofRealHom.mapMatrix r)
    {α α' : ℝ → ℝ} (hα : Continuous α) (hα' : Continuous α')
    (hd : ∀ t, ∃ c : ℝ, (g t).det = c * exp (α t * I))
    (hd' : ∀ t, ∃ c : ℝ, (g' t).det = c * exp (α' t * I)) (t₀ t₁ : ℝ) :
    α' t₁ - α' t₀ = α t₁ - α t₀ := by
  refine sub_eq_sub_of_real_mul hα' hα (fun t => ?_) t₁ t₀
  obtain ⟨r, hr⟩ := h t
  obtain ⟨c, hc⟩ := hd t
  obtain ⟨c', hc'⟩ := hd' t
  have h0 := hg' t
  rw [hc'] at h0
  refine ⟨c * r.det / c', ?_⟩
  have hc0 : (c' : ℂ) ≠ 0 := left_ne_zero_of_mul h0
  have e : (g' t).det = (c * r.det : ℝ) * exp (α t * I) := by
    rw [hr, Matrix.det_mul, hc, ← RingHom.map_det]
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul]
    ring
  rw [Complex.ofReal_div, div_mul_eq_mul_div, ← e, hc', mul_div_cancel_left₀ _ hc0]

end FloerAnalysis.CR
