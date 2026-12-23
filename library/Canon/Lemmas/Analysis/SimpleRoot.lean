/-
Simple roots of polynomials depend analytically on the coefficients.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic

/-!
# Simple roots

A simple root of a complex polynomial is locally an analytic function of the polynomial.

## Main results

* `Polynomial.exists_analyticAt_root`: the root as a function of a parameter.
-/

open Filter Topology
open scoped ContDiff

namespace Polynomial

/-- Near a simple root of a polynomial that depends on a parameter analytically there is just one
root, and it is an analytic function of the parameter. -/
theorem exists_analyticAt_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {P : E → ℂ[X]} {b : E} {w : ℂ} {n : ℕ}
    (hP : ∀ j, AnalyticAt ℂ (fun b => (P b).coeff j) b) (hn : ∀ᶠ b in 𝓝 b, (P b).natDegree ≤ n)
    (hw : (P b).eval w = 0) (hw' : (derivative (P b)).eval w ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g b ∧ g b = w ∧
      ∀ᶠ q in 𝓝 (b, w), (P q.1).eval q.2 = 0 ↔ g q.1 = q.2 := by
  let f (q : E × ℂ) : ℂ := ∑ j ∈ Finset.range (n + 1), (P q.1).coeff j * q.2 ^ j
  have hf : ContDiffAt ℂ ω f (b, w) := ContDiffAt.sum fun j _ =>
    ((hP j).contDiffAt.comp (b, w) contDiffAt_fst).mul (contDiffAt_snd.pow j)
  have hfP : ∀ᶠ q in 𝓝 (b, w), f q = (P q.1).eval q.2 := by
    filter_upwards [continuousAt_fst.eventually hn] with q hq
    exact (eval_eq_sum_range' (Nat.lt_succ_of_le hq) _).symm
  have hinv : (fderiv ℂ f (b, w) ∘L .inr ℂ E ℂ).IsInvertible := by
    have h1 : HasDerivAt (fun z => f (b, z)) (fderiv ℂ f (b, w) (0, 1)) w :=
      (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w
        ((hasDerivAt_const w b).prodMk (hasDerivAt_id w))
    have h2 : (fun z => f (b, z)) = fun z => (P b).eval z := _root_.funext fun z =>
      (eval_eq_sum_range' (Nat.lt_succ_of_le hn.self_of_nhds) z).symm
    have h3 := h1.unique (h2 ▸ (P b).hasDerivAt w)
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hw'),
      ContinuousLinearMap.ext_ring ?_⟩
    simp [← h3]
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hf.implicitFunction hω hinv, (hf.contDiffAt_implicitFunction hω hinv).analyticAt,
    hf.implicitFunction_apply_self hω hinv, ?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hω hinv, hfP] with q h1 h2
  rw [← h1, ← h2, hfP.self_of_nhds, hw]

end Polynomial
