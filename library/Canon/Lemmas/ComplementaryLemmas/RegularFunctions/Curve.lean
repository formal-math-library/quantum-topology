import Canon.RepresentationTheory.Lie.RegularFunctions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.RCLike.Basic

/-!
# Point derivations from curves

Let `K` be a group with an algebra of real or complex regular functions, and `φ` a curve in `K`
through the unit along which all regular functions are differentiable.  The derivatives along `φ`
form a point derivation, a vector of the Lie algebra of `K`.

## Main results

* `ComplementaryLemmas.RegularFunctions.exists_toForm_eq_deriv`: the point derivation of a curve.
* `ComplementaryLemmas.RegularFunctions.differentiableAt_adjoin`: differentiability is checked on
  generators.
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {𝕜 K : Type*} [RCLike 𝕜] [Group K]

/-- The derivatives at zero along a curve through the unit form a point derivation. -/
theorem exists_toForm_eq_deriv (S : RegularFunctions 𝕜 K) {φ : ℝ → K} (h₀ : φ 0 = 1)
    (h : ∀ f : S.Ring, DifferentiableAt ℝ (fun t ↦ S.eval (φ t) f) 0) :
    ∃ ξ : PointDerivation 𝕜 S.Ring, ∀ f,
      PointDerivation.toForm 𝕜 S.Ring ξ f = deriv (fun t ↦ S.eval (φ t) f) 0 := by
  refine ⟨PointDerivation.mk
    { toFun f := deriv (fun t ↦ S.eval (φ t) f) 0
      map_add' f g := ?_
      map_smul' c f := ?_ } fun f g ↦ ?_, fun f ↦ rfl⟩
  · simp only [map_add]
    exact deriv_fun_add (h f) (h g)
  · simp only [map_smul]
    exact deriv_fun_const_smul c (h f)
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
    rw [deriv_fun_mul (h f) (h g), counit_eq, counit_eq, h₀, add_comm]

omit [Group K] in
/-- If the generators are differentiable along a curve, all regular functions are. -/
theorem differentiableAt_adjoin {s : Set (K → 𝕜)} {φ : ℝ → K} {t : ℝ}
    (h : ∀ f ∈ s, DifferentiableAt ℝ (fun t ↦ f (φ t)) t) {f : K → 𝕜}
    (hf : f ∈ Algebra.adjoin 𝕜 s) : DifferentiableAt ℝ (fun t ↦ f (φ t)) t := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact h f hf
  | algebraMap r => exact differentiableAt_const r
  | add f g _ _ hf hg => exact hf.fun_add hg
  | mul f g _ _ hf hg => exact hf.fun_mul hg

end ComplementaryLemmas.RegularFunctions
