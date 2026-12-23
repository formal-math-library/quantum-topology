/-
The second derivative of a function on the half-space.
-/
import Canon.Geometry.Manifold.Jet.Transversality
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Functions on the half-space

* `ComplementaryLemmas.hessian_halfSpace`: the Hessian of the restriction of a function to the half-space
  is its second derivative.
* `ComplementaryLemmas.hessian_neg_sq`: that of `-x₁²`.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace ComplementaryLemmas

/-- The Hessian of the restriction of a function to the half-space is its second derivative. -/
theorem hessian_halfSpace {n : ℕ} [NeZero n] {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanHalfSpace n) :
    hessian (𝓡∂ n) (fun y : EuclideanHalfSpace n => g y.1) x = fderiv ℝ (fderiv ℝ g) x.1 := by
  have hu := (𝓡∂ n).uniqueDiffOn
  have hx : x.1 ∈ range (𝓡∂ n) := ⟨x, rfl⟩
  have h : EqOn (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ) x fun y : EuclideanHalfSpace n => g y.1) g
      (range (𝓡∂ n)) := by
    rintro _ ⟨y, rfl⟩
    change g ((𝓡∂ n).symm ((𝓡∂ n) y)).1 = _
    rw [(𝓡∂ n).left_inv]
    rfl
  have h1 : EqOn (fderivWithin ℝ (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ) x
      fun y : EuclideanHalfSpace n => g y.1) (range (𝓡∂ n))) (fderiv ℝ g) (range (𝓡∂ n)) :=
    fun y hy => by
      rw [fderivWithin_congr' h hy]
      exact ((hg.differentiable (by norm_num)) y).fderivWithin (hu y hy)
  change fderivWithin ℝ _ _ x.1 = _
  rw [fderivWithin_congr' h1 hx]
  exact ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x.1).fderivWithin (hu _ hx)

/-- The Hessian of `-x₁²` on the half-space. -/
theorem hessian_neg_sq (x : EuclideanHalfSpace 3) (v : EuclideanSpace ℝ (Fin 3)) :
    hessian (𝓡∂ 3) (fun y : EuclideanHalfSpace 3 => -y.1 1 ^ 2) x v v = -(2 * v 1 ^ 2) := by
  let p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : fderiv ℝ (fun y => -p y ^ 2) = fun y => -((2 * p y) • p) := by
    ext y w
    rw [(HasFDerivAt.fun_neg (HasFDerivAt.pow (p.hasFDerivAt (x := y)) 2)).fderiv]
    simp
  have h2 : HasFDerivAt (fun y => -((2 * p y) • p)) (-(((2 : ℝ) • p).smulRight p)) x.1 :=
    (((p.hasFDerivAt (x := x.1)).const_mul 2).smul_const p).neg
  refine (congrArg (fun f => f v v) ((hessian_halfSpace (g := fun y => -p y ^ 2)
    (p.contDiff.pow 2).neg x).trans (congrArg (fun f => fderiv ℝ f x.1) h1))).trans ?_
  rw [h2.fderiv]
  change -((2 * v 1) * v 1) = _
  ring

end ComplementaryLemmas
