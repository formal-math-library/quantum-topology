/-
The derivative of the smooth functions on a line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Derivation.Basic

/-!
# The derivative on a line

On a manifold that is diffeomorphic to the line, the derivative in the coordinate of the line is a
derivation of the smooth functions.

## Main result

* `Manifold.exists_derivation_line`
-/

open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The derivative on a line is a derivation** of its smooth functions. -/
theorem exists_derivation_line (e : Diffeomorph I (𝓡 1) M (EuclideanSpace ℝ (Fin 1)) ∞) :
    ∃ D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯, ∀ h x,
      D h (e.symm x) = deriv (fun t => h (e.symm (EuclideanSpace.single 0 t))) (x 0) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
    contDiff_euclidean.2 fun i => by
      rw [show (fun t => EuclideanSpace.single (0 : Fin 1) t i) = id from
        funext fun t => by simp [Subsingleton.elim i 0]]
      exact contDiff_id
  have hF (h : C^∞⟮I, M; ℝ⟯) : ContDiff ℝ ∞ fun t => h (e.symm (EuclideanSpace.single 0 t)) :=
    (h.contMDiff.comp (e.symm.contMDiff.comp hs.contMDiff)).contDiff
  have hd (h : C^∞⟮I, M; ℝ⟯) := (hF h).differentiable (by simp)
  refine ⟨Derivation.mk'
    { toFun h := ⟨fun p => deriv (fun t => h (e.symm (EuclideanSpace.single 0 t))) (e p 0),
        (contDiff_infty_iff_deriv.1 (hF h)).2.contMDiff.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp e.contMDiff)⟩
      map_add' f g := ContMDiffMap.ext fun p => deriv_fun_add (hd f _) (hd g _)
      map_smul' c f := ContMDiffMap.ext fun p => deriv_const_mul c (hd f _) } fun f g =>
        ContMDiffMap.ext fun p => ?_, fun h x => ?_⟩
  · have hp : e.symm (EuclideanSpace.single 0 (e p 0)) = p := by
      rw [show EuclideanSpace.single (0 : Fin 1) (e p 0) = e p by
        ext i
        simp [Subsingleton.elim i 0], e.symm_apply_apply]
    refine (deriv_fun_mul (hd f _) (hd g _)).trans ?_
    rw [hp, add_comm, mul_comm (deriv _ _)]
    rfl
  · exact congrArg (fun y : EuclideanSpace ℝ (Fin 1) => deriv _ (y 0)) (e.apply_symm_apply x)

end Manifold
