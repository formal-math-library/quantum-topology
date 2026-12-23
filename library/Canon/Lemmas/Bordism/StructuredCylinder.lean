import Canon.Geometry.Manifold.Bordism.Structured
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Corners of cylinders with structure

The sides of a cylinder over a 1-bordism with `F`-structure stand upright on its bottom, whatever
the structures are: they are not tangent to it at the corners.
-/

open CategoryTheory Manifold

universe v u

variable {n : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}

namespace FHaloedBordism.CylinderOn

variable {A B : FHaloedObject F} {V : FHaloedBordism A B} {cA : A.Side} {cB : B.Side}

/-- The line `s = x × [0, 1]` of a cylinder is transverse to its bottom. -/
theorem isCompl_range_mfderiv (c : V.CylinderOn cA cB) {x : V.W.M}
    {s : unitInterval → c.bord.S.M} (hs : ∀ t, c.cyl (x, t) = s t) :
    IsCompl (mfderiv V.W.I c.bord.S.I c.bord.gV x).range (mfderiv (𝓡∂ 1) c.bord.S.I s 0).range := by
  have hd := (c.cyl.mdifferentiable (by simp) (x, 0)).hasMFDerivAt
  have h₁ := hd.comp x ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _))
  have h₂ := hd.comp (0 : unitInterval) ((hasMFDerivAt_const x _).prodMk (hasMFDerivAt_id _))
  rw [(h₁.congr_of_eventuallyEq (.of_forall fun x => (c.cyl_zero x).symm)).mfderiv,
    (h₂.congr_of_eventuallyEq (.of_forall fun t => (hs t).symm)).mfderiv]
  let e : (V.W.E × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] c.bord.S.E :=
    (c.cyl.mfderivToContinuousLinearEquiv (by simp) (x, 0)).toLinearEquiv
  have h := (Submodule.orderIsoMapComap e).isCompl LinearMap.isCompl_range_inl_inr
  simp only [Submodule.orderIsoMapComap_apply, ← LinearMap.range_comp] at h
  exact h

/-- At the corners over `A` the side is transverse to the bottom. -/
theorem isCompl_range_mfderiv_inclIn (c : V.CylinderOn cA cB) (a : A.X.M) :
    IsCompl (mfderiv V.W.I c.bord.S.I c.bord.gV (V.inclIn a)).range
      (mfderiv (𝓡∂ 1) c.bord.S.I (fun t => c.bord.fA (a, t)) (0 : unitInterval)).range :=
  c.isCompl_range_mfderiv (c.cyl_inclIn a)

/-- At the corners over `B` the side is transverse to the bottom. -/
theorem isCompl_range_mfderiv_inclOut (c : V.CylinderOn cA cB) (b : B.X.M) :
    IsCompl (mfderiv V.W.I c.bord.S.I c.bord.gV (V.inclOut b)).range
      (mfderiv (𝓡∂ 1) c.bord.S.I (fun t => c.bord.fB (b, t)) (0 : unitInterval)).range :=
  c.isCompl_range_mfderiv (c.cyl_inclOut b)

end FHaloedBordism.CylinderOn
