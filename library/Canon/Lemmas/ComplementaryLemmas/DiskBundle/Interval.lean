import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Canon.Lemmas.ComplementaryLemmas.QuadrantModels
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Cubes of dimension zero and one

## Main definitions

* `ComplementaryLemmas.pointCube`: a point is the cube of dimension `0`.
* `ComplementaryLemmas.intervalCube`: the interval `[0, 1]`, with charts in the half-line, is the cube of
  dimension `1`.
-/

open Set Manifold
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- A point is the cube of dimension `0`. -/
def pointCube : Diffeomorph (modelWithCornersEuclideanQuadrant 0)
    (ModelWithCorners.pi fun _ : Fin 0 ↦ 𝓡∂ 1) (EuclideanQuadrant 0) (Fin 0 → I) ∞ where
  toFun _ := isEmptyElim
  invFun _ := 0
  left_inv _ := EuclideanQuadrant.ext _ _ (PiLp.ext fun i ↦ i.elim0)
  right_inv _ := Subsingleton.elim _ _
  contMDiff_toFun := contMDiff_const
  contMDiff_invFun := contMDiff_const

/-- The interval `[0, 1]`, with charts in the half-line, is the cube of dimension `1`. -/
def intervalCube : Diffeomorph (modelWithCornersEuclideanQuadrant 1)
    (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓡∂ 1) (OverQuadrant 1 I) (Fin 1 → I) ∞ :=
  (OverQuadrant.diffeomorph 1 I ∞).symm.trans
    { toFun := fun t _ ↦ t
      invFun := fun s ↦ s 0
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ funext fun i ↦ congrArg s (Subsingleton.elim 0 i)
      contMDiff_toFun := contMDiff_pi.2 fun _ ↦ contMDiff_id
      contMDiff_invFun := contMDiff_eval 0 }

end ComplementaryLemmas
