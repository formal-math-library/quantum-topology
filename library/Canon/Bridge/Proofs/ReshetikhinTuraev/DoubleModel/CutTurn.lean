/-
The turn of the sphere that takes the cutting plane to the horizontal plane.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Basic
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension

/-!
# The turn of the sphere about the first axis

The model of the double has the horizontal plane as its mirror, the doubled links have the plane
`y = 0`.  A quarter turn about the first axis takes one to the other; on the sphere it multiplies
the fibre coordinate by a number of absolute value one.

## Main definitions

* `Canon.DoubleModel.cutSpace`, `Canon.DoubleModel.fibreTurn`, `Canon.DoubleModel.cutTurn`.
-/

noncomputable section

open Set Complex Topology Module
open scoped Manifold ContDiff

namespace Canon.DoubleModel

/-- The quarter turn of space about the first axis. -/
def cutSpace : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 0, -(v 2), v 1]
      invFun := fun v => !₂[v 0, v 2, -(v 1)]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

theorem cutSpace_apply (v : EuclideanSpace ℝ (Fin 3)) : cutSpace v = !₂[v 0, -(v 2), v 1] := rfl

theorem cutSpace_cutReflection (v : EuclideanSpace ℝ (Fin 3)) :
    cutSpace (cutReflection v) = mirrorSpace (cutSpace v) := by
  ext i; fin_cases i <;> simp [cutSpace_apply, cutReflection, mirrorSpace]

theorem normSq_fibreTurn (a : Circle) (q : SphereThree) :
    normSq (uCoord q) + normSq ((a : ℂ) * fibreCoord q) = 1 := by
  rw [map_mul, Circle.normSq_coe, one_mul, normSq_coords]

theorem contMDiff_ofModel_turn (a : Circle) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun q => ofModel (uCoord q, (a : ℂ) * fibreCoord q) := fun q => by
  refine ((contMDiffOn_ofModel.contMDiffAt
    ((isOpen_ne_fun contDiff_modelVec.continuous continuous_const).mem_nhds ?_))).comp q
    ((contMDiff_uCoord q).prodMk_space
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fibreCoord q))
  intro h0
  have := norm_modelVec_sq (uCoord q, (a : ℂ) * fibreCoord q)
  simp only [normSq_fibreTurn a q, h0, norm_zero] at this
  norm_num at this

theorem ofModel_turn_ofModel (a b : Circle) (h : (a : ℂ) * b = 1) (q : SphereThree) :
    ofModel (uCoord (ofModel (uCoord q, (b : ℂ) * fibreCoord q)),
      (a : ℂ) * fibreCoord (ofModel (uCoord q, (b : ℂ) * fibreCoord q))) = q := by
  rw [uCoord_ofModel (p := (uCoord q, _)) (normSq_fibreTurn b q),
    fibreCoord_ofModel (p := (uCoord q, _)) (normSq_fibreTurn b q), ← mul_assoc, h, one_mul,
    ofModel_coords]

/-- The fibres of the sphere turned. -/
def fibreTurn (a : Circle) : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree where
  toFun q := ofModel (uCoord q, (a : ℂ) * fibreCoord q)
  invFun q := ofModel (uCoord q, ((a⁻¹ : Circle) : ℂ) * fibreCoord q)
  left_inv q := ofModel_turn_ofModel a⁻¹ a (by simp) q
  right_inv q := ofModel_turn_ofModel a a⁻¹ (by simp) q
  contMDiff_toFun := contMDiff_ofModel_turn a
  contMDiff_invFun := contMDiff_ofModel_turn a⁻¹

@[simp] theorem uCoord_fibreTurn (a : Circle) (q : SphereThree) :
    uCoord (fibreTurn a q) = uCoord q :=
  uCoord_ofModel (p := (uCoord q, _)) (normSq_fibreTurn a q)

@[simp] theorem fibreCoord_fibreTurn (a : Circle) (q : SphereThree) :
    fibreCoord (fibreTurn a q) = a * fibreCoord q :=
  fibreCoord_ofModel (p := (uCoord q, _)) (normSq_fibreTurn a q)

/-- The number `i` of the unit circle. -/
def quarter : Circle := ⟨I, mem_sphere_zero_iff_norm.2 norm_I⟩

@[simp] theorem coe_quarter : (quarter : ℂ) = I := rfl

/-- The quarter turn of the sphere. -/
def cutTurn : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree := fibreTurn quarter

/-- The turn of the sphere is the turn of space. -/
theorem cutTurn_toSphereThree (v : EuclideanSpace ℝ (Fin 3)) :
    cutTurn (toSphereThree v) = toSphereThree (cutSpace v) := by
  have hS : sqLength (cutSpace v) = sqLength v := by simp [sqLength, cutSpace_apply]; ring
  refine ext_coords ?_ ?_
  · rw [cutTurn, uCoord_fibreTurn]
    simp [uCoord, toSphereThree, SphereThree.mk', hS]
    simp [cutSpace_apply]
  · rw [cutTurn, fibreCoord_fibreTurn]
    refine Complex.ext ?_ ?_ <;>
      simp [fibreCoord, toSphereThree, SphereThree.mk', hS] <;> simp [cutSpace_apply, neg_div]

theorem det_cutSpace : LinearMap.det
    (cutSpace : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, cutSpace_apply]

/-- The turn of space preserves orientation. -/
theorem preservesOrientationAt_cutSpace (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) cutSpace v := by
  unfold PreservesOrientationAt
  rw [show differential (𝓡 3) (𝓡 3) cutSpace v =
      (cutSpace : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) from
    mfderiv_eq_fderiv.trans cutSpace.fderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (by rw [det_cutSpace]; exact one_pos)

/-- The turn of the sphere preserves orientation. -/
theorem isOrientationPreserving_cutTurn :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      cutTurn := by
  have : ConnectedSpace SphereThree :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  intro q
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun r _ => (cutTurn.contMDiff r).of_le (by simp))
    (fun r _ => bijective_differential (cutTurn.isLocalDiffeomorph r) (by simp))
    (mem_univ (toSphereThree 0)) ?_ (mem_univ q)
  refine (preservesOrientationAt_toSphereThree 0).of_comp_right ?_
    (cutTurn.mdifferentiable (by simp) _)
    ((contMDiff_toSphereThree 0).mdifferentiableAt (by simp))
  refine PreservesOrientationAt.congr (f := toSphereThree ∘ cutSpace) ?_
    (.of_forall fun v => cutTurn_toSphereThree v)
  exact (preservesOrientationAt_toSphereThree _).comp (preservesOrientationAt_cutSpace 0)
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    cutSpace.differentiableAt.mdifferentiableAt

/-- The turn takes the upper half space to the upper half of the sphere. -/
theorem cutTurn_mem_upperHalf_iff {v : EuclideanSpace ℝ (Fin 3)} :
    cutTurn (toSphereThree v) ∈ upperHalf ↔ 0 < v 1 := by
  rw [cutTurn_toSphereThree, toSphereThree_mem_upperHalf]
  simp [cutSpace_apply]

/-- The reflection in the cutting plane is the mirror. -/
theorem cutTurn_cutReflection (v : EuclideanSpace ℝ (Fin 3)) :
    cutTurn (toSphereThree (cutReflection v)) = mirror (cutTurn (toSphereThree v)) := by
  rw [cutTurn_toSphereThree, cutTurn_toSphereThree, cutSpace_cutReflection,
    toSphereThree_mirrorSpace]

end Canon.DoubleModel

end
