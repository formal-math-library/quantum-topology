import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Neg
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# Reflected decorated surfaces

The reflection of a decorated surface is the same surface with the opposite orientation, the same
base points, marked points, vectors and colours, the opposite signs, the same class and the same
Lagrangian. The meridian of a point changes its sense with the orientation and the sign, so the
class still gives the degrees of the colours.

## Main definitions

* `Canon.DecoratedSurface.reflect`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- The reflection of the plane in its first axis. -/
def planeFlip : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.piCongrRight fun i : Fin 2 ↦
    if i = 1 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm

lemma planeFlip_apply (q : EuclideanSpace ℝ (Fin 2)) : planeFlip q = !₂[q 0, -q 1] := by
  ext i; fin_cases i <;> simp [planeFlip]

lemma isOrientationReversing_planeFlip :
    IsOrientationReversing (standardOrientation 2) (standardOrientation 2) planeFlip := fun x ↦ by
  have hd : differential (𝓡 2) (𝓡 2) planeFlip x =
      (planeFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    mfderiv_eq_fderiv.trans planeFlip.fderiv
  rw [hd]
  refine (preservesOrientation_or_neg planeFlip.bijective _ _).resolve_left fun h ↦ ?_
  have := (preservesOrientation_self_iff_det_pos _ _).1 h
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two] at this
  simp [LinearMap.toMatrix_apply, planeFlip_apply] at this
  linarith

/-- The cup product form changes its sign with the orientation. -/
lemma ClosedOrientedManifold.cupForm_reverse (S : ClosedOrientedManifold 2) :
    S.reverse.cupForm = -S.cupForm := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  have hu := S.isRepresentedBy_representingCochain u
  have hv := S.isRepresentedBy_representingCochain v
  have hc := S.isFundamentalCycle_surfaceCycle
  rw [ClosedOrientedManifold.cupForm_eq_evalChain S.reverse hc.neg hu hv, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply, S.cupForm_eq_evalChain hc hu hv]

/-- The opposite orientation has the same Lagrangians. -/
lemma ClosedOrientedManifold.isLagrangian_reverse {S : ClosedOrientedManifold 2}
    {L : Submodule ℝ (RealFirstCohomology S.carrier)} (h : IsLagrangian S.cupForm L) :
    IsLagrangian S.reverse.cupForm L := by
  rw [cupForm_reverse]
  refine Eq.trans (Submodule.ext fun v ↦ ?_) h
  simp [LinearMap.BilinForm.mem_orthogonal_iff]

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A meridian for the opposite orientation, run backwards, is a meridian. -/
lemma isPointMeridian_reverse {S : ClosedOrientedManifold 2} {P : Set S.carrier} {p : S.carrier}
    {γ : C(Circle, ↥Pᶜ)} (h : IsPointMeridian S.reverse P p γ) :
    IsPointMeridian S P p (γ.comp ⟨fun w ↦ w⁻¹, continuous_inv⟩) := by
  obtain ⟨φ, hφ, hinj, hor, hP, h0, hw⟩ := h
  refine ⟨φ ∘ planeFlip, fun x ↦ (planeFlip.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hφ _),
    hinj.comp planeFlip.injective, ?_, fun x ↦ ?_, ?_, fun w ↦ ?_⟩
  · have h1 : IsOrientationPreserving (-standardOrientation 2) S.orientation φ := by
      have h2 := isOrientationPreserving_neg_neg_iff.2 hor
      rwa [show -S.reverse.orientation = S.orientation from neg_neg _] at h2
    exact h1.comp isOrientationReversing_planeFlip (fun x ↦ (hφ x).mdifferentiableAt (by simp))
      (planeFlip.toDiffeomorph.mdifferentiable (by simp))
  · exact (hP _).trans planeFlip.map_eq_zero_iff
  · rw [Function.comp_apply, map_zero, h0]
  · show (γ w⁻¹ : S.carrier) = φ (planeFlip _)
    rw [planeFlip_apply, hw]
    simp

/-- The reflection of a decorated surface: the opposite orientation and the opposite signs, with
the same points, vectors, colours, class and Lagrangian. -/
@[reducible]
def reflect (S : DecoratedSurface r) : DecoratedSurface r where
  surface := S.surface.reverse
  lagrangian := S.lagrangian
  isLagrangian := ClosedOrientedManifold.isLagrangian_reverse S.isLagrangian
  numComponents := S.numComponents
  basePoint := S.basePoint
  bijective_component := S.bijective_component
  numPoints := S.numPoints
  point := S.point
  vector_ne_zero := S.vector_ne_zero
  injective_point := S.injective_point
  point_ne_basePoint := S.point_ne_basePoint
  sign i := !S.sign i
  colour := S.colour
  omega := S.omega
  omega_meridian i γ hγ := by
    have h := S.omega_meridian i _ (isPointMeridian_reverse hγ)
    rw [loopHomologyClass_inv, map_neg] at h
    cases hs : S.sign i <;> simp only [hs] at h ⊢ <;>
      simpa only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, one_smul,
        neg_smul, neg_neg, smul_neg] using h

end DecoratedSurface

end Canon

end
