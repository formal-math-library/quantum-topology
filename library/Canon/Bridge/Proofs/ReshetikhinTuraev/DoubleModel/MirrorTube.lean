/-
The reflected tubes of a half presentation.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.HalfPresentation
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Bands

/-!
# Reflected tubes

The tubes of a half presentation reflected in the cutting plane, their cores run backwards, are
positive tubes about the reflected link run backwards, with its framing numbers; the gluing map of
the double takes them to the inner tubes in the second copy.

## Main definitions

* `Canon.DoubleModel.cutReflectionEquiv`, `Canon.DoubleModel.HalfPresentation.mirrorTube`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open SolidTorus (coverManifoldOrientation)
open Link (tubeCover)

/-- The reflection in the cutting plane, as a linear equivalence. -/
def cutReflectionEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := cutReflection
      invFun := cutReflection
      map_add' := fun v w => by ext i; fin_cases i <;> simp [cutReflection, add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp [cutReflection]
      left_inv := cutReflection_cutReflection
      right_inv := cutReflection_cutReflection }

/-- The reflection equivalence is the reflection as a map. -/
theorem coe_cutReflectionEquiv : ⇑cutReflectionEquiv = cutReflection := rfl

/-- The reflection reverses orientation. -/
theorem preservesOrientationAt_cutReflection (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (-standardOrientation 3) (standardOrientation 3) cutReflection v := by
  have e : (ManifoldOrientation.ofVectorSpace (-euclideanOrientation 3) :
      ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = -standardOrientation 3 := by
    ext x; rfl
  rw [← e]
  refine preservesOrientationAt_neg_standard_of_det_neg ?_
  rw [← coe_cutReflectionEquiv, cutReflectionEquiv.fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, coe_cutReflectionEquiv, cutReflection]

namespace HalfPresentation

variable {g : ℕ} {x : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)}
  (P : HalfPresentation x)

/-- The reflected tubes, their cores run backwards. -/
def mirrorTube (i : Fin P.link.numComponents) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  cutReflection (P.tube i (-p.1, p.2))

/-- The tubes of a half presentation form a tube system. -/
theorem isTubeSystem_tube : IsTubeSystem P.tube where
  isLocalDiffeomorph i p :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (P.tubes.smooth i).contMDiff.contMDiffOn
      (mem_univ p) (by rw [mfderiv_eq_fderiv]; exact P.tubes.deriv_bijective i p)
  periodic := P.tubes.periodic
  eq_imp := P.tubes.eq_imp

/-- The reflected tubes form a tube system. -/
theorem isTubeSystem_mirrorTube : IsTubeSystem P.mirrorTube := by
  have h : IsTubeSystem fun i => P.tube i ∘ coreReflection :=
    P.isTubeSystem_tube.comp_reflection (fun _ => coreReflection) fun _ => .inr (.inl rfl)
  exact h.comp (U := univ) (fun _ _ => mem_univ _)
    (fun v _ => cutReflectionEquiv.toDiffeomorph.isLocalDiffeomorph v)
    cutReflectionEquiv.injective.injOn

/-- The reflected tubes are about the reflected link. -/
theorem isOpenTubeFamily_mirrorTube :
    P.link.cutMirror.toLink.IsOpenTubeFamily P.mirrorTube where
  smooth := P.isTubeSystem_mirrorTube.contDiff
  periodic := P.isTubeSystem_mirrorTube.periodic
  deriv_bijective := P.isTubeSystem_mirrorTube.bijective_fderiv
  eq_imp := P.isTubeSystem_mirrorTube.eq_imp
  core i t := by
    exact (congrArg cutReflection (P.tubes.core i (-t))).trans
      (P.link.cutMirror_curve i t).symm

/-- The reflected tubes have the velocities of the reflected framing. -/
theorem tubeVector_mirrorTube (i : Fin P.link.numComponents) (t : ℝ) :
    Link.tubeVector (L := P.link.cutMirror.toLink) P.mirrorTube i t =
      P.link.cutMirror.framing i t := by
  refine (show _ = cutReflection (Link.tubeVector P.tube i (-t)) from ?_).trans
    ((congrArg cutReflection (P.framing_eq i (-t))).symm.trans (P.link.cutMirror_framing i t).symm)
  show fderiv ℝ (P.mirrorTube i) (t, 0) (0, 1) = _
  have h1 : HasFDerivAt (P.mirrorTube i)
      ((cutReflectionEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((fderiv ℝ (P.tube i) (-t, 0)).comp (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ))) (t, 0) :=
    cutReflectionEquiv.hasFDerivAt.comp (f := fun q => P.tube i (coreReflection q)) (t, 0)
      ((((P.tubes.smooth i).differentiable (by simp) (-t, 0)).hasFDerivAt).comp
        (f := ⇑coreReflection)
        (t, 0) coreReflection.hasFDerivAt)
  rw [h1.fderiv]
  show cutReflection (fderiv ℝ (P.tube i) (-t, 0) (-0, 1)) = _
  rw [neg_zero]
  rfl

/-- The reflected tubes have the framing numbers of the reflected link. -/
theorem hasTubeFramings_mirrorTube :
    P.link.cutMirror.toLink.HasTubeFramings P.mirrorTube P.link.cutMirror.framingNumber :=
  Link.hasTubeFramings_of_hasPushOffLinking P.isOpenTubeFamily_mirrorTube fun i => by
    rw [show Link.tubeVector (L := P.link.cutMirror.toLink) P.mirrorTube i =
      P.link.cutMirror.framing i from funext (P.tubeVector_mirrorTube i)]
    exact P.link.cutMirror.hasPushOffLinking_framingNumber i

/-- The reflected tubes are positive. -/
theorem preservesOrientationAt_mirrorTube (i : Fin P.link.numComponents) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (P.mirrorTube i) p := by
  have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P.tube i) q := fun q =>
    ((P.tubes.smooth i).differentiable (by simp) q).mdifferentiableAt
  have h1 : PreservesOrientationAt coverManifoldOrientation (-standardOrientation 3)
      (P.tube i ∘ coreReflection) p :=
    (preservesOrientationAt_neg_neg_iff.2 (P.positive i _)).comp
      (preservesOrientationAt_neg_cover det_coreReflection_neg p) (hd _)
      (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  exact (preservesOrientationAt_cutReflection _).comp (f := P.tube i ∘ coreReflection) h1
    cutReflectionEquiv.differentiableAt.mdifferentiableAt
    ((hd _).comp _ (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt)

/-- The gluing map carries the reflected tubes to the inner ones of the second copy. -/
theorem cutPoint_mirrorTube (i : Fin P.link.numComponents) (p : ℝ × ℂ) :
    cutTurn (toSphereThree (P.mirrorTube i p)) ∈ offCircles g ∧
      cutPoint g (toSphereThree (P.mirrorTube i p)) =
        lowerCopy g (P.innerTube i (tubeCover (-p.1, p.2))) :=
  cutPoint_cutReflection (P.mem_offCircles i _) (P.cutPoint_tube i _)

end HalfPresentation

end Canon.DoubleModel

end
