/-
The round pair of pants: the pair of pants read over the unit circle of the Euclidean plane.
-/
import Canon.Lemmas.Bordism.PantsPlacement
import Canon.Lemmas.Bordism.RoundDisc

/-!
# The round pair of pants

The pair of pants of the two-dimensional bordism category has its three ends parametrised by
the circle of complex numbers and is modelled in the complex plane.  This file reads its ends
over the sphere `S¹`, the unit circle of the Euclidean plane, and carries its planar model to
the Euclidean plane along `z ↦ (Re z, Im z)`.

## Main definitions

* `BordismB.roundPantsBordism`: the pair of pants as a bordism from `S¹ ⊔ S¹` to `S¹`.
* `BordismB.roundPantsVal`: its embedding in the Euclidean plane, onto the closed unit disc
  minus the open discs of radius `1 / 4` about `(-1 / 2, 0)` and `(1 / 2, 0)`.

## Main results

* `BordismB.isSmoothDomain_roundPantsVal`, `BordismB.preserves_roundPantsVal`,
  `BordismB.range_roundPantsVal`, `BordismB.roundPantsVal_inCollar_inl`,
  `BordismB.roundPantsVal_inCollar_inr`, `BordismB.roundPantsVal_outCollar`: the model.
* `BordismB.mk_roundPantsBordism`: its class is `BordismB.roundPants`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

/-- The identification `z ↦ (Re z, Im z)` carries a real number `a`, as a complex number, to the
point `(a, 0)`. -/
theorem complexToEuclidean_ofReal (a : ℝ) :
    Complex.orthonormalBasisOneI.repr (a : ℂ) =
      (EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

/-- The round pair of pants: the pair of pants of the bordism category with its three boundary
circles read as the unit circle of the Euclidean plane, a bordism from `S¹ ⊔ S¹` to `S¹`. -/
def roundPantsBordism :
    BordismB ((ClosedOrientedManifold.sphere 1).sum (ClosedOrientedManifold.sphere 1))
      (ClosedOrientedManifold.sphere 1) :=
  (pants.relabelIn
    (ClosedOrientedManifold.sumCongr circleSphereDiffeo.symm circleSphereDiffeo.symm)
    (ClosedOrientedManifold.preserves_sumCongr preserves_circleSphereDiffeo.diffeomorph_symm
      preserves_circleSphereDiffeo.diffeomorph_symm)).relabelOut
    circleSphereDiffeo preserves_circleSphereDiffeo

/-- The embedding of the round pair of pants in the Euclidean plane: the planar model of the
pair of pants with holes of radius `1 / 4` about `-1 / 2` and `1 / 2`, followed by
`z ↦ (Re z, Im z)`. -/
def roundPantsVal : roundPantsBordism.carrier → EuclideanSpace ℝ (Fin 2) :=
  fun x => Complex.orthonormalBasisOneI.repr
    (Classical.choose exists_isPlanarEmbedding_pants_quarter x)

/-- The embedding of the round pair of pants realises it as a smooth domain of the Euclidean
plane. -/
theorem isSmoothDomain_roundPantsVal : Manifold.IsSmoothDomain (𝓡∂ 2) roundPantsVal :=
  (Classical.choose_spec exists_isPlanarEmbedding_pants_quarter).1.isSmoothDomain
    |>.comp_continuousLinearEquiv Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The embedding of the round pair of pants in the Euclidean plane preserves orientation. -/
theorem preserves_roundPantsVal :
    roundPantsBordism.orientation.Preserves (Manifold.Orientation.euclidean 2) roundPantsVal := by
  intro x
  have h₀ := (Classical.choose_spec exists_isPlanarEmbedding_pants_quarter).1
  exact Manifold.Orientation.PreservesAt.comp (preserves_complexToEuclidean _) (h₀.preserves x)
    ((Complex.orthonormalBasisOneI.repr.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    (h₀.2.1.mdifferentiableAt (by simp))

/-- The image of the round pair of pants in the Euclidean plane is the closed unit disc minus the
open discs of radius `1 / 4` about `(-1 / 2, 0)` and `(1 / 2, 0)`. -/
theorem range_roundPantsVal :
    Set.range roundPantsVal = Metric.closedBall 0 1 \
      (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) := by
  have h₀ := (Classical.choose_spec exists_isPlanarEmbedding_pants_quarter).2.1
  have : Set.range roundPantsVal = Complex.orthonormalBasisOneI.repr ''
      Set.range (Classical.choose exists_isPlanarEmbedding_pants_quarter) := by
    rw [← Set.range_comp]
    rfl
  rw [this, h₀, Set.image_sdiff Complex.orthonormalBasisOneI.repr.injective, Set.image_union,
    LinearIsometryEquiv.image_closedBall, LinearIsometryEquiv.image_ball,
    LinearIsometryEquiv.image_ball, map_zero]
  have h1 : Complex.orthonormalBasisOneI.repr (-1 / 2 : ℂ) =
      (EuclideanSpace.single 0 (-(1 / 2)) : EuclideanSpace ℝ (Fin 2)) := by
    rw [← complexToEuclidean_ofReal]
    norm_num
  have h2 : Complex.orthonormalBasisOneI.repr (1 / 2 : ℂ) =
      (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 2)) := by
    rw [← complexToEuclidean_ofReal]
    norm_num
  rw [h1, h2]

/-- The first incoming circle of the round pair of pants goes to the circle about the first
hole by `z ↦ (-1 / 2, 0) + z / 4`. -/
theorem roundPantsVal_inCollar_inl (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    roundPantsVal (roundPantsBordism.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
      EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) := by
  have h₀ : Classical.choose exists_isPlanarEmbedding_pants_quarter
      (pants.inCollar (Manifold.halfLineMk 0, Sum.inl (spherePointCircle z))) =
      -1 / 2 + (spherePointCircle z : ℂ) / 4 :=
    (Classical.choose_spec exists_isPlanarEmbedding_pants_quarter).2.2.1 (spherePointCircle z)
  refine (congrArg Complex.orthonormalBasisOneI.repr h₀).trans ?_
  have h1 : (-1 / 2 + (spherePointCircle z : ℂ) / 4 : ℂ) =
      ((-(1 / 2) : ℝ) : ℂ) + (1 / 4 : ℝ) • (spherePointCircle z : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [h1, map_add, map_smul, complexToEuclidean_ofReal, coe_spherePointCircle,
    LinearIsometryEquiv.apply_symm_apply]

/-- The second incoming circle of the round pair of pants goes to the circle about the second
hole by `z ↦ (1 / 2, 0) + z / 4`. -/
theorem roundPantsVal_inCollar_inr (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    roundPantsVal (roundPantsBordism.inCollar (Manifold.halfLineMk 0, Sum.inr z)) =
      EuclideanSpace.single 0 (1 / 2) + (1 / 4 : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) := by
  have h₀ : Classical.choose exists_isPlanarEmbedding_pants_quarter
      (pants.inCollar (Manifold.halfLineMk 0, Sum.inr (spherePointCircle z))) =
      1 / 2 + (spherePointCircle z : ℂ) / 4 :=
    (Classical.choose_spec exists_isPlanarEmbedding_pants_quarter).2.2.2.1 (spherePointCircle z)
  refine (congrArg Complex.orthonormalBasisOneI.repr h₀).trans ?_
  have h1 : (1 / 2 + (spherePointCircle z : ℂ) / 4 : ℂ) =
      ((1 / 2 : ℝ) : ℂ) + (1 / 4 : ℝ) • (spherePointCircle z : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [h1, map_add, map_smul, complexToEuclidean_ofReal, coe_spherePointCircle,
    LinearIsometryEquiv.apply_symm_apply]

/-- The outgoing circle of the round pair of pants goes to the unit circle by the inclusion. -/
theorem roundPantsVal_outCollar (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    roundPantsVal (roundPantsBordism.outCollar (Manifold.halfLineMk 0, z)) = z := by
  have h₀ : Classical.choose exists_isPlanarEmbedding_pants_quarter
      (pants.outCollar (Manifold.halfLineMk 0, spherePointCircle z)) = (spherePointCircle z : ℂ) :=
    (Classical.choose_spec exists_isPlanarEmbedding_pants_quarter).2.2.2.2 (spherePointCircle z)
  refine (congrArg Complex.orthonormalBasisOneI.repr h₀).trans ?_
  rw [coe_spherePointCircle, LinearIsometryEquiv.apply_symm_apply]

/-- The class of the round pair of pants is the class of the pair of pants between the
identifications of the sphere `S¹` with the circle. -/
theorem mk_roundPantsBordism :
    (Hom.mk roundPantsBordism : ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
      ClosedOrientedManifold.sphere 1) = roundPants := by
  unfold roundPants roundPantsBordism
  rw [← Hom.mk_comp_ofDiffeo, ← Hom.ofDiffeo_comp_mk]
  have h : (circleSphereIso.inv ⊗ₘ circleSphereIso.inv) =
      Hom.ofDiffeo
        (ClosedOrientedManifold.sumCongr circleSphereDiffeo.symm circleSphereDiffeo.symm)
        (ClosedOrientedManifold.preserves_sumCongr preserves_circleSphereDiffeo.diffeomorph_symm
          preserves_circleSphereDiffeo.diffeomorph_symm) :=
    Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _
  rw [h]
  exact Category.assoc (obj := ClosedOrientedManifold 1) _ _ _

end BordismB
