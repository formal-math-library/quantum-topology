/-
The cylinder over a surface as a product with the surface first.
-/
import Canon.Bordism.Cylinder
import Canon.Bridge.Proofs.BHMV.IntervalReparam
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The cylinder over a surface with the surface first

The cylinder over a surface, read in the collared model, is the product of the surface and the
segment with its orientation and its collars, up to the change of time that makes the profiles
of the collars agree.

## Main definitions

* `DGGPR.Spanning.productCylinder`: the product with the surface first, as a collared bordism.
* `DGGPR.Spanning.cylinderSwap`, `DGGPR.Spanning.cylinderPair`: the diffeomorphisms to the
  cylinder.

## Main results

* `DGGPR.Spanning.isOrientationPreserving_cylinderPair`.
* `DGGPR.Spanning.cylinderPair_inCollar`, `DGGPR.Spanning.cylinderPair_outCollar`.
-/

open scoped Manifold ContDiff
open Set BordismB

noncomputable section

namespace DGGPR.Spanning

variable (F : ClosedOrientedManifold 2)

/-- The product with the surface first, as a bordism of the collared model. -/
abbrev productCylinder : Canon.Bordism F.toOther F.toOther :=
  Canon.Bordism.cylinder (Diffeomorph.refl (𝓡 2) F.toOther.carrier ∞)
    (Canon.isOrientationPreserving_id F.toOther.orientation)

/-- The point over `x` at time `t` of the cylinder, the time reparametrised so that the collars
of the product are carried to those of the cylinder near the ends. -/
def cylinderSwap :
    (F.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮Canon.collarModel 2, 𝓡∂ (2 + 1)⟯ (cylinder F).carrier :=
  (Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) F.carrier (Icc (0 : ℝ) 1) ∞).trans
    ((intervalReparam.symm.prodCongr (Diffeomorph.refl (𝓡 2) F.carrier ∞)).trans
      (cylinderDiffeomorph F).symm)

theorem cylinderSwap_apply (p : F.carrier × Icc (0 : ℝ) 1) :
    cylinderSwap F p = (cylinderDiffeomorph F).symm (intervalReparam.symm p.2, p.1) :=
  rfl

/-- The point over `x` at time `t` of the cylinder in the collared model. -/
def cylinderPair :
    (F.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      (cylinder F).toOther.carrier :=
  (cylinderSwap F).trans (cylinder F).toOtherDiffeomorph

/-- The product with the surface first has the orientation of the cylinder. -/
theorem isOrientationPreserving_cylinderPair :
    Canon.IsOrientationPreserving F.toOther.cylinderOrientation (cylinder F).toOther.orientation
      (cylinderPair F) := by
  rw [show F.toOther.cylinderOrientation =
      (F.orientation.prod (Manifold.Orientation.icc 0 1)).toOther by
    rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_icc]; rfl]
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x => ?_
  have hk : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1)
      intervalReparam.symm := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_icc]
    exact isOrientationPreserving_intervalReparam.symm_diffeomorph
  let c := Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) F.carrier (Icc (0 : ℝ) 1) ∞
  let k := intervalReparam.symm.prodCongr (Diffeomorph.refl (𝓡 2) F.carrier ∞)
  refine ((Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) (cylinder F).orientation) _).comp ?_
    ((cylinder F).toOtherDiffeomorph.mdifferentiable (by simp) _)
    ((cylinderSwap F).mdifferentiable (by simp) _)
  exact ((Manifold.ModelChange.preserves_equiv
      (Manifold.contMDiffOn_halfSpaceProdHomeomorph 2 1 _)
      (Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm 2 1 _)
      ((Manifold.Orientation.icc 0 1).prod F.orientation)) _).comp
    ((hk.prodMap (fun y => F.orientation.preservesAt_id y)
        (intervalReparam.symm.mdifferentiable (by simp)) mdifferentiable_id (c x)).comp
      (F.orientation.preserves_prod_swap_of_even (Manifold.Orientation.icc 0 1) (by simp) x)
      (k.mdifferentiable (by simp) _) (c.mdifferentiable (by simp) _))
    ((cylinderDiffeomorph F).symm.mdifferentiable (by simp) _)
    ((c.trans k).mdifferentiable (by simp) _)

/-- The incoming collars agree near the end. -/
theorem cylinderPair_inCollar (p : F.toOther.Collar) (hp : Manifold.halfLineCoord p.2 ≤ 1 / 16) :
    cylinderPair F ((productCylinder F).inCollar p) = (cylinder F).toOther.inCollar p := by
  show (cylinder F).toOtherDiffeomorph (cylinderSwap F ((productCylinder F).inCollar p)) =
    (cylinder F).toOtherDiffeomorph ((cylinder F).inCollar p.swap)
  congr 1
  exact Prod.ext (intervalReparam.symm_apply_eq.2
    (exists_intervalReparam.choose_spec.2.1 p.2 hp).symm) rfl

/-- The outgoing collars agree near the end. -/
theorem cylinderPair_outCollar (p : F.toOther.Collar) (hp : Manifold.halfLineCoord p.2 ≤ 1 / 16) :
    cylinderPair F ((productCylinder F).outCollar p) = (cylinder F).toOther.outCollar p := by
  show (cylinder F).toOtherDiffeomorph (cylinderSwap F ((productCylinder F).outCollar p)) =
    (cylinder F).toOtherDiffeomorph ((cylinder F).outCollar p.swap)
  congr 1
  exact Prod.ext (intervalReparam.symm_apply_eq.2
    (exists_intervalReparam.choose_spec.2.2 p.2 hp).symm) rfl

end DGGPR.Spanning

end
