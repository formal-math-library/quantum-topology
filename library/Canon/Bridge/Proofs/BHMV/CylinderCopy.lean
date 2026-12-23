/-
Mapping cylinders in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.IntervalReparam
import Canon.Bridge.Proofs.Bordism.LinkedGluing
import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation

/-!
# Mapping cylinders in the two parts of the library

The mapping cylinder of a diffeomorphism `f` of surfaces is `[0, 1] × S'` read through `f` at the
incoming end in this library and `S × [0, 1]` left through `f⁻¹` in the other; the map
`(t, y) ↦ (f⁻¹ y, k t)` is an orientation-preserving diffeomorphism between them.  The collars of
the two parts of the library have different profiles, so `k` is a diffeomorphism of the segment which makes
them agree near the ends.

## Main results

* `BordismB.mappingCylinderCopyDiffeomorph`: the diffeomorphism.
* `BordismB.ExtendedBordismB.cylinder_isEquivalent_toLinked_mappingCylinder`,
  `BordismB.ExtendedBordismB.cylinder_isEquivalent_toLinked_cylinder`: the linked bordisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.OtherBridge

noncomputable section

namespace BordismB

variable {S S' : ClosedOrientedManifold 2} (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
  (hf : S.orientation.Preserves S'.orientation f)

/-- The copy of the mapping cylinder of `f`, onto `S × [0, 1]`. -/
def mappingCylinderCopyDiffeomorph :
    ((cylinder S').relabelIn f hf).toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      (S.carrier × Icc (0 : ℝ) 1) :=
  (((cylinder S').relabelIn f hf).toOtherDiffeomorph.symm.trans (cylinderDiffeomorph S')).trans
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (Icc (0 : ℝ) 1) S'.carrier ∞).trans
      (f.symm.prodCongr intervalReparam))

/-- It carries the orientation to that of `S × [0, 1]`. -/
theorem isOrientationPreserving_mappingCylinderCopyDiffeomorph :
    Canon.IsOrientationPreserving ((cylinder S').relabelIn f hf).toOther.orientation
      S.toOther.cylinderOrientation (mappingCylinderCopyDiffeomorph f hf) := by
  have e : (S.orientation.prod (Manifold.Orientation.icc 0 1)).toOther =
      S.toOther.cylinderOrientation := by
    rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_icc]
    rfl
  rw [← e]
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x => ?_
  let W := (cylinder S').relabelIn f hf
  have h₁ := (Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_collarHomeomorph_symm 1)
    (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation x)
  have h₂ := Manifold.ModelChange.preserves_equiv_symm
    (ψ := (Manifold.halfSpaceProdHomeomorph 2).toOpenPartialHomeomorph)
    (h := Manifold.chartAt_mem_source_halfSpaceProdHomeomorph 2 _)
    (Manifold.contMDiffOn_halfSpaceProdHomeomorph 2 1 _)
    (Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm 2 1 _)
    ((Manifold.Orientation.icc 0 1).prod S'.orientation) (W.toOtherDiffeomorph.symm x)
  have h₃ := (Manifold.Orientation.icc 0 1).preserves_prod_swap_of_even S'.orientation
    (by simp) (cylinderDiffeomorph S' (W.toOtherDiffeomorph.symm x))
  have hk : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1)
      intervalReparam := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_icc]
    exact isOrientationPreserving_intervalReparam
  have h₄ := Manifold.Orientation.Preserves.prodMap hf.diffeomorph_symm hk
    (f.symm.mdifferentiable (by simp)) (intervalReparam.mdifferentiable (by simp))
  let c := Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (Icc (0 : ℝ) 1) S'.carrier ∞
  let p := f.symm.prodCongr intervalReparam
  have h₁₂ : (OverCollarModel.orientation W.carrier W.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod S'.orientation)
      (cylinderDiffeomorph S' ∘ W.toOtherDiffeomorph.symm) x :=
    Manifold.Orientation.PreservesAt.comp (o' := W.orientation)
      (g := cylinderDiffeomorph S') (f := W.toOtherDiffeomorph.symm) h₂ h₁
      ((cylinderDiffeomorph S').mdifferentiable (by simp) _)
      (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
  have h₃₄ := (h₄ _).comp h₃ (p.mdifferentiable (by simp) _) (c.mdifferentiable (by simp) _)
  exact Manifold.Orientation.PreservesAt.comp (M := OverCollarModel W.carrier) (g := c.trans p)
    (f := W.toOtherDiffeomorph.symm.trans (cylinderDiffeomorph S')) h₃₄ h₁₂
    ((c.trans p).mdifferentiable (by simp) _)
    ((W.toOtherDiffeomorph.symm.trans (cylinderDiffeomorph S')).mdifferentiable (by simp) _)

/-- Near the incoming end it carries the collar to that of `S × [0, 1]`. -/
theorem mappingCylinderCopyDiffeomorph_inCollar (p : S.carrier × EuclideanHalfSpace 1)
    (hp : Manifold.halfLineCoord p.2 ≤ 1 / 16) :
    mappingCylinderCopyDiffeomorph f hf (((cylinder S').relabelIn f hf).toOther.inCollar p) =
      Canon.Manifold.cylinderCollarBot S.carrier p :=
  Prod.ext (f.symm_apply_apply p.1) (exists_intervalReparam.choose_spec.2.1 p.2 hp)

/-- Near the outgoing end it carries the collar to that of `S × [0, 1]`, left through `f⁻¹`. -/
theorem mappingCylinderCopyDiffeomorph_outCollar (p : S'.carrier × EuclideanHalfSpace 1)
    (hp : Manifold.halfLineCoord p.2 ≤ 1 / 16) :
    mappingCylinderCopyDiffeomorph f hf (((cylinder S').relabelIn f hf).toOther.outCollar p) =
      Canon.Manifold.cylinderCollarTop S.carrier (f.symm p.1, p.2) :=
  Prod.ext rfl (exists_intervalReparam.choose_spec.2.2 p.2 hp)

/-- Near the boundary the coordinate of a collar is small. -/
theorem eventually_halfLineCoord_le {X : Type} [TopologicalSpace X] (x : X) :
    ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), Manifold.halfLineCoord p.2 ≤ 1 / 16 :=
  ((Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
    continuousAt_const (by simp)).mono fun _ h => le_of_lt h

namespace ExtendedBordismB

/-- **The mapping cylinder without links** is the cylinder of the other part of the library. -/
theorem cylinder_isEquivalent_toLinked_mappingCylinder {M N : ExtendedSurface}
    (g : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hg : M.surface.orientation.Preserves N.surface.orientation g) :
    (Canon.LinkedBordism.cylinder (S := M.toOther) (T := N.toOther) g
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg)).IsEquivalent
      ((mappingCylinder g hg).toLinked ∅) := by
  refine isEquivalent_toLinked rfl (mappingCylinderCopyDiffeomorph g hg).symm
    (isOrientationPreserving_mappingCylinderCopyDiffeomorph g hg).symm_diffeomorph
    (fun x => (eventually_halfLineCoord_le x).mono fun p hp =>
      (mappingCylinderCopyDiffeomorph g hg).symm_apply_eq.2
        (mappingCylinderCopyDiffeomorph_inCollar g hg p hp).symm)
    (fun x => (eventually_halfLineCoord_le x).mono fun p hp =>
      (mappingCylinderCopyDiffeomorph g hg).symm_apply_eq.2
        (mappingCylinderCopyDiffeomorph_outCollar g hg p hp).symm)
    (b := fun i : Fin 0 => i.elim0) ?_ ?_ ?_
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  · rw [Skein.FramedLink.coe_empty, bandSet_fin_zero]
  · simp [Canon.LinkedBordism.cylinder, Canon.FramedLink.support, Canon.FramedLink.emptyLink,
      bandLink]

/-- **The cylinder over an extended surface** is that of the other part of the library. -/
theorem cylinder_isEquivalent_toLinked_cylinder (M : ExtendedSurface) :
    (Canon.LinkedBordism.cylinder (S := M.toOther) (T := M.toOther)
        (Diffeomorph.refl (𝓡 2) M.surface.carrier ∞)
        (Canon.isOrientationPreserving_id _)).IsEquivalent
      ((cylinder M.surface M.isLagrangian M.isLagrangian).toLinked ∅) := by
  have hr := M.surface.orientation.preserves_diffeomorph_refl
  refine (cylinder_isEquivalent_toLinked_mappingCylinder _ hr).trans
    (toLinked_isEquivalent (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.preserves_diffeomorph_refl _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ rfl ?_)
  exact (image_id _).symm

end ExtendedBordismB

end BordismB

end
