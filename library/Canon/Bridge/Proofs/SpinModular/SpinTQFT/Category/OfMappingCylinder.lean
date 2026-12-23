/-
Product mapping cylinders of spin surfaces as spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderTracks
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordismCongr

/-!
# Product mapping cylinders as spin linked bordisms

A product mapping cylinder of a diffeomorphism of spin surfaces is, among the spin linked
bordisms, the cylinder of that diffeomorphism; in particular the diffeomorphism carries one spin
structure exactly to the other.

## Main results

* `BordismB.ExtendedSpinBordism.IsMappingCylinder.comap_push`
* `BordismB.ExtendedSpinBordism.IsMappingCylinder.cylinder_isEquivalent_toLinked`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T : BordismB.ExtendedSpinSurface}
  (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
  (hg : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation g)

/-- The plain cylinder onto the complement of the empty link of the mapping cylinder. -/
def copyBack : (plainCylinder g hg).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
    (BordismB.ExtendedBordismB.mappingCylinder (S := S.toExtendedSurface)
      (S' := T.toExtendedSurface) g hg).toLinkedEmpty.bordism.carrier :=
  (BordismB.mappingCylinderCopyDiffeomorph g hg).symm

theorem contMDiff_copyBack : ContMDiff (collarModel 2) (collarModel 2) 1 (copyBack g hg) :=
  (copyBack g hg).contMDiff.of_le (by simp)

theorem preserves_copyBack :
    (plainCylinder g hg).bordism.orientationB.Preserves
      (BordismB.ExtendedBordismB.mappingCylinder (S := S.toExtendedSurface)
        (S' := T.toExtendedSurface) g hg).toLinkedEmpty.bordism.orientationB (copyBack g hg) :=
  (_root_.Manifold.Orientation.preserves_toOther_iff _ _ _).1 (by
    rw [_root_.Manifold.Orientation.toOther_ofOther, _root_.Manifold.Orientation.toOther_ofOther]
    exact (BordismB.isOrientationPreserving_mappingCylinderCopyDiffeomorph g hg).symm_diffeomorph)

theorem copyBack_mem_linkFree :
    ∀ x ∈ (plainCylinder g hg).linkFree, copyBack g hg x ∈
      (BordismB.ExtendedBordismB.mappingCylinder (S := S.toExtendedSurface)
        (S' := T.toExtendedSurface) g hg).toLinkedEmpty.linkFree :=
  fun _ _ => BordismB.ExtendedBordismB.linkFree_toLinkedEmpty _ _

theorem copyBack_inCollar (x : S.toExtendedSurface.surface.carrier) :
    copyBack g hg ∘ (plainCylinder g hg).bordism.inCollar =ᶠ[𝓝 (x, 0)]
      (BordismB.ExtendedBordismB.mappingCylinder (S := S.toExtendedSurface)
        (S' := T.toExtendedSurface) g hg).toLinkedEmpty.bordism.inCollar :=
  (BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
    (BordismB.mappingCylinderCopyDiffeomorph g hg).symm_apply_eq.2
      (BordismB.mappingCylinderCopyDiffeomorph_inCollar g hg p hp).symm

theorem copyBack_outCollar (x : T.toExtendedSurface.surface.carrier) :
    copyBack g hg ∘ (plainCylinder g hg).bordism.outCollar =ᶠ[𝓝 (x, 0)]
      (BordismB.ExtendedBordismB.mappingCylinder (S := S.toExtendedSurface)
        (S' := T.toExtendedSurface) g hg).toLinkedEmpty.bordism.outCollar :=
  (BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
    (BordismB.mappingCylinderCopyDiffeomorph g hg).symm_apply_eq.2
      (BordismB.mappingCylinderCopyDiffeomorph_outCollar g hg p hp).symm

/-- The frames of the plain cylinder reach the cylinder over the target either way. -/
theorem backFrame_push_copyBack
    (a : _root_.Manifold.OrientedFrameBundle (plainCylinder g hg).freeOrientation) :
    (BordismB.ExtendedBordismB.mappingCylinder (S := S.toExtendedSurface)
        (S' := T.toExtendedSurface) g hg).backFrame
      (push (_root_.Manifold.Orientation.Preserves.opensMap (contMDiff_copyBack g hg)
          (copyBack_mem_linkFree g hg) fun x _ => preserves_copyBack g hg x)
        (_root_.Manifold.contMDiff_opensMap (contMDiff_copyBack g hg) (copyBack_mem_linkFree g hg))
        a) = pushCopy g hg a :=
  pushMap_pushMap _ (BordismB.ExtendedBordismB.preserves_freeBack _) (preserves_freeCopy g hg) _
    (BordismB.ExtendedBordismB.contMDiff_freeBack _) rfl BordismB.finrank_collarModel a

end Canon.SpinLinkedBordism

namespace BordismB.ExtendedSpinBordism.IsMappingCylinder

open Canon.SpinLinkedBordism

variable {S T : ExtendedSpinSurface} {W : ExtendedSpinBordism S T}
  {g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier}
  {hg : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation g}

/-- The diffeomorphism of a product mapping cylinder carries one spin structure to the other. -/
theorem comap_push (hW : W.IsMappingCylinder g hg) :
    T.spin.transport.comap (push hg (g.contMDiff.of_le (by simp))) = S.spin.transport := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := hW
  let W : ExtendedSpinBordism S T := ⟨ExtendedBordismB.mappingCylinder g hg, q, h₀, h₁⟩
  refine Eq.trans ?_ W.toLinked.restricts_in
  refine PathTransport.ext' fun {a b} γ => ?_
  refine (hq.toFun_cylinderFrame (γ.map (push hg (g.contMDiff.of_le (by simp))).continuous)
    (Path.refl (⟨0, by simp⟩ : Icc (0 : ℝ) 1))).symm.trans ?_
  refine q.transport.toFun_congr _ _ fun t => ?_
  refine (pushCopy_inFreeFrame g hg (γ t)).symm.trans
    ((backFrame_push_copyBack g hg _).symm.trans ?_)
  exact congrArg _ (Canon.SpinLinkedBordism.push_inFreeFrame (preserves_copyBack g hg)
    (contMDiff_copyBack g hg) (copyBack_mem_linkFree g hg) (copyBack_inCollar g hg) (γ t))

/-- **A product mapping cylinder is the cylinder of its diffeomorphism.** -/
theorem cylinder_isEquivalent_toLinked (hW : W.IsMappingCylinder g hg)
    (hσ : T.spin.transport.comap (push hg (g.contMDiff.of_le (by simp))) = S.spin.transport) :
    (Canon.SpinLinkedBordism.cylinder g hg hσ).IsEquivalent W.toLinked := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := hW
  have hP := Manifold.Orientation.Preserves.opensMap (contMDiff_copyBack g hg)
    (copyBack_mem_linkFree g hg) fun x _ => preserves_copyBack g hg x
  have hC := Manifold.contMDiff_opensMap (contMDiff_copyBack g hg) (copyBack_mem_linkFree g hg)
  let W : ExtendedSpinBordism S T := ⟨ExtendedBordismB.mappingCylinder g hg, q, h₀, h₁⟩
  let L := W.toLinked
  obtain ⟨u, hu, e⟩ := hq.exists_gauge two_pos (exists_isProductSpin T.spin).choose_spec
  refine ⟨rfl, copyBack g hg, copyBack_mem_linkFree g hg, preserves_copyBack g hg,
    copyBack_inCollar g hg, copyBack_outCollar g hg, ?_, ?_⟩
  · rw [show (Canon.SpinLinkedBordism.cylinder g hg hσ).link.support = ∅ from Canon.LinkedBordism.support_cylinder _ _,
      image_empty]
    exact (ExtendedBordismB.support_link_toLinkedEmpty _).symm
  · let q₁ : Manifold.RigidSpinStructure (plainCylinder g hg).freeOrientation :=
      (Canon.SpinLinkedBordism.cylinder g hg hσ).spin
    have h : q₁.IsPullback id (Manifold.RigidSpinStructure.comap hP hC L.spin)
        (plainCylinder g hg).freeEndFrames := by
      refine Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨u ∘ pushCopy g hg, ?_, ?_⟩
      · rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · exact (congrArg u (pushCopy_inFreeFrame g hg p)).trans (hu _)
        · exact (congrArg u (pushCopy_outFreeFrame g hg p)).trans (hu _)
      · refine Manifold.RigidSpinStructure.transport_injective ?_
        show PathTransport.comap (exists_isProductSpin T.spin).choose.transport (pushCopy g hg) = _
        rw [e, PathTransport.comap_gauge]
        refine congrArg (fun R : PathTransport _ ℤˣ => R.gauge (u ∘ pushCopy g hg)) ?_
        refine Eq.trans (congrArg q.transport.comap (ContinuousMap.ext fun a => ?_))
          (PathTransport.comap_comp q.transport (ExtendedBordismB.backFrame _) (push hP hC))
        exact (backFrame_push_copyBack g hg a).symm
    exact h.comp (Manifold.Orientation.Preserves.id _) hP hP contMDiff_id hC
      (Manifold.RigidSpinStructure.isPullback_comap hP hC L.spin) fun p _ => mem_univ _

end BordismB.ExtendedSpinBordism.IsMappingCylinder

end
