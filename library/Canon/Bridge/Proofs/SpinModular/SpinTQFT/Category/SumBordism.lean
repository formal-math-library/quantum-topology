/-
Disjoint unions of linked bordisms between disjoint unions of extended surfaces.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Basic
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport

/-!
# Disjoint unions over disjoint unions of surfaces

A disjoint union of extended surfaces read in the other part of the library has the points and charts of the
disjoint union there but an orientation equal to its orientation only by a proof.  So the disjoint
union of two linked bordisms is written again between the disjoint unions of this library, with
the same manifold, collars and link.

## Main definitions

* `Canon.Bordism.sumOver`, `Canon.LinkedBordism.sumOver`.

## Main results

* `Canon.LinkedBordism.support_sumOver`, `image_sumOver`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Canon

namespace Bordism

variable {S T S' T' : BordismB.ClosedOrientedManifold 2}

/-- The disjoint union of two bordisms, between the disjoint unions of this library. -/
def sumOver (W : Bordism S.toOther T.toOther) (W' : Bordism S'.toOther T'.toOther) :
    Bordism (S.sum S').toOther (T.sum T').toOther where
  carrier := (W.sum W').carrier
  orientation := (W.sum W').orientation
  inCollar := (W.sum W').inCollar
  outCollar := (W.sum W').outCollar
  isOpenEmbedding_inCollar := (W.sum W').isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := (W.sum W').isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := (W.sum W').isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := (W.sum W').isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := by
    show IsOrientationPreserving ((S.orientation.sum S'.orientation).toOther.prod _)
      (W.sum W').orientation (W.sum W').inCollar
    rw [BordismB.ClosedOrientedManifold.toOther_sum_orientation]
    exact (W.sum W').isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := by
    show IsOrientationReversing ((T.orientation.sum T'.orientation).toOther.prod _)
      (W.sum W').orientation (W.sum W').outCollar
    rw [BordismB.ClosedOrientedManifold.toOther_sum_orientation]
    exact (W.sum W').isOrientationReversing_outCollar
  disjoint_collars := (W.sum W').disjoint_collars
  boundary_eq := (W.sum W').boundary_eq

variable (W : Bordism S.toOther T.toOther) (W' : Bordism S'.toOther T'.toOther)

/-- The inclusion of the first part preserves orientation. -/
theorem preserves_sumOver_inl :
    W.orientationB.Preserves (W.sumOver W').orientationB Sum.inl :=
  (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (ManifoldOrientation.isOrientationPreserving_inl W.orientation W'.orientation)

/-- The inclusion of the second part preserves orientation. -/
theorem preserves_sumOver_inr :
    W'.orientationB.Preserves (W.sumOver W').orientationB Sum.inr :=
  (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (ManifoldOrientation.isOrientationPreserving_inr W.orientation W'.orientation)

theorem contMDiff_one_sumOver_inl :
    ContMDiff (collarModel 2) (collarModel 2) 1
      (Sum.inl : W.carrier → (W.sumOver W').carrier) :=
  ContMDiff.inl

theorem contMDiff_one_sumOver_inr :
    ContMDiff (collarModel 2) (collarModel 2) 1
      (Sum.inr : W'.carrier → (W.sumOver W').carrier) :=
  ContMDiff.inr

end Bordism

namespace LinkedBordism

variable {S T S' T' : BordismB.ExtendedSurface}

/-- The disjoint union of two linked bordisms, between the disjoint unions of this library. -/
def sumOver (M : LinkedBordism S.toOther T.toOther) (N : LinkedBordism S'.toOther T'.toOther) :
    LinkedBordism (S.sum S').toOther (T.sum T').toOther where
  bordism := M.bordism.sumOver N.bordism
  weight := M.weight + N.weight
  link := (M.sum N).link
  link_subset_interior := (M.sum N).link_subset_interior

variable (M : LinkedBordism S.toOther T.toOther) (N : LinkedBordism S'.toOther T'.toOther)

/-- The framed points of a disjoint union. -/
theorem support_sumOver : (M.sumOver N).link.support =
    tangentMap (collarModel 2) (collarModel 2)
        (Sum.inl : M.bordism.carrier → (M.sumOver N).bordism.carrier) '' M.link.support ∪
      tangentMap (collarModel 2) (collarModel 2)
        (Sum.inr : N.bordism.carrier → (M.sumOver N).bordism.carrier) '' N.link.support :=
  M.support_sum N

/-- The points of the link of a disjoint union. -/
theorem image_sumOver :
    (M.sumOver N).link.image = Sum.inl '' M.link.image ∪ Sum.inr '' N.link.image := by
  show Bundle.TotalSpace.proj '' (M.sumOver N).link.support = _
  rw [support_sumOver]
  refine (image_union _ _ _).trans (congrArg₂ _ ?_ ?_) <;>
    exact (image_image _ _ _).trans (Eq.symm (image_image _ Bundle.TotalSpace.proj _))

/-- The first inclusion meets the link in the first link. -/
theorem inl_mem_linkFree_sumOver_iff (x : M.bordism.carrier) :
    Sum.inl x ∈ (M.sumOver N).linkFree ↔ x ∈ M.linkFree :=
  not_congr ((Set.ext_iff.1 (M.image_sumOver N) _).trans ⟨by
    rintro (⟨a, ha, h⟩ | ⟨b, -, h⟩)
    · rwa [Sum.inl_injective h] at ha
    · exact absurd h Sum.inr_ne_inl, fun h => Or.inl ⟨x, h, rfl⟩⟩)

/-- The second inclusion meets the link in the second link. -/
theorem inr_mem_linkFree_sumOver_iff (x : N.bordism.carrier) :
    Sum.inr x ∈ (M.sumOver N).linkFree ↔ x ∈ N.linkFree :=
  not_congr ((Set.ext_iff.1 (M.image_sumOver N) _).trans ⟨by
    rintro (⟨a, -, h⟩ | ⟨b, hb, h⟩)
    · exact absurd h Sum.inl_ne_inr
    · rwa [Sum.inr_injective h] at hb, fun h => Or.inr ⟨x, h, rfl⟩⟩)

/-- The inclusion of the complement of the first link. -/
def sumInlFree : M.linkFree → (M.sumOver N).linkFree :=
  _root_.Manifold.opensMap (Sum.inl : M.bordism.carrier → (M.sumOver N).bordism.carrier)
    fun x hx => (M.inl_mem_linkFree_sumOver_iff N x).2 hx

/-- The inclusion of the complement of the second link. -/
def sumInrFree : N.linkFree → (M.sumOver N).linkFree :=
  _root_.Manifold.opensMap (Sum.inr : N.bordism.carrier → (M.sumOver N).bordism.carrier)
    fun x hx => (M.inr_mem_linkFree_sumOver_iff N x).2 hx

theorem preserves_sumInlFree :
    M.freeOrientation.Preserves (M.sumOver N).freeOrientation (M.sumInlFree N) :=
  _root_.Manifold.Orientation.Preserves.opensMap (M.bordism.contMDiff_one_sumOver_inl N.bordism)
    (fun x hx => (M.inl_mem_linkFree_sumOver_iff N x).2 hx)
    fun x _ => M.bordism.preserves_sumOver_inl N.bordism x

theorem preserves_sumInrFree :
    N.freeOrientation.Preserves (M.sumOver N).freeOrientation (M.sumInrFree N) :=
  _root_.Manifold.Orientation.Preserves.opensMap (M.bordism.contMDiff_one_sumOver_inr N.bordism)
    (fun x hx => (M.inr_mem_linkFree_sumOver_iff N x).2 hx)
    fun x _ => M.bordism.preserves_sumOver_inr N.bordism x

theorem contMDiff_sumInlFree : ContMDiff (collarModel 2) (collarModel 2) 1 (M.sumInlFree N) :=
  _root_.Manifold.contMDiff_opensMap (M.bordism.contMDiff_one_sumOver_inl N.bordism) _

theorem contMDiff_sumInrFree : ContMDiff (collarModel 2) (collarModel 2) 1 (M.sumInrFree N) :=
  _root_.Manifold.contMDiff_opensMap (M.bordism.contMDiff_one_sumOver_inr N.bordism) _

/-- The complement of the first link is a closed part. -/
theorem isClosedEmbedding_sumInlFree : Topology.IsClosedEmbedding (M.sumInlFree N) := by
  have h : Topology.IsEmbedding (M.sumInlFree N) :=
    Topology.IsEmbedding.inl.restrict fun x hx => (M.inl_mem_linkFree_sumOver_iff N x).2 hx
  refine ⟨h, ?_⟩
  rw [show range (M.sumInlFree N) = (fun y : (M.sumOver N).linkFree => y.1) ⁻¹' range
      (Sum.inl : M.bordism.carrier → (M.sumOver N).bordism.carrier) from
    Subset.antisymm (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩) fun y ⟨a, ha⟩ =>
      ⟨⟨a, (M.inl_mem_linkFree_sumOver_iff N a).1 (ha ▸ y.2)⟩, Subtype.ext ha⟩]
  exact (isClosed_range_inl (X := M.bordism.carrier) (Y := N.bordism.carrier)).preimage
    (continuous_subtype_val : Continuous fun y : (M.sumOver N).linkFree => y.1)

/-- The complement of the second link is a closed part. -/
theorem isClosedEmbedding_sumInrFree : Topology.IsClosedEmbedding (M.sumInrFree N) := by
  have h : Topology.IsEmbedding (M.sumInrFree N) :=
    Topology.IsEmbedding.inr.restrict fun x hx => (M.inr_mem_linkFree_sumOver_iff N x).2 hx
  refine ⟨h, ?_⟩
  rw [show range (M.sumInrFree N) = (fun y : (M.sumOver N).linkFree => y.1) ⁻¹' range
      (Sum.inr : N.bordism.carrier → (M.sumOver N).bordism.carrier) from
    Subset.antisymm (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩) fun y ⟨a, ha⟩ =>
      ⟨⟨a, (M.inr_mem_linkFree_sumOver_iff N a).1 (ha ▸ y.2)⟩, Subtype.ext ha⟩]
  exact (isClosed_range_inr (X := M.bordism.carrier) (Y := N.bordism.carrier)).preimage
    (continuous_subtype_val : Continuous fun y : (M.sumOver N).linkFree => y.1)

/-- The two complements cover the complement of the link. -/
theorem range_sumInlFree_union : range (M.sumInlFree N) ∪ range (M.sumInrFree N) = univ :=
  eq_univ_of_forall fun y => by
    obtain ⟨a | b, h⟩ := y
    · exact Or.inl ⟨⟨a, (M.inl_mem_linkFree_sumOver_iff N a).1 h⟩, rfl⟩
    · exact Or.inr ⟨⟨b, (M.inr_mem_linkFree_sumOver_iff N b).1 h⟩, rfl⟩

/-- The two complements are disjoint. -/
theorem range_sumInlFree_inter : range (M.sumInlFree N) ∩ range (M.sumInrFree N) = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ =>
    Sum.inl_ne_inr (congrArg Subtype.val (ha.trans hb.symm))

end LinkedBordism

end Canon

end
