/-
The product spin structure on the cylinder of the identity, as a spin linked bordism.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Vertical

/-!
# Product cylinders

A spin structure on the cylinder of the identity is a product when, along vertical frames, it is
that of the surface.  There is one, and one only up to a change of marks that fixes the frames of
the ends; it is the identity of a spin surface.

## Main definitions

* `Canon.SpinLinkedBordism.IsProductCylinder q`: the product condition.
* `Canon.SpinLinkedBordism.idCylinder S`: the cylinder of the identity with a product structure.

## Main results

* `Canon.SpinLinkedBordism.IsProductCylinder.isPullback_id`: uniqueness.
* `Canon.SpinLinkedBordism.idCylinder_isEquivalent`: the criterion for equivalence with it.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

variable (P : ClosedOrientedManifold 2)

/-- The exchange of the factors back preserves the orientation of the cylinder. -/
theorem preserves_cylinder_swap :
    (Manifold.Orientation.ofOther P.toOther.cylinderOrientation).Preserves
      ((Manifold.Orientation.icc (0 : ℝ) 1).prod P.orientation) Prod.swap := by
  rw [ofOther_cylinderOrientation]
  exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp)

/-- The map from the surface times the segment onto the cylinder, the segment first. -/
def toCylinder : P.carrier × Icc (0 : ℝ) 1 → (cylinder P).carrier :=
  fun x => (cylinderDiffeomorph P).symm x.swap

/-- The map from the cylinder back. -/
def ofCylinder : (cylinder P).carrier → P.carrier × Icc (0 : ℝ) 1 :=
  fun x => (cylinderDiffeomorph P x).swap

theorem contMDiff_toCylinder : ContMDiff (Canon.collarModel 2) (𝓡∂ (2 + 1)) 1 (toCylinder P) :=
  ((cylinderDiffeomorph P).symm.contMDiff.of_le (by simp)).comp
    (contMDiff_snd.prodMk contMDiff_fst)

theorem contMDiff_ofCylinder : ContMDiff (𝓡∂ (2 + 1)) (Canon.collarModel 2) 1 (ofCylinder P) :=
  ContMDiff.comp (g := Prod.swap) (I' := (𝓡∂ 1).prod (𝓡 2)) (M' := Icc (0 : ℝ) 1 × P.carrier) (contMDiff_snd.prodMk contMDiff_fst)
    ((cylinderDiffeomorph P).contMDiff.of_le (by simp))

theorem preserves_toCylinder :
    (Manifold.Orientation.ofOther P.toOther.cylinderOrientation).Preserves (cylinder P).orientation
      (toCylinder P) := fun x =>
  (preserves_cylinderDiffeomorph_symm P _).comp (preserves_cylinder_swap P x)
    ((cylinderDiffeomorph P).symm.mdifferentiable (by simp) _)
    ((contMDiff_snd.prodMk contMDiff_fst).mdifferentiable (n := 1) one_ne_zero x)

theorem preserves_ofCylinder :
    (cylinder P).orientation.Preserves (Manifold.Orientation.ofOther P.toOther.cylinderOrientation)
      (ofCylinder P) := fun x =>
  (preserves_swap_cylinder P _).comp
    (preserves_cylinderDiffeomorph P x)
    ((show ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (Canon.collarModel 2) 1
      (Prod.swap : Icc (0 : ℝ) 1 × P.carrier → P.carrier × Icc (0 : ℝ) 1) from
        contMDiff_snd.prodMk contMDiff_fst).mdifferentiable one_ne_zero _)
    ((cylinderDiffeomorph P).mdifferentiable (by simp) x)

/-- The vertical frames go to the adapted frames of the cylinder. -/
theorem pushMap_toCylinder_verticalFrame
    (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle P.orientation) :
    pushMap (preserves_toCylinder P) (contMDiff_toCylinder P) finrank_collarModel
      (verticalFrame P z) = cylinderFrame P z :=
  pushMap_pushMap (preserves_swap_cylinder P) (preserves_toCylinder P)
    (preserves_cylinderDiffeomorph_symm P) (contMDiff_snd.prodMk contMDiff_fst)
    (contMDiff_toCylinder P) Canon.Bordism.finrank_collar_eq finrank_collarModel _

/-- The adapted frames of the cylinder come back to the vertical frames. -/
theorem pushMap_ofCylinder_cylinderFrame
    (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle P.orientation) :
    pushMap (preserves_ofCylinder P) (contMDiff_ofCylinder P) finrank_collarModel.symm
      (cylinderFrame P z) = verticalFrame P z := by
  have e : ofCylinder P ∘ (cylinderDiffeomorph P).symm = Prod.swap :=
    funext fun x => congrArg Prod.swap ((cylinderDiffeomorph P).apply_symm_apply x)
  refine (pushMap_pushMap (preserves_cylinderDiffeomorph_symm P) (preserves_ofCylinder P)
    (e.symm ▸ preserves_swap_cylinder P) ((cylinderDiffeomorph P).symm.contMDiff.of_le (by simp))
    (contMDiff_ofCylinder P) finrank_prod_eq finrank_collarModel.symm _).trans ?_
  exact DFunLike.congr_fun (pushMap_congr e _ (preserves_swap_cylinder P) _
    (contMDiff_snd.prodMk contMDiff_fst) _) _

end BordismB

namespace Canon.SpinLinkedBordism

open LinkedBordism (unitCylinder verticalFreeFrame)

variable {S : BordismB.ExtendedSpinSurface}

/-- Along the vertical frames the structure is that of the surface. -/
def IsProductCylinder (q : _root_.Manifold.RigidSpinStructure
    (unitCylinder S.toExtendedSurface).freeOrientation) : Prop :=
  q.transport.comap (verticalFreeFrame S.toExtendedSurface) =
    S.spin.transport.comap ⟨Prod.snd, continuous_snd⟩

/-- The inclusion of the complement of the empty link, into the cylinder. -/
def toAdapted (S : BordismB.ExtendedSurface) :
    (unitCylinder S).linkFree → (BordismB.cylinder S.surface).carrier :=
  fun x => BordismB.toCylinder S.surface x.1

theorem contMDiff_toAdapted (S : BordismB.ExtendedSurface) :
    ContMDiff (collarModel 2) (𝓡∂ (2 + 1)) 1 (toAdapted S) :=
  (BordismB.contMDiff_toCylinder S.surface).comp
    (contMDiff_subtype_val (I := collarModel 2) (n := 1) (U := (unitCylinder S).linkFree))

theorem preserves_toAdapted (S : BordismB.ExtendedSurface) :
    (unitCylinder S).freeOrientation.Preserves (BordismB.cylinder S.surface).orientation
      (toAdapted S) := fun x =>
  (BordismB.preserves_toCylinder S.surface _).comp
    ((unitCylinder S).bordism.orientationB.restrictOpens_preserves (unitCylinder S).linkFree x)
    ((BordismB.contMDiff_toCylinder S.surface).mdifferentiable one_ne_zero _)
    ((contMDiff_subtype_val (I := collarModel 2) (n := 1)
      (U := (unitCylinder S).linkFree)).mdifferentiable one_ne_zero _)

/-- The map of the cylinder onto the complement of the empty link. -/
def ofAdapted (S : BordismB.ExtendedSurface) :
    (BordismB.cylinder S.surface).carrier → (unitCylinder S).linkFree :=
  fun x => ⟨BordismB.ofCylinder S.surface x, LinkedBordism.mem_linkFree_unitCylinder S _⟩

theorem contMDiff_ofAdapted (S : BordismB.ExtendedSurface) :
    ContMDiff (𝓡∂ (2 + 1)) (collarModel 2) 1 (ofAdapted S) := fun x =>
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp (𝓡∂ (2 + 1)) (collarModel 2) 1) (ofAdapted S) ..).1
    (BordismB.contMDiff_ofCylinder S.surface x)

theorem preserves_ofAdapted (S : BordismB.ExtendedSurface) :
    (BordismB.cylinder S.surface).orientation.Preserves (unitCylinder S).freeOrientation
      (ofAdapted S) := fun x => by
  obtain ⟨A, hA, hAo⟩ := BordismB.preserves_ofCylinder S.surface x
  refine ⟨A, fun v => ?_, hAo⟩
  refine (hA v).trans ((DFunLike.congr_fun (mfderiv_comp x
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero (ofAdapted S x))
    ((contMDiff_ofAdapted S).mdifferentiable one_ne_zero x)) v).trans ?_)
  rw [_root_.Manifold.mfderiv_opens_subtype_val]
  rfl

theorem pushMap_toAdapted_verticalFreeFrame (S : BordismB.ExtendedSurface)
    (z : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    pushMap (preserves_toAdapted S) (contMDiff_toAdapted S) BordismB.finrank_collarModel
      (verticalFreeFrame S z) = BordismB.cylinderFrame S.surface z := by
  refine Eq.trans (pushMap_pushMap ((unitCylinder S).bordism.orientationB.restrictOpens_preserves _)
    (BordismB.preserves_toCylinder S.surface) (preserves_toAdapted S) contMDiff_subtype_val
    (BordismB.contMDiff_toCylinder S.surface) rfl BordismB.finrank_collarModel _).symm ?_
  exact (congrArg _ (push_toPart (BordismB.verticalFrame S.surface) _ z)).trans
    (BordismB.pushMap_toCylinder_verticalFrame S.surface z)

theorem pushMap_ofAdapted_cylinderFrame (S : BordismB.ExtendedSurface)
    (z : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    pushMap (preserves_ofAdapted S) (contMDiff_ofAdapted S) BordismB.finrank_collarModel.symm
      (BordismB.cylinderFrame S.surface z) = verticalFreeFrame S z := by
  refine (isEmbedding_push_val _ (unitCylinder S).linkFree).injective ?_
  refine (pushMap_pushMap (preserves_ofAdapted S)
    ((unitCylinder S).bordism.orientationB.restrictOpens_preserves _)
    (BordismB.preserves_ofCylinder S.surface) (contMDiff_ofAdapted S) contMDiff_subtype_val
    BordismB.finrank_collarModel.symm rfl _).trans ?_
  exact (BordismB.pushMap_ofCylinder_cylinderFrame S.surface z).trans
    (push_toPart (BordismB.verticalFrame S.surface) _ z).symm

/-- **There is a product structure.** -/
theorem exists_isProductCylinder (S : BordismB.ExtendedSpinSurface) :
    ∃ q, IsProductCylinder (S := S) q := by
  obtain ⟨q, hq⟩ := BordismB.exists_isProductSpin S.spin
  refine ⟨q.comapModel (preserves_toAdapted S.toExtendedSurface)
    (contMDiff_toAdapted S.toExtendedSurface) BordismB.finrank_collarModel,
    PathTransport.ext' fun {a b} γ => ?_⟩
  show q.toFun _ = S.spin.toFun _
  refine (q.transport.toFun_congr _ (((γ.map continuous_fst).prod (γ.map continuous_snd)).map
    (BordismB.cylinderFrame S.toExtendedSurface.surface).continuous) fun t => ?_).trans
    (hq.toFun_cylinderFrame _ _)
  exact pushMap_toAdapted_verticalFreeFrame S.toExtendedSurface (γ t)

namespace IsProductCylinder

variable {q q' : _root_.Manifold.RigidSpinStructure
  (unitCylinder S.toExtendedSurface).freeOrientation}

/-- A product restricts at each time to the structure of the surface. -/
theorem comap_verticalFreeFrame_prodMk (h : IsProductCylinder q) (t : Icc (0 : ℝ) 1) :
    q.transport.comap ((verticalFreeFrame S.toExtendedSurface).comp
      ⟨fun p => (t, p), continuous_const.prodMk continuous_id⟩) = S.spin.transport := by
  rw [PathTransport.comap_comp, h, ← PathTransport.comap_comp]
  rfl

theorem restricts_in (h : IsProductCylinder q) :
    q.transport.comap (unitCylinder S.toExtendedSurface).inFreeFrame = S.spin.transport :=
  Eq.trans (congrArg _ (ContinuousMap.ext fun p =>
    LinkedBordism.inFreeFrame_unitCylinder S.toExtendedSurface p))
    (h.comap_verticalFreeFrame_prodMk 0)

theorem restricts_out (h : IsProductCylinder q) :
    q.transport.comap (unitCylinder S.toExtendedSurface).outFreeFrame = S.spin.transport :=
  Eq.trans (congrArg _ (ContinuousMap.ext fun p =>
    LinkedBordism.outFreeFrame_unitCylinder S.toExtendedSurface p))
    (h.comap_verticalFreeFrame_prodMk 1)

/-- Carried to the cylinder, a product is a product. -/
theorem isProductSpin (h : IsProductCylinder q) :
    BordismB.IsProductSpin S.spin (q.comapModel (preserves_ofAdapted S.toExtendedSurface)
      (contMDiff_ofAdapted S.toExtendedSurface) BordismB.finrank_collarModel.symm) := by
  intro a b γ' c d γ hγ
  let θ : Path (BordismB.cylinderDiffeomorph _ a.1.1).1 (BordismB.cylinderDiffeomorph _ b.1.1).1 :=
    γ'.map (continuous_fst.comp ((BordismB.cylinderDiffeomorph
      S.toExtendedSurface.surface).continuous.comp (proj.continuous)))
  have e : ∀ t, γ' t = BordismB.cylinderFrame _ (θ t, γ t) := fun t =>
    BordismB.eq_cylinderFrame (hγ t)
  show q.transport.toFun _ = S.spin.toFun γ
  refine (q.transport.toFun_congr _ ((θ.prod γ).map
    (verticalFreeFrame S.toExtendedSurface).continuous) fun t => ?_).trans ?_
  · show pushMap (preserves_ofAdapted S.toExtendedSurface)
      (contMDiff_ofAdapted S.toExtendedSurface) BordismB.finrank_collarModel.symm (γ' t) =
        verticalFreeFrame S.toExtendedSurface (θ t, γ t)
    rw [e t]
    exact pushMap_ofAdapted_cylinderFrame S.toExtendedSurface _
  · exact congrArg (fun T : PathTransport _ ℤˣ => T.toFun (θ.prod γ)) h

/-- **Two products differ by a change of marks fixing the frames of the ends.** -/
theorem isPullback_id (h : IsProductCylinder q) (h' : IsProductCylinder q') :
    q'.IsPullback id q (unitCylinder S.toExtendedSurface).freeEndFrames := by
  obtain ⟨u, hu, e⟩ := h.isProductSpin.exists_gauge two_pos h'.isProductSpin
  let Φ := pushMap (preserves_toAdapted S.toExtendedSurface)
    (contMDiff_toAdapted S.toExtendedSurface) BordismB.finrank_collarModel
  refine _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨u ∘ Φ, ?_, ?_⟩
  · rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [LinkedBordism.inFreeFrame_unitCylinder]
      exact (congrArg u (pushMap_toAdapted_verticalFreeFrame _ _)).trans (hu _)
    · rw [LinkedBordism.outFreeFrame_unitCylinder]
      exact (congrArg u (pushMap_toAdapted_verticalFreeFrame _ _)).trans (hu _)
  · have hid : ∀ T : PathTransport _ ℤˣ, ((T.comap (pushMap
        (preserves_ofAdapted S.toExtendedSurface) (contMDiff_ofAdapted S.toExtendedSurface)
        BordismB.finrank_collarModel.symm)).comap Φ) = T := fun T => by
      rw [← PathTransport.comap_comp]
      refine (congrArg T.comap (ContinuousMap.ext fun p => ?_)).trans
        (show T.comap (ContinuousMap.id _) = T from rfl)
      have hi : ofAdapted S.toExtendedSurface ∘ toAdapted S.toExtendedSurface = id :=
        funext fun x => Subtype.ext (congrArg Prod.swap
          ((BordismB.cylinderDiffeomorph _).apply_symm_apply x.1.swap))
      refine (pushMap_pushMap (preserves_toAdapted _) (preserves_ofAdapted _)
        (hi.symm ▸ _root_.Manifold.Orientation.Preserves.id _) (contMDiff_toAdapted _)
        (contMDiff_ofAdapted _) BordismB.finrank_collarModel BordismB.finrank_collarModel.symm
        p).trans ?_
      exact (DFunLike.congr_fun (pushMap_congr hi _ (_root_.Manifold.Orientation.Preserves.id _) _
        contMDiff_id _) p).trans (push_id _ _ p)
    refine _root_.Manifold.RigidSpinStructure.transport_injective ?_
    rw [← hid q'.transport]
    refine (congrArg (·.comap Φ) e).trans ?_
    rw [PathTransport.comap_gauge]
    exact congrArg (fun T : PathTransport _ ℤˣ => T.gauge (u ∘ Φ)) (hid q.transport)

end IsProductCylinder

/-- **The identity of a spin surface**: its cylinder with a product structure. -/
def idCylinder (S : BordismB.ExtendedSpinSurface) : SpinLinkedBordism S S where
  toLinkedBordism := unitCylinder S.toExtendedSurface
  spin := (exists_isProductCylinder S).choose
  restricts_in := (exists_isProductCylinder S).choose_spec.restricts_in
  restricts_out := (exists_isProductCylinder S).choose_spec.restricts_out
  twisted _ hx :=
    absurd hx (LinkedBordism.mem_linkFree_unitCylinder S.toExtendedSurface _)

theorem isProductCylinder_idCylinder (S : BordismB.ExtendedSpinSurface) :
    IsProductCylinder (idCylinder S).spin :=
  (exists_isProductCylinder S).choose_spec

/-- **A bordism is the identity** when a diffeomorphism from the cylinder, equal to the collars
near the ends, pulls its structure back to a product. -/
theorem idCylinder_isEquivalent {S : BordismB.ExtendedSpinSurface} (X : SpinLinkedBordism S S)
    (hw : X.weight = 0)
    (φ : (idCylinder S).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ X.bordism.carrier)
    (hφ : (idCylinder S).bordism.orientationB.Preserves X.bordism.orientationB φ)
    (hin : ∀ x, φ ∘ (idCylinder S).bordism.inCollar =ᶠ[𝓝 (x, 0)] X.bordism.inCollar)
    (hout : ∀ y, φ ∘ (idCylinder S).bordism.outCollar =ᶠ[𝓝 (y, 0)] X.bordism.outCollar)
    (hl : X.link.support = ∅) (hK : ∀ x ∈ (idCylinder S).linkFree, φ x ∈ X.linkFree)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ)
    (h : X.spin.transport.comap ((push (_root_.Manifold.Orientation.Preserves.opensMap hc hK
        fun x _ => hφ x) (_root_.Manifold.contMDiff_opensMap hc hK)).comp
          (verticalFreeFrame S.toExtendedSurface)) =
      S.spin.transport.comap ⟨Prod.snd, continuous_snd⟩) :
    (idCylinder S).IsEquivalent X := by
  have hP := _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hK
  have hq : IsProductCylinder (_root_.Manifold.RigidSpinStructure.comap hP hC X.spin) := by
    refine Eq.trans ?_ h
    exact (PathTransport.comap_comp X.spin.transport (push hP hC)
      (verticalFreeFrame S.toExtendedSurface)).symm
  refine ⟨hw.symm, φ, hK, hφ, hin, hout, ?_, ?_⟩
  · rw [show (idCylinder S).link.support = ∅ from LinkedBordism.support_cylinder _ _, image_empty,
      hl]
  · exact (hq.isPullback_id (isProductCylinder_idCylinder S)).comp
      (_root_.Manifold.Orientation.Preserves.id _) hP hP contMDiff_id hC
      (_root_.Manifold.RigidSpinStructure.isPullback_comap hP hC X.spin)
      fun p _ => mem_univ _

end Canon.SpinLinkedBordism

end
