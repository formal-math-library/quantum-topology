/-
Spin bordisms as spin linked bordisms without link.
-/
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Basic
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ModelTransport
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing

/-!
# Spin bordisms as spin linked bordisms

A spin bordism, charted over `ℝ² × [0, ∞)` instead of the half-space, is a spin linked bordism
with the empty link: the frames made from the ends are the adapted frames of the spin bordism.

## Main definitions

* `BordismB.ExtendedSpinBordism.toLinked W`: the spin linked bordism.

## Main results

* `BordismB.isEndFrame_inFrame`, `BordismB.isEndFrame_outFrame_toOther`
-/

open scoped Manifold ContDiff
open Module Set Function Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

/-- The basis of the half line at its end is the unit vector. -/
theorem halfLineBasis_apply (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    (halfLineBasis i : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 := by
  let B : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  show B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm) i = _
  refine (Basis.reindex_apply _ _ _).trans
    ((congrFun (EuclideanSpace.basisFun (Fin 1) ℝ).coe_toBasis _).trans
      ((EuclideanSpace.basisFun_apply _ _ _).trans ?_))
  exact congrArg (fun j => EuclideanSpace.single j (1 : ℝ)) (Subsingleton.elim _ _)

variable {S T : ClosedOrientedManifold 2} (W : BordismB S T)

/-- The identity back from the manifold over `ℝ² × [0, ∞)` preserves the orientation. -/
theorem preserves_toOtherDiffeomorph_symm :
    W.toOther.orientationB.Preserves W.orientation W.toOtherDiffeomorph.symm := by
  show (Manifold.Orientation.ofOther
    (OverCollarModel.orientation W.carrier W.orientation).toOther).Preserves _ _
  rw [Manifold.Orientation.ofOther_toOther]
  exact Manifold.ModelChange.preserves_equiv_symm _ _ _

theorem contMDiff_toOtherDiffeomorph_symm :
    ContMDiff (Canon.collarModel 2) (𝓡∂ (2 + 1)) 1 W.toOtherDiffeomorph.symm :=
  W.toOtherDiffeomorph.symm.contMDiff.of_le (by simp)

theorem finrank_collarModel :
    finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by
  simp

/-- A slice frame carried by a collar is adapted, when its first vector is a multiple of the unit
vector of the half line. -/
theorem isEndFrame_slice {P : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {oR : Manifold.Orientation (𝓡∂ 1)
      (EuclideanHalfSpace 1)} (hc : (oR.prod P.orientation).Preserves W.orientation c)
    (hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 c)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace (𝓡∂ 1) (0 : EuclideanHalfSpace 1)))
    (hb : b.orientation = oR.toFun 0) {s : ℝ}
    (hs : ∀ i, (b i : EuclideanSpace ℝ (Fin 1)) = s • EuclideanSpace.single 0 1)
    (p : Manifold.OrientedFrameBundle P.orientation) :
    W.IsEndFrame c s p (pushMap hc hd h (slice P.orientation 0 b hb p)) := by
  have hd' : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c := hd.mdifferentiable one_ne_zero
  rw [IsEndFrame, halfLineMk_zero_eq]
  refine ⟨rfl, ?_, fun i => ?_⟩
  · show tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c ((slice P.orientation 0 b hb p).1.2 _) = _
    let l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by simp⟩
    have e : Fin.cast h.symm (Fin.cast finrank_euclideanSpace_fin.symm 0) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2)) (Sum.inl l) := Fin.ext rfl
    rw [e, slice_inl]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv _ _ c (0, p.1.1) ((b l, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡∂ 1) (𝓡∂ (2 + 1)) (fun t => c (t, p.1.1)) 0
        (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    have hm : mfderiv (𝓡∂ 1) (𝓡∂ (2 + 1)) (fun t => c (t, p.1.1)) 0 =
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (0, p.1.1)).comp
          (mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 2)) (fun t => (t, p.1.1)) 0) :=
      mfderiv_comp (0 : EuclideanHalfSpace 1) (hd' _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [hm, mfderiv_prod_left]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
      (0, p.1.1) ((v, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))) (hs l)
  · show tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c ((slice P.orientation 0 b hb p).1.2 _) = _
    let l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      Fin.cast finrank_euclideanSpace_fin.symm i
    have e : Fin.cast h.symm (Fin.cast finrank_euclideanSpace_fin.symm i.succ) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2)) (Sum.inr l) := by
      refine Fin.ext ?_
      show (i : ℕ) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) + i
      rw [finrank_euclideanSpace_fin]
      omega
    rw [e, slice_inr, ← totalSpaceMk_vec p l]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv _ _ c (0, p.1.1) ((0, vec p l) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (0, x)) p.1.1 (vec p l)
    have hm : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (0, x)) p.1.1 =
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (0, p.1.1)).comp
          (mfderiv (𝓡 2) ((𝓡∂ 1).prod (𝓡 2)) (fun x => ((0 : EuclideanHalfSpace 1), x)) p.1.1) :=
      mfderiv_comp p.1.1 (hd' _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [hm, mfderiv_prod_right]
    rfl

/-- The frames of the incoming end, read over the half-space, are the adapted ones. -/
theorem isEndFrame_inFrame (p : Manifold.OrientedFrameBundle S.orientation) :
    W.IsEndFrame W.inCollar 1 p
      (pushMap W.preserves_toOtherDiffeomorph_symm W.contMDiff_toOtherDiffeomorph_symm
        finrank_collarModel (W.toOther.inFrame p)) := by
  have e := pushMap_pushMap (g := W.toOtherDiffeomorph.symm) W.toOther.preserves_inCollar_swap
    W.preserves_toOtherDiffeomorph_symm W.preserves_inCollar
    ((Canon.Bordism.isLocalDiffeomorph_comp_swap
      W.toOther.isLocalDiffeomorph_inCollar).contMDiff.of_le (by simp))
    W.contMDiff_toOtherDiffeomorph_symm Canon.Bordism.finrank_collar_eq finrank_collarModel
    (slice S.orientation 0 halfLineBasis orientation_halfLineBasis p)
  refine Eq.mpr (congrArg (W.IsEndFrame W.inCollar 1 p) e)
    (W.isEndFrame_slice W.preserves_inCollar
      (W.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) (by simp) halfLineBasis
      orientation_halfLineBasis (fun i => ?_) p)
  exact (halfLineBasis_apply i).trans (one_smul ℝ _).symm

/-- The frames of the outgoing end, read over the half-space, are the adapted ones. -/
theorem isEndFrame_outFrame_toOther (p : Manifold.OrientedFrameBundle T.orientation) :
    W.IsEndFrame W.outCollar (-1) p
      (pushMap W.preserves_toOtherDiffeomorph_symm W.contMDiff_toOtherDiffeomorph_symm
        finrank_collarModel (W.toOther.outFrame p)) := by
  have hr : ((-halfLine).prod T.orientation).Preserves W.orientation W.outCollar := by
    rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_preserves_iff]
    exact W.reverses_outCollar
  have e := pushMap_pushMap (g := W.toOtherDiffeomorph.symm) W.toOther.preserves_outCollar_swap
    W.preserves_toOtherDiffeomorph_symm hr
    ((Canon.Bordism.isLocalDiffeomorph_comp_swap
      W.toOther.isLocalDiffeomorph_outCollar).contMDiff.of_le (by simp))
    W.contMDiff_toOtherDiffeomorph_symm Canon.Bordism.finrank_collar_eq finrank_collarModel
    (slice T.orientation 0 negHalfLineBasis orientation_negHalfLineBasis p)
  refine Eq.mpr (congrArg (W.IsEndFrame W.outCollar (-1) p) e)
    (W.isEndFrame_slice hr
      (W.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) (by simp) negHalfLineBasis
      orientation_negHalfLineBasis (fun i => ?_) p)
  refine (Basis.unitsSMul_apply _).trans ?_
  obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
  rw [update_self]
  exact congrArg ((-1 : ℝ) • ·) (halfLineBasis_apply _)

namespace ExtendedBordismB

variable {M N : ExtendedSurface}

/-- An extended bordism as a linked bordism without link. -/
@[reducible]
def toLinkedEmpty (W : ExtendedBordismB M N) : Canon.LinkedBordism M.toOther N.toOther where
  toWeightedBordism := W.toOtherWeighted
  link := Canon.FramedLink.emptyLink _ _
  link_subset_interior := by
    rintro _ ⟨v, hv, -⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hv
    exact i.elim0

theorem linkFree_toLinkedEmpty (W : ExtendedBordismB M N) (x : W.toBordismB.toOther.carrier) :
    x ∈ W.toLinkedEmpty.linkFree := by
  rintro ⟨v, hv, -⟩
  obtain ⟨i, -⟩ := mem_iUnion.1 hv
  exact i.elim0

/-- The complement of the empty link, read over the half-space. -/
def freeBack (W : ExtendedBordismB M N) : W.toLinkedEmpty.linkFree → W.toBordismB.carrier :=
  W.toBordismB.toOtherDiffeomorph.symm ∘ Subtype.val

theorem contMDiff_freeBack (W : ExtendedBordismB M N) :
    ContMDiff (Canon.collarModel 2) (𝓡∂ (2 + 1)) 1 W.freeBack :=
  W.toBordismB.contMDiff_toOtherDiffeomorph_symm.comp (contMDiff_subtype_val (n := 1))

theorem preserves_freeBack (W : ExtendedBordismB M N) :
    W.toLinkedEmpty.freeOrientation.Preserves W.toBordismB.orientation W.freeBack := fun x =>
  (W.toBordismB.preserves_toOtherDiffeomorph_symm _).comp
    (W.toBordismB.toOther.orientationB.restrictOpens_preserves W.toLinkedEmpty.linkFree x)
    (W.toBordismB.contMDiff_toOtherDiffeomorph_symm.mdifferentiable one_ne_zero _)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)

/-- The frames of the complement of the empty link, read over the half-space. -/
abbrev backFrame (W : ExtendedBordismB M N) :
    C(Manifold.OrientedFrameBundle W.toLinkedEmpty.freeOrientation,
      Manifold.OrientedFrameBundle W.toBordismB.orientation) :=
  pushMap W.preserves_freeBack W.contMDiff_freeBack finrank_collarModel

theorem isEndFrame_backFrame_in (W : ExtendedBordismB M N)
    (p : Manifold.OrientedFrameBundle M.surface.orientation) :
    W.toBordismB.IsEndFrame W.toBordismB.inCollar 1 p
      (W.backFrame (W.toLinkedEmpty.inFreeFrame p)) := by
  refine ((pushMap_pushMap _ _ W.preserves_freeBack (contMDiff_subtype_val (n := 1))
    W.toBordismB.contMDiff_toOtherDiffeomorph_symm rfl finrank_collarModel _).symm.trans
      (congrArg _ (push_toPart (U := W.toLinkedEmpty.linkFree) W.toBordismB.toOther.inFrame _
        p))).symm ▸ W.toBordismB.isEndFrame_inFrame p

theorem isEndFrame_backFrame_out (W : ExtendedBordismB M N)
    (p : Manifold.OrientedFrameBundle N.surface.orientation) :
    W.toBordismB.IsEndFrame W.toBordismB.outCollar (-1) p
      (W.backFrame (W.toLinkedEmpty.outFreeFrame p)) := by
  refine ((pushMap_pushMap _ _ W.preserves_freeBack (contMDiff_subtype_val (n := 1))
    W.toBordismB.contMDiff_toOtherDiffeomorph_symm rfl finrank_collarModel _).symm.trans
      (congrArg _ (push_toPart (U := W.toLinkedEmpty.linkFree) W.toBordismB.toOther.outFrame _
        p))).symm ▸ W.toBordismB.isEndFrame_outFrame_toOther p

end ExtendedBordismB

/-- A restriction along the collar is the transport of the adapted frames. -/
theorem IsSpinRestriction.comap_eq {M N P : ClosedOrientedManifold 2} {W : BordismB M N}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}
    {q : Manifold.RigidSpinStructure W.orientation} {σ : Manifold.RigidSpinStructure P.orientation}
    (h : W.IsSpinRestriction c s q σ)
    (G : C(Manifold.OrientedFrameBundle P.orientation, Manifold.OrientedFrameBundle W.orientation))
    (hG : ∀ p, W.IsEndFrame c s p (G p)) : q.transport.comap G = σ.transport := by
  refine PathTransport.ext' fun {a b} γ => ?_
  obtain ⟨a', b', γ', hγ', hv⟩ := h a b γ
  exact (q.transport.toFun_congr (γ.map G.continuous) γ'
    fun t => (hG (γ t)).eq (hγ' t)).trans hv

namespace ExtendedSpinBordism

variable {S T : ExtendedSpinSurface}

/-- A spin bordism as a spin linked bordism without link. -/
def toLinked (W : ExtendedSpinBordism S T) : Canon.SpinLinkedBordism S T where
  toLinkedBordism := W.toExtendedBordismB.toLinkedEmpty
  spin := W.spin.comapModel W.toExtendedBordismB.preserves_freeBack
    W.toExtendedBordismB.contMDiff_freeBack finrank_collarModel
  restricts_in := by
    rw [Manifold.RigidSpinStructure.transport_comapModel, ← PathTransport.comap_comp]
    exact W.restricts_in.comap_eq _ W.toExtendedBordismB.isEndFrame_backFrame_in
  restricts_out := by
    rw [Manifold.RigidSpinStructure.transport_comapModel, ← PathTransport.comap_comp]
    exact W.restricts_out.comap_eq _ W.toExtendedBordismB.isEndFrame_backFrame_out
  twisted x hx := absurd hx (W.toExtendedBordismB.linkFree_toLinkedEmpty x)

end ExtendedSpinBordism

end BordismB

end
