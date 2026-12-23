/-
Cylinders of spin diffeomorphisms as spin linked bordisms.
-/
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.EndFrameMap
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Seam
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds
import Canon.Lemmas.SpinTQFT.Rigid.Relative

/-!
# Cylinders of spin diffeomorphisms

A diffeomorphism that carries one spin surface exactly to another has a cylinder among the spin
linked bordisms: the cylinder of the other part of the library is a copy of the mapping cylinder, the copy
carries its end frames to adapted frames, and a product structure is pulled back along it.

## Main definitions

* `Canon.SpinLinkedBordism.cylinder g hg hσ`.

## Main results

* `Manifold.OrientedFrameBundle.pushMap_pushMap_slice`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace Manifold

universe u v

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}

/-- The exact pull-back of a spin structure along a map between manifolds over two model spaces
of one dimension. -/
def RigidSpinStructure.comapMap (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') (q : RigidSpinStructure o') : RigidSpinStructure o :=
  .ofTransport (q.transport.comap (OrientedFrameBundle.pushMap hf hc h)) fun p i j hij =>
    (q.transport.toFun_congr
      ((FundamentalGroup.circleLoop (OrientedFrameBundle.rotationLoop p i j hij)).map
        (OrientedFrameBundle.pushMap hf hc h).continuous)
      (FundamentalGroup.circleLoop (OrientedFrameBundle.rotationLoop
        (OrientedFrameBundle.pushMap hf hc h p) (Fin.cast h i) (Fin.cast h j)
        (fun e => hij (Fin.cast_injective h e)))) fun _ => DFunLike.congr_fun
      (OrientedFrameBundle.pushMap_comp_rotationLoop (hf := hf) (hc := hc) (h := h) p hij) _).trans
      (q.map_rotationLoop _ _ _ _)

end General

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P P' : Type v} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  [TopologicalSpace P'] [ChartedSpace G P'] [IsManifold J 1 P']
  {D D' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D']
  {K K' : Type*} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  [TopologicalSpace K'] {L' : ModelWithCorners ℝ D' K'}
  {W W' : Type v} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  [TopologicalSpace W'] [ChartedSpace K' W'] [IsManifold L' 1 W']
  {oR : Orientation I R} {oP : Orientation J P} {oP' : Orientation J P'}
  {o : Orientation L W} {o' : Orientation L' W'}
  {c : R × P → W} {c' : R × P' → W'} {g : P → P'} {f : W → W'}

/-- Slice frames carried into a manifold over another model space, as by `push_pushMap_slice`. -/
theorem pushMap_pushMap_slice (hg : oP.Preserves oP' g) (hgd : ContMDiff J J 1 g)
    (hc : (oR.prod oP).Preserves o c) (hcd : ContMDiff (I.prod J) L 1 c)
    (h : finrank ℝ (E × F) = finrank ℝ D) (hc' : (oR.prod oP').Preserves o' c')
    (hcd' : ContMDiff (I.prod J) L' 1 c') (hf : o.Preserves o' f) (hfd : ContMDiff L L' 1 f)
    (h' : finrank ℝ D = finrank ℝ D') (r : R) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I r))
    (hb : b.orientation = oR.toFun r) (p : OrientedFrameBundle oP)
    (he : f ∘ c =ᶠ[𝓝 (r, p.1.1)] c' ∘ Prod.map id g) :
    pushMap hf hfd h' (pushMap hc hcd h (slice oP r b hb p)) =
      pushMap hc' hcd' (h.trans h') (slice oP' r b hb (push hg hgd p)) := by
  have hcomp : (oR.prod oP).Preserves o' (f ∘ c) :=
    fun x => (hf (c x)).comp (hc x) (hfd.mdifferentiable one_ne_zero _)
      (hcd.mdifferentiable one_ne_zero _)
  have e : pushMap hf hfd h' (pushMap hc hcd h (slice oP r b hb p)) =
      pushMap hcomp (hfd.comp hcd) (h.trans h') (slice oP r b hb p) := by
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    exact (tangentMap_comp_at _ (hfd.mdifferentiable one_ne_zero _)
      (hcd.mdifferentiable one_ne_zero _)).symm
  refine e.trans (Eq.trans ?_ (push_pushMap_slice hg hgd hcomp (hfd.comp hcd) (h.trans h') hc' hcd'
    (Orientation.Preserves.id _) contMDiff_id r b hb p he))
  refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
  show _ = tangentMap L' L' id _
  rw [tangentMap_id]
  rfl

end OrientedFrameBundle

end Manifold

namespace BordismB

open Manifold.OrientedFrameBundle

variable {M N P : ClosedOrientedManifold 2}

/-- Frames pushed from a slice by a collar, the vector along the collar first, are end frames. -/
theorem isEndFrame_pushMap_slice (W : BordismB M N)
    {oR : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1)}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : (oR.prod P.orientation).Preserves W.orientation c)
    (hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 c)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))
    (s : ℝ) {r : EuclideanHalfSpace 1} (hr : r = Manifold.halfLineMk 0)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) r))
    (hb : b.orientation = oR.toFun r)
    (hbs : ∀ i, b i = (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
    (p : Manifold.OrientedFrameBundle P.orientation) :
    W.IsEndFrame c s p (pushMap hc hcd h (slice P.orientation r b hb p)) := by
  subst hr
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
      (Manifold.halfLineMk 0, p.1.1) := hcd.mdifferentiable one_ne_zero _
  have h0 : Fin.cast h.symm (Fin.cast finrank_euclideanSpace_fin.symm 0) =
      _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
        (Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm 0)) := Fin.ext rfl
  have hs : ∀ i : Fin 2, Fin.cast h.symm (Fin.cast finrank_euclideanSpace_fin.symm i.succ) =
      _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
        (Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm i)) := fun i => Fin.ext (by
    show (i : ℕ) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) + (i : ℕ)
    rw [finrank_euclideanSpace_fin, Nat.add_comm])
  refine ⟨rfl, ?_, fun i => ?_⟩
  · show tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
      ((slice P.orientation _ b hb p).1.2 (Fin.cast h.symm _)) = _
    rw [h0, slice_inl, hbs]
    refine Eq.trans ?_ (tangentMap_comp_at (g := c) (f := fun t => (t, p.1.1)) _ hd
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).symm
    rw [tangentMap_prod_left]
    rfl
  · show tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
      ((slice P.orientation _ b hb p).1.2 (Fin.cast h.symm _)) = _
    obtain ⟨c₀, -, hv⟩ := p.2
    rw [hs, slice_inr, show (fun x => c (Manifold.halfLineMk 0, x)) =
      c ∘ fun x => (Manifold.halfLineMk 0, x) from rfl, hv]
    refine Eq.trans ?_ (tangentMap_comp_at (g := c) (f := fun x => (Manifold.halfLineMk 0, x)) _ hd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).symm
    rw [tangentMap_prod_right]
    show tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
      ⟨(Manifold.halfLineMk 0, p.1.1), ((0 : EuclideanSpace ℝ (Fin 1)),
        (p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm _)).2)⟩ = _
    rw [hv]

/-- A basis of the model line by the coordinate vector. -/
theorem halfLineBasis_eq_single (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    halfLineBasis i = ((1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  show ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex _) i = _
  rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    one_smul, Subsingleton.elim ((finCongr _).symm i) 0]

/-- The origin of the half line is the point with the coordinate `0`. -/
theorem zero_eq_halfLineMk : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
  Subtype.ext (by ext i; simp [Manifold.halfLineMk, Fin.fin_one_eq_zero i]; rfl)

/-- Slices pushed by the incoming collar of a cylinder are the adapted frames at the time `0`. -/
theorem cylinder_pushMap_slice_inCollar
    (hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (cylinder P).inCollar)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))
    (p : Manifold.OrientedFrameBundle P.orientation) :
    pushMap (cylinder P).preserves_inCollar hcd h (slice P.orientation 0
        halfLineBasis orientation_halfLineBasis p) =
      cylinderFrame P (⟨0, by simp⟩, p) :=
  IsEndFrame.eq (isEndFrame_pushMap_slice (cylinder P) (cylinder P).preserves_inCollar hcd h 1
    zero_eq_halfLineMk halfLineBasis orientation_halfLineBasis halfLineBasis_eq_single p)
    (isEndFrame_cylinderFrame_zero p)

/-- Slices pushed by the outgoing collar of a cylinder are the adapted frames at the time `1`. -/
theorem cylinder_pushMap_slice_outCollar
    (hC : ((-halfLine).prod P.orientation).Preserves (cylinder P).orientation
      (cylinder P).outCollar)
    (hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (cylinder P).outCollar)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))
    (p : Manifold.OrientedFrameBundle P.orientation) :
    pushMap hC hcd h (slice P.orientation 0
        negHalfLineBasis orientation_negHalfLineBasis p) =
      cylinderFrame P (⟨1, by simp⟩, p) :=
  IsEndFrame.eq (isEndFrame_pushMap_slice (cylinder P) hC hcd h (-1)
    zero_eq_halfLineMk negHalfLineBasis orientation_negHalfLineBasis (fun i => by
      rw [Canon.Bordism.negHalfLineBasis_apply, halfLineBasis_eq_single, one_smul, neg_one_smul]
      rfl) p)
    (isEndFrame_cylinderFrame_one p)

end BordismB

namespace Canon.SpinLinkedBordism

open _root_.Manifold.OrientedFrameBundle

variable {S T : BordismB.ExtendedSpinSurface}
  (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
  (hg : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation g)

/-- The cylinder of `g` among the linked bordisms. -/
abbrev plainCylinder : LinkedBordism S.toExtendedSurface.toOther T.toExtendedSurface.toOther :=
  LinkedBordism.cylinder (S := S.toExtendedSurface.toOther) (T := T.toExtendedSurface.toOther) g
    ((_root_.Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg)

/-- The plain cylinder read as the cylinder over the target surface. -/
def cylinderCopy :
    (plainCylinder g hg).bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯
      (BordismB.cylinder T.toExtendedSurface.surface).carrier :=
  (BordismB.mappingCylinderCopyDiffeomorph g hg).symm.trans
    ((BordismB.cylinder T.toExtendedSurface.surface).relabelIn g hg).toOtherDiffeomorph.symm

theorem preserves_cylinderCopy :
    (plainCylinder g hg).bordism.orientationB.Preserves
      (BordismB.cylinder T.toExtendedSurface.surface).orientation (cylinderCopy g hg) := by
  refine fun x => ?_
  have h₁ := (BordismB.isOrientationPreserving_mappingCylinderCopyDiffeomorph g hg).symm_diffeomorph
  let W := (BordismB.cylinder T.toExtendedSurface.surface).relabelIn g hg
  have h₁' : (plainCylinder g hg).bordism.orientationB.Preserves
      (BordismB.OverCollarModel.orientation W.carrier W.orientation)
      (BordismB.mappingCylinderCopyDiffeomorph g hg).symm :=
    (_root_.Manifold.Orientation.preserves_toOther_iff _ _ _).1 (by
      rw [_root_.Manifold.Orientation.toOther_ofOther]
      exact h₁)
  have h₂ := _root_.Manifold.ModelChange.preserves_equiv_symm
    (ψ := BordismB.collarHomeomorph.symm.toOpenPartialHomeomorph)
    (h := BordismB.chartAt_mem_collarHomeomorph_source W.carrier)
    (BordismB.contMDiffOn_collarHomeomorph_symm 1)
    (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation
    ((BordismB.mappingCylinderCopyDiffeomorph g hg).symm x)
  exact h₂.comp (h₁' x) (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
    ((BordismB.mappingCylinderCopyDiffeomorph g hg).symm.mdifferentiable (by simp) _)

theorem finrank_copy_eq : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
    finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by
  simp

/-- The complement of the empty link, into the cylinder over the target surface. -/
def freeCopy : (plainCylinder g hg).linkFree →
    (BordismB.cylinder T.toExtendedSurface.surface).carrier :=
  cylinderCopy g hg ∘ Subtype.val

theorem contMDiff_freeCopy : ContMDiff (collarModel 2) (𝓡∂ (2 + 1)) 1 (freeCopy g hg) :=
  ((cylinderCopy g hg).contMDiff.of_le (by simp)).comp contMDiff_subtype_val

theorem preserves_freeCopy : (plainCylinder g hg).freeOrientation.Preserves
    (BordismB.cylinder T.toExtendedSurface.surface).orientation (freeCopy g hg) :=
  fun x => (preserves_cylinderCopy g hg x.1).comp
    ((plainCylinder g hg).bordism.orientationB.restrictOpens_preserves _ x)
    ((cylinderCopy g hg).mdifferentiable (by simp) _)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)

/-- The frames of the plain cylinder carried to those of the cylinder over the target. -/
abbrev pushCopy := pushMap (preserves_freeCopy g hg) (contMDiff_freeCopy g hg) finrank_copy_eq

/-- The incoming end frames go to the adapted frames at the time `0`, moved by `g`. -/
theorem pushCopy_inFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    pushCopy g hg ((plainCylinder g hg).inFreeFrame p) =
      BordismB.cylinderFrame T.toExtendedSurface.surface
        (⟨0, by simp⟩, push hg (g.contMDiff.of_le (by simp)) p) := by
  let M₀ := plainCylinder g hg
  let C := BordismB.cylinder T.toExtendedSurface.surface
  have hc : ContMDiff (collarModel 2) (𝓡∂ (2 + 1)) 1 (cylinderCopy g hg) :=
    (cylinderCopy g hg).contMDiff.of_le (by simp)
  have e : pushCopy g hg (M₀.inFreeFrame p) =
      pushMap (preserves_cylinderCopy g hg) hc finrank_copy_eq (M₀.bordism.inFrame p) := by
    rw [← push_toPart M₀.bordism.inFrame _ p]
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    exact tangentMap_comp_at _ (hc.mdifferentiable one_ne_zero _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
  rw [e]
  refine (pushMap_pushMap_slice hg (g.contMDiff.of_le (by simp)) M₀.bordism.preserves_inCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap M₀.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le
      (by simp)) Bordism.finrank_collar_eq C.preserves_inCollar
    (C.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) (preserves_cylinderCopy g hg) hc
    finrank_copy_eq 0 _ BordismB.orientation_halfLineBasis p ?_).trans ?_
  · filter_upwards [(continuous_swap.tendsto' ((0, p.1.1) : EuclideanHalfSpace 1 × _) (p.1.1, 0)
      rfl).eventually (BordismB.eventually_halfLineCoord_le p.1.1)] with z hz
    exact (congrArg ((C.relabelIn g hg).toOtherDiffeomorph.symm)
      ((BordismB.mappingCylinderCopyDiffeomorph g hg).symm_apply_eq.2
        (BordismB.mappingCylinderCopyDiffeomorph_inCollar g hg z.swap hz).symm)).trans rfl
  · exact BordismB.cylinder_pushMap_slice_inCollar _ _ _

/-- The outgoing end frames go to the adapted frames at the time `1`. -/
theorem pushCopy_outFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation) :
    pushCopy g hg ((plainCylinder g hg).outFreeFrame p) =
      BordismB.cylinderFrame T.toExtendedSurface.surface (⟨1, by simp⟩, p) := by
  let M₀ := plainCylinder g hg
  let C := BordismB.cylinder T.toExtendedSurface.surface
  have hc : ContMDiff (collarModel 2) (𝓡∂ (2 + 1)) 1 (cylinderCopy g hg) :=
    (cylinderCopy g hg).contMDiff.of_le (by simp)
  have e : pushCopy g hg (M₀.outFreeFrame p) =
      pushMap (preserves_cylinderCopy g hg) hc finrank_copy_eq (M₀.bordism.outFrame p) := by
    rw [← push_toPart M₀.bordism.outFrame _ p]
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    exact tangentMap_comp_at _ (hc.mdifferentiable one_ne_zero _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
  rw [e]
  have hC : ((-BordismB.halfLine).prod T.toExtendedSurface.surface.orientation).Preserves
      C.orientation C.outCollar := by
    rw [_root_.Manifold.Orientation.neg_prod, _root_.Manifold.Orientation.neg_preserves_iff]
    exact C.reverses_outCollar
  refine (pushMap_pushMap_slice (_root_.Manifold.Orientation.Preserves.id _) contMDiff_id
    M₀.bordism.preserves_outCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap M₀.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le
      (by simp)) Bordism.finrank_collar_eq hC
    (C.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) (preserves_cylinderCopy g hg) hc
    finrank_copy_eq 0 _ BordismB.orientation_negHalfLineBasis p ?_).trans ?_
  · filter_upwards [(continuous_swap.tendsto' ((0, p.1.1) : EuclideanHalfSpace 1 × _) (p.1.1, 0)
      rfl).eventually (BordismB.eventually_halfLineCoord_le p.1.1)] with z hz
    exact (congrArg ((C.relabelIn g hg).toOtherDiffeomorph.symm)
      ((BordismB.mappingCylinderCopyDiffeomorph g hg).symm_apply_eq.2
        (BordismB.mappingCylinderCopyDiffeomorph_outCollar g hg z.swap hz).symm)).trans rfl
  · rw [push_id]
    exact BordismB.cylinder_pushMap_slice_outCollar hC _ _ _

/-- **The cylinder of a spin diffeomorphism.** -/
def cylinder
    (hσ : T.spin.transport.comap (push hg (g.contMDiff.of_le (by simp))) = S.spin.transport) :
    SpinLinkedBordism S T where
  toLinkedBordism := plainCylinder g hg
  spin := _root_.Manifold.RigidSpinStructure.comapMap (preserves_freeCopy g hg)
    (contMDiff_freeCopy g hg) finrank_copy_eq
    (BordismB.exists_isProductSpin T.spin).choose
  restricts_in := by
    refine Eq.trans ?_ hσ
    refine PathTransport.ext' fun {a b} γ => ?_
    have h := (BordismB.exists_isProductSpin T.spin).choose_spec.toFun_cylinderFrame
      (γ.map (push hg (g.contMDiff.of_le (by simp))).continuous)
      (Path.refl (⟨0, by simp⟩ : Icc (0 : ℝ) 1))
    refine Eq.trans ?_ h
    exact (BordismB.exists_isProductSpin T.spin).choose.transport.toFun_congr _ _
      fun t => pushCopy_inFreeFrame g hg (γ t)
  restricts_out := by
    refine PathTransport.ext' fun {a b} γ => ?_
    have h := (BordismB.exists_isProductSpin T.spin).choose_spec.toFun_cylinderFrame γ
      (Path.refl (⟨1, by simp⟩ : Icc (0 : ℝ) 1))
    refine Eq.trans ?_ h
    exact (BordismB.exists_isProductSpin T.spin).choose.transport.toFun_congr _ _
      fun t => pushCopy_outFreeFrame g hg (γ t)
  twisted x hx := by
    exfalso
    revert hx
    simp only [FramedLink.image, FramedLink.support, mem_image, mem_iUnion, mem_range,
      forall_exists_index]
    intro a
    rintro ⟨⟨i, -⟩, -⟩
    exact Fin.elim0 i

end Canon.SpinLinkedBordism

end
