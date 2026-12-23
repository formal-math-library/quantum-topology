/-
Spin fillings of homology spheres in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.Spin.BoundaryFrames
import Canon.Bridge.Proofs.Spin.FillingCopy
import Canon.Bridge.Proofs.Spin.Signature
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold3.Rokhlin
import Canon.Other.Proofs.Manifold.Rokhlin.SpinBordism

/-!
# Spin fillings in the two parts of the library

A compact 4-manifold charted over the half-space with boundary `M` becomes, once charted over
`ℝ³ × [0, ∞)` and given a collar, a filling of the other part of the library, and conversely.  Spin
structures, their restriction to the boundary and the signature are the same on both sides, so
the Rokhlin invariant modulo two is the one of the other part of the library.

## Main results

* `Canon.Bordism.exists_of_embedding`: a manifold over the half-space with an embedded boundary
  has a collared copy.
* `Canon.Bordism.isRokhlinInvariantMod2_of_isSpinExtension`: a connected spin filling of
  signature `8 k` gives the invariant `k` modulo two.
* `Manifold3.IsRokhlinInvariantMod2.exists_isRokhlinSpinInvariant`: the invariant `k` modulo two
  gives an invariant `8 k` modulo sixteen.
-/

noncomputable section

open Module Set Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

/-- The passage from the half-space to the model of collared manifolds. -/
abbrev toCollarModel : OpenPartialHomeomorph (EuclideanHalfSpace 4)
    (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) :=
  (_root_.Manifold.euclideanProdHalfSpace modelIndex
    modelIndex_inr).symm.toOpenPartialHomeomorph

/-- The passage to the model of collared manifolds is defined everywhere. -/
theorem chartAt_mem_source_toCollarModel (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] (x : W) :
    chartAt (EuclideanHalfSpace 4) x x ∈ toCollarModel.source :=
  mem_univ _

/-- A manifold over the half-space, charted over the model of collared manifolds. -/
abbrev CollarCopy (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] :
    Type :=
  _root_.Manifold.ModelChange toCollarModel W (chartAt_mem_source_toCollarModel W)

/-- The passage to the model of collared manifolds is smooth. -/
theorem contMDiffOn_toCollarModel (n : ℕ∞ω) :
    ContMDiffOn (𝓡∂ 4) (collarModel 3) n toCollarModel toCollarModel.source :=
  _root_.Manifold.contMDiffOn_euclideanProdHalfSpace_symm modelIndex modelIndex_inr n _

/-- The passage back to the half-space is smooth. -/
theorem contMDiffOn_toCollarModel_symm (n : ℕ∞ω) :
    ContMDiffOn (collarModel 3) (𝓡∂ 4) n toCollarModel.symm toCollarModel.target :=
  _root_.Manifold.contMDiffOn_euclideanProdHalfSpace modelIndex modelIndex_inr n _

/-- The copy over the model of collared manifolds is a manifold. -/
instance isManifold_collarCopy (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {n : ℕ∞ω} [IsManifold (𝓡∂ 4) n W] :
    IsManifold (collarModel 3) n (CollarCopy W) :=
  _root_.Manifold.ModelChange.isManifold _ _ (contMDiffOn_toCollarModel n)
    (contMDiffOn_toCollarModel_symm n) W _

variable {M : ClosedOrientedManifold 3}

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : _root_.Manifold.Orientation (𝓡∂ 4) W}

/-- A map of frame bundles that puts a vector in front of the images of the frames of the
boundary shows that the differential of the boundary map is injective. -/
theorem injective_mfderiv_of_frames {j : M.carrier → W}
    (F : C(_root_.Manifold.OrientedFrameBundle (_root_.Manifold.Orientation.ofOther M.orientation),
      _root_.Manifold.OrientedFrameBundle oW))
    (hsucc : ∀ p (i : Fin 3), (F p).1.2 (index4 i.succ) =
      ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1
        (_root_.Manifold.OrientedFrameBundle.vec p (Fin.cast finrank_three.symm i))⟩)
    (x : M.carrier) : Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x) := by
  obtain ⟨p, hp⟩ := _root_.Manifold.OrientedFrameBundle.exists_proj_eq
    (_root_.Manifold.Orientation.ofOther M.orientation) (by simp) x
  obtain rfl : p.1.1 = x := hp
  obtain ⟨b, -, hb⟩ := p.2
  obtain ⟨b', -, hb'⟩ := (F p).2
  let v' : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i => ((F p).1.2 (index4 i.succ)).2
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1).toLinearMap
  let b₃ : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b.reindex (finCongr finrank_three)
  have hind : LinearIndependent ℝ v' := by
    have e : v' = fun i => (b' (index4 i.succ) : EuclideanSpace ℝ (Fin 4)) := funext fun i =>
      congrArg (fun v : TangentBundle (𝓡∂ 4) W => (v.2 : EuclideanSpace ℝ (Fin 4))) (hb' _)
    rw [e]
    exact b'.linearIndependent.comp _ ((Fin.cast_injective _).comp (Fin.succ_injective 3))
  have hL : v' = fun i => L (b₃ i) := funext fun i => by
    refine (congrArg (fun v : TangentBundle (𝓡∂ 4) W => (v.2 : EuclideanSpace ℝ (Fin 4)))
      (hsucc p i)).trans (congrArg L (Eq.trans ?_
        (Basis.reindex_apply b (finCongr finrank_three) i).symm))
    exact congrArg (fun v : TangentBundle (𝓡 3) M.carrier => (v.2 : EuclideanSpace ℝ (Fin 3)))
      (hb _)
  rw [hL] at hind
  show Function.Injective L
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have hz : ∑ i, b₃.repr v i • L (b₃ i) = 0 := by
    simp only [← map_smul, ← map_sum, b₃.sum_repr, hv]
  rw [← b₃.sum_repr v]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Fintype.linearIndependent_iff.1 hind _ hz i, zero_smul]

/-- A compact manifold over the half-space whose boundary is embedded by `j`, the frames of the
boundary preceded by an outward vector being positive, has a collared copy whose zero section is
`j`. -/
theorem exists_of_embedding [T2Space W] [CompactSpace W] [ConnectedSpace M.carrier]
    {j : M.carrier → W} (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hje : IsEmbedding j)
    (hjr : range j = (𝓡∂ 4).boundary W)
    (F : C(_root_.Manifold.OrientedFrameBundle (_root_.Manifold.Orientation.ofOther M.orientation),
      _root_.Manifold.OrientedFrameBundle oW))
    (hbase : ∀ p, (F p).1.1 = j p.1.1)
    (hout : ∀ p, _root_.Manifold.IsOutwardPointing (𝓡∂ 4) (F p).1.1
      (_root_.Manifold.OrientedFrameBundle.vec (F p) (index4 0)))
    (hsucc : ∀ p (i : Fin 3), (F p).1.2 (index4 i.succ) =
      ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1
        (_root_.Manifold.OrientedFrameBundle.vec p (Fin.cast finrank_three.symm i))⟩) :
    ∃ (B : Bordism M (ClosedOrientedManifold.empty 3))
      (D : W ≃ₘ^∞⟮𝓡∂ 4, collarModel 3⟯ B.carrier),
      IsOrientationPreserving oW.toOther B.orientation D ∧ B.boundaryMap D = j := by
  have hjb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (j x) := fun x => hjr.le (mem_range_self x)
  have hjd := injective_mfderiv_of_frames F hsucc
  obtain ⟨c, hc, hci, hc0⟩ := _root_.Manifold.exists_collar_of_embedding hj hje.injective hjb hjd
  let D : W ≃ₘ^∞⟮𝓡∂ 4, collarModel 3⟯ CollarCopy W :=
    _root_.Manifold.ModelChange.diffeomorph _ _ (contMDiffOn_toCollarModel ∞)
      (contMDiffOn_toCollarModel_symm ∞) W _
  let c' : M.carrier × EuclideanHalfSpace 1 → CollarCopy W := fun p => D (c p.swap)
  have hc' : IsLocalDiffeomorph (collarModel 3) (collarModel 3) ∞ c' := fun p =>
    ((((Diffeomorph.prodComm (𝓡 3) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (hc _)).comp _ _ (D.isLocalDiffeomorph _))
  have hc'i : Function.Injective c' := D.injective.comp (hci.comp Prod.swap_injective)
  have hc'e : IsOpenEmbedding c' :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hc'.contMDiff.continuous hc'i hc'.isOpenMap
  have hz : (0 : EuclideanHalfSpace 1) = _root_.Manifold.halfLineMk 0 :=
    _root_.Manifold.halfLine_ext ((_root_.Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm ▸ rfl)
  have hzero : ∀ x, c' (x, 0) = D (j x) := fun x => by
    simp only [c', Prod.swap_prod_mk, hz, hc0]
  have hbd : (collarModel 3).boundary (CollarCopy W) = (c' '' {p | p.2 = 0}) ∪
      ((fun q : (ClosedOrientedManifold.empty 3).Collar => (isEmptyElim q.1 : CollarCopy W)) ''
        {p | p.2 = 0}) := by
    rw [show (fun q : (ClosedOrientedManifold.empty 3).Collar =>
          (isEmptyElim q.1 : CollarCopy W)) ''
        {p | p.2 = 0} = ∅ from image_eq_empty.2 (eq_empty_of_forall_notMem fun q _ =>
          isEmptyElim q.1), union_empty, ← D.image_boundary (by simp), ← hjr, ← range_comp]
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, hzero x⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨x, ((congrArg (fun t => c' (x, t)) (ht : t = 0)).trans (hzero x)).symm⟩
  -- a filling for each orientation that the collar preserves
  let mk : ∀ o' : ManifoldOrientation (collarModel 3) (CollarCopy W),
      IsOrientationPreserving M.collarOrientation o' c' →
      Bordism M (ClosedOrientedManifold.empty 3) := fun o' ho' =>
    { carrier := CollarCopy W
      orientation := o'
      inCollar := c'
      outCollar := fun q => isEmptyElim q.1
      isOpenEmbedding_inCollar := hc'e
      isOpenEmbedding_outCollar :=
        IsOpenEmbedding.of_continuous_injective_isOpenMap
          (continuous_iff_continuousAt.2 fun q => isEmptyElim q.1)
          (fun q => isEmptyElim q.1) fun U _ => by
            rw [show (fun q : (ClosedOrientedManifold.empty 3).Collar =>
              (isEmptyElim q.1 : CollarCopy W)) '' U = ∅ from image_eq_empty.2
                (eq_empty_of_forall_notMem fun q _ => isEmptyElim q.1)]
            exact isOpen_empty
      isLocalDiffeomorph_inCollar := hc'
      isLocalDiffeomorph_outCollar := fun q => isEmptyElim q.1
      isOrientationPreserving_inCollar := ho'
      isOrientationReversing_outCollar := fun q => isEmptyElim q.1
      disjoint_collars := by
        rw [range_eq_empty_iff.2 ⟨fun q : (ClosedOrientedManifold.empty 3).Collar =>
          (isEmptyElim q.1 : False)⟩]
        exact disjoint_empty _
      boundary_eq := hbd }
  have hmap : ∀ o' ho', (mk o' ho').boundaryMap D = j := fun o' ho' => funext fun x =>
    show D.symm (c' (x, 0)) = j x by rw [hzero, D.symm_apply_apply]
  have hψ1 := contMDiffOn_toCollarModel 1
  have hψ1' := contMDiffOn_toCollarModel_symm 1
  set oW' := _root_.Manifold.ModelChange.orientation (M := W) (h := chartAt_mem_source_toCollarModel W)
    hψ1 hψ1' oW
    with hoW'
  have hDp : oW.Preserves oW' D := _root_.Manifold.ModelChange.preserves_equiv hψ1 hψ1' oW
  -- the collar preserves one of the two orientations
  have hbij : ∀ p, Function.Bijective (mfderiv (collarModel 3) (collarModel 3) c' p) :=
    fun p => (hc' p).bijective_mfderiv (by simp)
  have hpc := _root_.Manifold.Orientation.preserves_comap oW' c'
    (hc'.contMDiff.of_le (by simp)) hbij
  have : ConnectedSpace (M.carrier × EuclideanHalfSpace 1) := by
    have : ConnectedSpace (EuclideanHalfSpace 1) :=
      Function.Surjective.connectedSpace
        (fun t => ⟨_root_.Manifold.halfLineCoord t, _root_.Manifold.halfLineMk_coord t⟩)
        _root_.Manifold.continuous_halfLineMk
    infer_instance
  rcases _root_.Manifold.Orientation.eq_or_eq_neg
      (oW'.comap c' (hc'.contMDiff.of_le (by simp)) hbij)
      (_root_.Manifold.Orientation.ofOther M.collarOrientation) with h | h
  · rw [h] at hpc
    have ho' : IsOrientationPreserving M.collarOrientation oW'.toOther c' :=
      (_root_.Manifold.Orientation.preserves_toOther_iff
        (_root_.Manifold.Orientation.ofOther M.collarOrientation) oW' c').2 hpc
    exact ⟨mk _ ho', D, (oW.preserves_toOther_iff oW' D).2 hDp, hmap _ _⟩
  · rw [h] at hpc
    exfalso
    have hneg : (_root_.Manifold.Orientation.ofOther M.collarOrientation).Preserves (-oW') c' :=
      _root_.Manifold.Orientation.neg_preserves_iff.1 hpc
    have ho' : IsOrientationPreserving M.collarOrientation (-oW').toOther c' :=
      (_root_.Manifold.Orientation.preserves_toOther_iff
        (_root_.Manifold.Orientation.ofOther M.collarOrientation) (-oW') c').2 hneg
    set B := mk _ ho'
    have hD' : IsOrientationPreserving (-oW).toOther B.orientation D :=
      ((-oW).preserves_toOther_iff (-oW') D).2
        (_root_.Manifold.Orientation.preserves_neg_neg_iff.2 hDp)
    obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
    obtain ⟨p, -⟩ := _root_.Manifold.OrientedFrameBundle.exists_proj_eq
      (_root_.Manifold.Orientation.ofOther M.orientation) (by simp) x
    have hBj : B.boundaryMap D = j := hmap _ ho'
    have hb₁ : (B.outwardFrame hD' p).1.1 = (F p).1.1 := by
      rw [B.outwardFrame_base hD', hBj, hbase]
    obtain ⟨b₁, hb₁o, hb₁v⟩ := (B.outwardFrame hD' p).2
    obtain ⟨b₂, hb₂o, hb₂v⟩ := (F p).2
    let e₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      b₁
    let e₂ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      b₂
    have he₁ : ∀ k, e₁ k = ((B.outwardFrame hD' p).1.2 k).2 := fun k =>
      (congrArg (fun v : TangentBundle (𝓡∂ 4) W => (v.2 : EuclideanSpace ℝ (Fin 4)))
        (hb₁v k)).symm
    have he₂ : ∀ k, e₂ k = ((F p).1.2 k).2 := fun k =>
      (congrArg (fun v : TangentBundle (𝓡∂ 4) W => (v.2 : EuclideanSpace ℝ (Fin 4)))
        (hb₂v k)).symm
    have hsame : ∀ k, k ≠ index4 0 → e₁ k = e₂ k ∧ (e₂ k) 0 = 0 := by
      intro k hk
      obtain ⟨l, rfl⟩ : ∃ l, k = index4 l :=
        ⟨Fin.cast finrank_four k, by simp [index4]⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : l = 0 => hk (congrArg index4 h)
      have h1 := B.outwardFrame_succ hD' p i
      rw [hBj] at h1
      refine ⟨by rw [he₁, he₂, h1, hsucc], ?_⟩
      rw [he₂, hsucc]
      exact _root_.Manifold.mfderiv_apply_zero_eq_zero (hj.mdifferentiableAt (by simp))
        (BoundarylessManifold.isInteriorPoint' _) (hjb _) _
    have hlt₁ : (e₁ (index4 0)) 0 < 0 := by
      rw [he₁]
      exact ((_root_.Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1
        (B.isOutwardPointing_outwardFrame hD' p)).2
    have hlt₂ : (e₂ (index4 0)) 0 < 0 := by
      rw [he₂]
      exact ((_root_.Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hout p)).2
    have hor := e₁.orientation_eq_of_forall_ne e₂ (index4 0) (fun k hk => (hsame k hk).1)
      (EuclideanSpace.proj (0 : Fin 4)).toLinearMap (fun k hk => (hsame k hk).2) hlt₁ hlt₂
    have hcontra : (-oW).toFun (F p).1.1 = oW.toFun (F p).1.1 := by
      rw [← hb₂o, ← hb₁]
      exact hb₁o.symm.trans hor
    rw [_root_.Manifold.Orientation.neg_toFun] at hcontra
    exact Module.Ray.ne_neg_self _ hcontra.symm

variable {B : Bordism M (ClosedOrientedManifold.empty 3)}
  {D : W ≃ₘ^∞⟮𝓡∂ 4, collarModel 3⟯ B.carrier}
  (hD : IsOrientationPreserving oW.toOther B.orientation D)
include hD

/-- The two copies of a filling have the same signatures. -/
theorem isSignature_copy_iff (s : ℤ) :
    _root_.Manifold.IsSignature 1 oW s ↔ HasSignature B.orientation s := by
  rw [← B.isSignature_one_iff]
  have h := (oW.preserves_toOther_iff
    (_root_.Manifold.Orientation.ofOther B.orientation) D).1 hD
  exact ⟨fun hs => hs.map_diffeomorph D h ((finrank_collarModel 3).trans finrank_four.symm),
    fun hs => hs.map_diffeomorph D.symm h.diffeomorph_symm
      (finrank_four.trans (finrank_collarModel 3).symm)⟩

/-- Frames of the filling pulled to the copy and pushed back. -/
theorem push_comp_push_symm :
    (PositiveFrames.push (n := 4) hD (D.contMDiff.of_le (by simp))).comp
        (PositiveFrames.push hD.symm_diffeomorph (D.symm.contMDiff.of_le (by simp))) =
      ContinuousMap.id _ := by
  refine ContinuousMap.ext fun e => Subtype.ext (funext fun i => ?_)
  show tangentMap (𝓡∂ 4) (collarModel 3) D
    (tangentMap (collarModel 3) (𝓡∂ 4) D.symm (e.1 i)) = e.1 i
  rw [← Function.comp_apply (f := tangentMap (𝓡∂ 4) (collarModel 3) D),
    ← tangentMap_comp (D.contMDiff.mdifferentiable (by simp))
      (D.symm.contMDiff.mdifferentiable (by simp)),
    show (D : W → B.carrier) ∘ D.symm = id from funext D.apply_symm_apply, tangentMap_id]
  rfl

/-- The frame map of the other part of the library read back in its frame spaces. -/
theorem push_comp_frameMap :
    ((PositiveFrames.push (n := 4) hD (D.contMDiff.of_le (by simp))).comp
        (_root_.Manifold.OrientedFrameBundle.otherHomeomorph (o := oW) finrank_four :
          C(_, _))).comp (B.frameMap hD) =
      B.boundaryFrame.comp ((_root_.Manifold.OrientedFrameBundle.otherHomeomorph
        (o := _root_.Manifold.Orientation.ofOther M.orientation) finrank_three :
        C(_root_.Manifold.OrientedFrameBundle (_root_.Manifold.Orientation.ofOther M.orientation),
          PositiveFrames (_root_.Manifold.Orientation.ofOther M.orientation).toOther 3))) := by
  refine ContinuousMap.ext fun p => ?_
  let e := PositiveFrames.push (n := 4) hD.symm_diffeomorph (D.symm.contMDiff.of_le (by simp))
    (B.boundaryFrame (_root_.Manifold.OrientedFrameBundle.otherHomeomorph finrank_three p))
  show PositiveFrames.push hD (D.contMDiff.of_le (by simp))
    (_root_.Manifold.OrientedFrameBundle.otherHomeomorph finrank_four
    ((_root_.Manifold.OrientedFrameBundle.otherHomeomorph finrank_four).symm e)) = _
  rw [Homeomorph.apply_symm_apply]
  exact DFunLike.congr_fun (push_comp_push_symm hD) _

/-- The frame map in terms of the frame spaces of the other part of the library. -/
theorem frameMap_comp_symm :
    (B.frameMap hD).comp ((_root_.Manifold.OrientedFrameBundle.otherHomeomorph
        (o := _root_.Manifold.Orientation.ofOther M.orientation) finrank_three).symm :
        C(PositiveFrames (_root_.Manifold.Orientation.ofOther M.orientation).toOther 3, _)) =
      (((_root_.Manifold.OrientedFrameBundle.otherHomeomorph (o := oW) finrank_four).symm :
          C(_, _)).comp (PositiveFrames.push hD.symm_diffeomorph
            (D.symm.contMDiff.of_le (by simp)))).comp B.boundaryFrame := by
  refine ContinuousMap.ext fun p => ?_
  let h₃ := _root_.Manifold.OrientedFrameBundle.otherHomeomorph
    (o := _root_.Manifold.Orientation.ofOther M.orientation) finrank_three
  have he : h₃ (h₃.symm p) = p := h₃.apply_symm_apply p
  exact congrArg (fun q => (_root_.Manifold.OrientedFrameBundle.otherHomeomorph finrank_four).symm
    (PositiveFrames.push hD.symm_diffeomorph (D.symm.contMDiff.of_le (by simp))
      (B.boundaryFrame q))) he

/-- A connected spin filling of signature `8 k` in the other part of the library gives the Rokhlin invariant
`k` modulo two in this one. -/
theorem isRokhlinInvariantMod2_of_isSpinExtension [ConnectedSpace B.carrier]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    {σ : ManifoldSpinStructure M.orientation 3} {τ : ManifoldSpinStructure B.orientation 4}
    (hext : B.IsSpinExtension τ σ) {k : ℤ} (hk : HasSignature B.orientation (8 * k)) :
    Manifold3.IsRokhlinInvariantMod2 (_root_.Manifold.Orientation.ofOther M.orientation)
      (k : ZMod 2) := by
  have := hM.2.2.2.2.1
  have : T2Space W := D.toHomeomorph.symm.t2Space
  have : CompactSpace W := D.toHomeomorph.symm.compactSpace
  have : ConnectedSpace W := connectedSpace_iff_univ.2 (by
    simpa [D.symm.toHomeomorph.surjective.range_eq] using
      isConnected_range D.symm.toHomeomorph.continuous)
  obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨p₀, -⟩ := _root_.Manifold.OrientedFrameBundle.exists_proj_eq
    (_root_.Manifold.Orientation.ofOther M.orientation) (by simp) x
  let τ' := τ.pullback finrank_four hD (D.contMDiff.of_le (by simp))
  let τW := (_root_.Manifold.SpinStructureB.otherEquiv (B.outwardFrame hD p₀) finrank_four
    (by norm_num)).symm τ'
  let σW := (_root_.Manifold.SpinStructureB.otherEquiv p₀ finrank_three le_rfl).symm σ
  refine ⟨hM, inferInstance, p₀, σW, W, inferInstance, inferInstance, inferInstance,
    inferInstance, oW, B.boundaryMap D, B.outwardFrame hD, τW, k, inferInstance, inferInstance,
    B.contMDiff_boundaryMap D, B.isBoundaryOf_outwardFrame hD σW τW fun g => ?_,
    (isSignature_copy_iff hD _).2 hk, rfl⟩
  have key := signHom_comp_of_homotopic (B.outwardFrame_homotopic hD) p₀
    (push_comp_frameMap hD).symm τ.monodromy
  rw [hext] at key
  refine Eq.trans ?_ (DFunLike.congr_fun key g |>.trans ?_)
  · rfl
  · show _ = signHom (B.outwardFrame hD p₀) _ _
    refine congrArg (fun φ => signHom (B.outwardFrame hD p₀) φ
      (FundamentalGroup.map (B.outwardFrame hD) p₀ g)) (AddMonoidHom.ext fun a => ?_)
    exact congrArg τ.monodromy (singularHomologyMap_comp _ _ a)

end Canon.Bordism

namespace Manifold3

/-- The Rokhlin invariant `k` modulo two of this library gives an invariant `8 k` modulo sixteen
of the other. -/
theorem IsRokhlinInvariantMod2.exists_isRokhlinSpinInvariant {M : Canon.ClosedOrientedManifold 3}
    {c : ZMod 2}
    (h : IsRokhlinInvariantMod2 (Manifold.Orientation.ofOther M.orientation) c) :
    ∃ (k : ℤ) (σ : Canon.ManifoldSpinStructure M.orientation 3),
      c = (k : ZMod 2) ∧ Canon.IsRokhlinSpinInvariant σ ((8 * k : ℤ) : ZMod 16) := by
  obtain ⟨-, hMc, p₀, σ, W, _, _, _, _, oW, j, F, τ, k, _, _, hj,
    ⟨-, hje, hjr, ⟨hdim, hF, -⟩, hpull⟩, hsig, rfl⟩ := h
  have e0 : Fin.cast hdim 0 = Canon.Bordism.index4 0 := Fin.ext rfl
  have hbase : ∀ p, (F p).1.1 = j p.1.1 := fun p => (hF p).1
  have hout : ∀ p, Manifold.IsOutwardPointing (𝓡∂ 4) (F p).1.1
      (Manifold.OrientedFrameBundle.vec (F p) (Canon.Bordism.index4 0)) := fun p => by
    rw [← e0]
    exact (hF p).2.1
  have hsucc : ∀ p (i : Fin 3), (F p).1.2 (Canon.Bordism.index4 i.succ) =
      ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1 (Manifold.OrientedFrameBundle.vec p
        (Fin.cast Canon.Bordism.finrank_three.symm i))⟩ := fun p i => by
    rw [← (hF p).2.2]
    exact congrArg _ (Fin.ext rfl)
  obtain ⟨B, D, hD, rfl⟩ :=
    Canon.Bordism.exists_of_embedding hj hje hjr F hbase hout hsucc
  have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  have := Manifold.SpinStructureB.pathConnectedSpace_frames (F p₀)
  refine ⟨k, Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ, rfl, B,
    ((Manifold.SpinStructureB.otherEquiv (F p₀) Canon.Bordism.finrank_four (by norm_num))
      τ).pullback (by simp) hD.symm_diffeomorph (D.symm.contMDiff.of_le (by simp)), 8 * k, ?_,
    (Canon.Bordism.isSignature_copy_iff hD _).1 hsig, rfl⟩
  have hσ : σ.1 = τ.1.comp (FundamentalGroup.map F p₀) := MonoidHom.ext hpull
  have key := Canon.parityHom_comp_of_homotopic (B.homotopic_frameMap hD F hbase hsucc) p₀
    (B.frameMap_comp_symm hD).symm τ.1
  rw [← hσ] at key
  refine Eq.trans ?_ key
  refine AddMonoidHom.ext fun a => ?_
  simp only [Canon.ManifoldSpinStructure.pullback, AddMonoidHom.comp_apply,
    Canon.singularHomologyMap_comp]
  rfl

end Manifold3
