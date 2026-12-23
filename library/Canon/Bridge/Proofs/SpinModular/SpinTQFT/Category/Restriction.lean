/-
Spin structures restricted to the ends of a linked bordism.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr

/-!
# Restrictions to the ends

The adapted frames of an end turn when the frames of the end turn, so a spin structure in rigid
form on the complement of a link restricts to one on each end.

## Main definitions

* `Canon.LinkedBordism.restrictIn M q`, `Canon.LinkedBordism.restrictOut M q`.
-/

open scoped Manifold ContDiff
open Set Function Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {oR : Orientation I R} {oP : Orientation J P}

/-- A slice of a turned frame is the turned slice. -/
theorem slice_rotationLoop (r : R) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I r))
    (hb : b.orientation = oR.toFun r) (p : OrientedFrameBundle oP) (i j : Fin (finrank ℝ F))
    (hij : i ≠ j) (z : Circle) :
    slice oP r b hb (rotationLoop p i j hij z) =
      rotationLoop (slice oP r b hb p) (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inr i))
        (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inr j))
        (fun e => hij (Sum.inr_injective ((_root_.Orientation.finSumFinrankEquiv ℝ E F).injective e)))
        z := by
  refine eq_of_forall_vec_eq _ _ rfl fun k => ?_
  obtain ⟨l, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective k
  show (vec (slice oP r b hb (rotationLoop p i j hij z)) _ : E × F) =
    rotatedVec (slice oP r b hb p) _ _ z _
  have hl : ∀ (q : OrientedFrameBundle oP) (a : Fin (finrank ℝ E)),
      (vec (slice oP r b hb q) (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inl a)) : E × F) =
        (b a, 0) := fun q a => congrArg (fun v : TangentBundle (I.prod J) (R × P) => (v.2 : E × F))
      (slice_inl r b hb q a)
  have hr : ∀ (q : OrientedFrameBundle oP) (a : Fin (finrank ℝ F)),
      (vec (slice oP r b hb q) (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inr a)) : E × F) =
        (0, vec q a) := fun q a => congrArg (fun v : TangentBundle (I.prod J) (R × P) => (v.2 : E × F))
      (slice_inr r b hb q a)
  cases l with
  | inl a =>
    simp only [rotatedVec, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, if_false]
    exact (hl _ a).trans (hl p a).symm
  | inr a =>
    refine (hr _ a).trans ?_
    show ((0 : E), (rotatedVec p i j z a : F)) = _
    have key : ∀ (c d : ℝ) (u v : F),
        ((0 : E), c • u + d • v) = (c • ((0 : E), u) + d • ((0 : E), v) : E × F) := fun c d u v => by
      simp
    simp only [rotatedVec, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
    split_ifs
    · rw [hr, hr]
      exact key _ _ _ _
    · rw [hr, hr]
      exact key _ _ _ _
    · exact (hr p a).symm

end Manifold.OrientedFrameBundle

namespace Canon.LinkedBordism

variable {S T : BordismB.ExtendedSurface} (M : LinkedBordism S.toOther T.toOther)

/-- A turn of a plane of a frame of an end turns a plane of the adapted frame. -/
theorem rigid_comap_slice {P : BordismB.ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × P.carrier → M.bordism.carrier}
    {oR : _root_.Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1)}
    (hc : (oR.prod P.orientation).Preserves M.bordism.orientationB c)
    (hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) 1 c)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace (𝓡∂ 1) (0 : EuclideanHalfSpace 1)))
    (hb : b.orientation = oR.toFun 0)
    (g : C(_root_.Manifold.OrientedFrameBundle P.orientation,
      _root_.Manifold.OrientedFrameBundle M.freeOrientation))
    (hg : ∀ p, push (M.bordism.orientationB.restrictOpens_preserves M.linkFree)
      (contMDiff_subtype_val (n := 1)) (g p) =
        pushMap hc hcd Bordism.finrank_collar_eq (slice P.orientation 0 b hb p))
    (q : _root_.Manifold.RigidSpinStructure M.freeOrientation)
    (p : _root_.Manifold.OrientedFrameBundle P.orientation) (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
    (hij : i ≠ j) :
    (q.transport.comap g).toFun (FundamentalGroup.circleLoop (rotationLoop p i j hij)) = -1 := by
  let e := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2))
  have hne : Fin.cast Bordism.finrank_collar_eq (e (Sum.inr i)) ≠
      Fin.cast Bordism.finrank_collar_eq (e (Sum.inr j)) := fun h =>
    hij (Sum.inr_injective (e.injective (Fin.cast_injective _ h)))
  refine (q.transport.toFun_congr _ (FundamentalGroup.circleLoop (rotationLoop (g p) _ _ hne))
    fun t => ?_).trans (q.map_rotationLoop _ _ _ _)
  refine (isEmbedding_push_val M.bordism.orientationB M.linkFree).injective ((hg _).trans ?_)
  refine (congrArg (pushMap hc hcd Bordism.finrank_collar_eq)
    (slice_rotationLoop 0 b hb p i j hij _)).trans ?_
  refine (DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := hc) (hc := hcd)
    (h := Bordism.finrank_collar_eq) (slice P.orientation 0 b hb p) _) _).trans ?_
  rw [← hg p]
  exact (DFunLike.congr_fun (pushMap_comp_rotationLoop
    (hf := M.bordism.orientationB.restrictOpens_preserves M.linkFree)
    (hc := contMDiff_subtype_val (n := 1)) (h := rfl) (g p) hne) _).symm

/-- The restriction of a spin structure on the complement to the incoming end. -/
def restrictIn (q : _root_.Manifold.RigidSpinStructure M.freeOrientation) :
    _root_.Manifold.RigidSpinStructure S.surface.orientation :=
  .ofTransport (q.transport.comap M.inFreeFrame) fun p i j hij =>
    M.rigid_comap_slice M.bordism.preserves_inCollar_swap
      ((Bordism.isLocalDiffeomorph_comp_swap M.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le
        (by simp)) _ _ M.inFreeFrame (push_toPart M.bordism.inFrame _) q p i j hij

/-- The restriction of a spin structure on the complement to the outgoing end. -/
def restrictOut (q : _root_.Manifold.RigidSpinStructure M.freeOrientation) :
    _root_.Manifold.RigidSpinStructure T.surface.orientation :=
  .ofTransport (q.transport.comap M.outFreeFrame) fun p i j hij =>
    M.rigid_comap_slice M.bordism.preserves_outCollar_swap
      ((Bordism.isLocalDiffeomorph_comp_swap M.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le
        (by simp)) _ _ M.outFreeFrame (push_toPart M.bordism.outFrame _) q p i j hij

@[simp]
theorem transport_restrictIn (q : _root_.Manifold.RigidSpinStructure M.freeOrientation) :
    (M.restrictIn q).transport = q.transport.comap M.inFreeFrame :=
  rfl

@[simp]
theorem transport_restrictOut (q : _root_.Manifold.RigidSpinStructure M.freeOrientation) :
    (M.restrictOut q).transport = q.transport.comap M.outFreeFrame :=
  rfl

end Canon.LinkedBordism

end
