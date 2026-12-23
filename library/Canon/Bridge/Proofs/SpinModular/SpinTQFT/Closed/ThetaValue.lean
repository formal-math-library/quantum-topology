/-
The spin theta of a closed spin manifold as a spin linked bordism without link.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordismCongr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Closed.Model
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Closed.PartValue
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Closed

/-!
# The spin theta of a closed spin manifold

A spin bordism of the empty surface that is a closed connected spin manifold, read as a spin
linked bordism without link, has one piece, the manifold, and the class of the spin structure of
the piece is that of the spin manifold.  So its spin theta is the spin part times the power of `κ`
given by its weight.

## Main results

* `BordismB.SpinBordism.IsSpinManifold.isSpinThetaValue`
-/

open scoped Manifold ContDiff
open Module Set Function Polynomial Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB.SpinBordism.IsSpinManifold

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}

omit [ConnectedSpace M] [T2Space M] [CompactSpace M] in
/-- A carried loop of frames has the transport of the structure pulled back to the manifold. -/
theorem toFun_circleLoop_carried
    {X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toExtendedBordismB.toBordismB.carrier)
    (hΦ : o.Preserves X.toExtendedBordismB.toBordismB.orientation Φ)
    {q₀ : Manifold.RigidSpinStructure o}
    (hq : q₀.IsPullback Φ X.spin ∅)
    (a : C(Circle, Manifold.OrientedFrameBundle o))
    (δ : C(Circle, Manifold.OrientedFrameBundle X.toLinked.freeOrientation))
    (h : ∀ z, X.toExtendedBordismB.backFrame (δ z) =
      push hΦ (Φ.contMDiff.of_le (by simp)) (a z)) :
    X.toLinked.spin.toFun (FundamentalGroup.circleLoop δ) =
      q₀.toFun (FundamentalGroup.circleLoop a) := by
  obtain ⟨k, -, hk⟩ :=
    (Manifold.RigidSpinStructure.isPullback_iff hΦ (Φ.contMDiff.of_le (by simp))).1 hq
  have e := congrArg (fun τ : PathTransport _ ℤˣ =>
    τ.toFun (FundamentalGroup.circleLoop a)) hk
  simp only [Manifold.RigidSpinStructure.transport_toFun, PathTransport.gauge_toFun] at e
  rw [e, mul_comm (k _)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  exact X.spin.transport.toFun_congr _ _ fun t => h _

/-- The manifold read inside the bordism over `ℝ² × [0, ∞)`. -/
def pieceMap {X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toExtendedBordismB.toBordismB.carrier) :
    M → X.toLinked.bordism.carrier :=
  X.toExtendedBordismB.toBordismB.toOtherDiffeomorph ∘ Φ

/-- The manifold is the one piece of its spin linked bordism. -/
def singlePiece {X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toExtendedBordismB.toBordismB.carrier)
    (hΦ : o.Preserves X.toExtendedBordismB.toBordismB.orientation Φ) :
    X.toLinked.toLinkedBordism.ClosedPieces where
  n := 1
  piece _ := { carrier := M, orientation := o.toOther }
  map _ := pieceMap Φ
  link _ := Canon.FramedLink.emptyLink (𝓡 3) M
  isEmbedding _ := ⟨‹ConnectedSpace M›,
    X.toExtendedBordismB.toBordismB.toOtherDiffeomorph.injective.comp Φ.injective,
    fun x => (Φ.isLocalDiffeomorph x).comp _ _
      (X.toExtendedBordismB.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _),
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (Manifold.ModelChange.preserves_equiv _ _
        X.toExtendedBordismB.toBordismB.orientation)).comp
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hΦ)
      (X.toExtendedBordismB.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp))
      (Φ.mdifferentiable (by simp))⟩
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  cover := iUnion_eq_univ_iff.2 fun x =>
    ⟨0, Φ.symm (X.toExtendedBordismB.toBordismB.toOtherDiffeomorph.symm x),
      (congrArg X.toExtendedBordismB.toBordismB.toOtherDiffeomorph (Φ.apply_symm_apply _)).trans
        (X.toExtendedBordismB.toBordismB.toOtherDiffeomorph.apply_symm_apply x)⟩
  support_link _ :=
    (iUnion_eq_empty.2 fun i => i.elim0).trans
      ((congrArg _ X.toExtendedBordismB.support_link_toLinkedEmpty).trans preimage_empty).symm

omit [T2Space M] [CompactSpace M] in
/-- The class of the spin manifold is the class of the structure on the piece. -/
theorem isStructureClass_spinOffClass
    {X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toExtendedBordismB.toBordismB.carrier)
    (hΦ : o.Preserves X.toExtendedBordismB.toBordismB.orientation Φ)
    {q₀ : Manifold.RigidSpinStructure o} (hq : q₀.IsPullback Φ X.spin ∅) :
    Canon.SpinModular.IsStructureClass (o := o.toOther) X.toLinked.spin (pieceMap Φ)
      (WRT.spinOffClass (q₀.spinStructure p₀) (Canon.FramedLink.emptyLink (𝓡 3) M).image) := by
  intro γ δ hδ
  let W := X.toExtendedBordismB.toBordismB
  have hcΦ : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hsd : MDifferentiable (Canon.collarModel 2) (𝓡∂ (2 + 1)) W.toOtherDiffeomorph.symm :=
    W.toOtherDiffeomorph.symm.mdifferentiable (by simp)
  have hfd : MDifferentiable (𝓡 3) (Canon.collarModel 2) (pieceMap Φ) :=
    (W.toOtherDiffeomorph.mdifferentiable (by simp)).comp (Φ.mdifferentiable (by simp))
  let a : C(Circle, Manifold.OrientedFrameBundle o) :=
    ⟨fun z => (otherHomeomorph (o := o) finrank_euclideanSpace_fin).symm (γ z).1,
      (otherHomeomorph (o := o) finrank_euclideanSpace_fin).symm.continuous.comp
        (continuous_subtype_val.comp γ.continuous)⟩
  have hd : ∀ z, X.toExtendedBordismB.backFrame (δ z) = push hΦ hcΦ (a z) := fun z => by
    have hent : ∀ k, (X.toExtendedBordismB.backFrame (δ z)).1.2 k =
        (push hΦ hcΦ (a z)).1.2 k := fun k => by
      refine (tangentMap_comp_at (f := Subtype.val) (g := W.toOtherDiffeomorph.symm) _
        (hsd _) ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)).trans ?_
      refine (congrArg (tangentMap (Canon.collarModel 2) (𝓡∂ (2 + 1)) W.toOtherDiffeomorph.symm)
        (hδ z _ (Fin.cast finrank_euclideanSpace_fin k) rfl)).trans ?_
      refine (tangentMap_comp_at _ (hsd _) (hfd _)).symm.trans ?_
      exact congrArg (fun g : M → W.carrier => tangentMap (𝓡 3) (𝓡∂ (2 + 1)) g
        ((γ z).1.1 (Fin.cast finrank_euclideanSpace_fin k)))
        (funext fun x => W.toOtherDiffeomorph.symm_apply_apply (Φ x))
    have hfoot : ∀ p : Manifold.OrientedFrameBundle W.orientation,
        p.1.1 = (p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0)).proj := fun p =>
      p.2.elim fun _ hb => (congrArg Bundle.TotalSpace.proj (hb.2 _)).symm
    exact Subtype.ext (Prod.ext (((hfoot _).trans (congrArg _ (hent _))).trans (hfoot _).symm)
      (funext hent))
  have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ a
  rw [WRT.spinOffClass, AddMonoidHom.comp_apply, Canon.singularHomologyMap_closedCurveClass,
    toFun_circleLoop_carried Φ hΦ hq a δ hd, ← q₀.spinStructure_representsLoop hg,
    ← Manifold.SpinStructureB.monodromy_closedCurveClass finrank_euclideanSpace_fin _ hg]
  exact congrArg _ (congrArg _ (ContinuousMap.ext fun z =>
    ((otherHomeomorph (o := o) finrank_euclideanSpace_fin).apply_symm_apply _).symm))

/-- **The spin theta of a closed spin manifold is `η` times its spin part**, times `κ` to the power
of the weight. -/
theorem isSpinThetaValue
    {X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    {σ : Manifold.SpinStructureB o p₀} (h : X.toSpinBordism.IsSpinManifold σ) {r : ℕ} {A : ℂˣ}
    {w : ℂ} (hw : WRT.IsSpinPartValue r A σ w) :
    ConnectedSpace X.toExtendedBordismB.toBordismB.carrier ∧
      X.toLinked.IsSpinThetaValue r A
        (WRT.kappa (2 * r) A ^ X.toExtendedBordismB.weight * (WRT.eta (2 * r) A * w)) := by
  dsimp only [BordismB.SpinBordism.IsSpinManifold, SpinBordism.IsSpinManifoldAlong,
    ExtendedSpinBordism.toSpinBordism] at h
  obtain ⟨hc, Φ, p₁, hΦ, hp⟩ := h
  obtain ⟨q₀, rfl⟩ := Manifold.RigidSpinStructure.exists_eq_spinStructure σ
  have hq := (Manifold.RigidSpinStructure.isPullback_spinStructure_iff hΦ
    (Φ.contMDiff.of_le (by simp)) _ _).1 hp
  refine ⟨hc, singlePiece Φ hΦ, fun _ => WRT.eta (2 * r) A * w,
    fun _ => ⟨_, isStructureClass_spinOffClass (p₀ := p₀) Φ hΦ hq, ?_⟩, ?_⟩
  · exact (congrArg₂ (fun P e => Canon.SpinModular.IsSpinPairValue r A o.toOther
      (Canon.FramedLink.emptyLink (𝓡 3) M) P e
      (WRT.spinOffClass (q₀.spinStructure p₀)
        (Canon.FramedLink.emptyLink (𝓡 3) M).image) (WRT.eta (2 * r) A * w))
      (funext fun i => i.elim0) (funext fun i => i.elim0)).mp
      (WRT.isSpinPairValue_of_isSpinPartValue hw)
  · rw [WRT.kappa_eq_bhmvKappa]
    exact congrArg _ (Fin.prod_univ_one fun _ => WRT.eta (2 * r) A * w).symm

end BordismB.SpinBordism.IsSpinManifold

end
