/-
Closed spin manifolds as spin bordisms of the empty spin surface.
-/
import Canon.Bordism.SpinExtendedTQFT
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Manifold.OverHalfSpaceT2
import Canon.Lemmas.Manifold.RigidSpinClasses
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Closed spin manifolds as spin bordisms

On connected manifolds a pull-back of rigid spin structures up to isomorphism is a pull-back of
their classes.  So every closed connected spin manifold with every weight is a spin bordism from
the empty spin surface to itself, and any two such bordisms of one weight are diffeomorphic as
spin bordisms.

## Main results

* `Manifold.RigidSpinStructure.isPullback_spinStructure_iff`
* `BordismB.exists_isSpinManifold`
* `BordismB.SpinBordism.IsSpinManifold.exists_diffeomorph`
* `BordismB.SpinFunctor.map_eq_of_isSpinManifold`
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold.RigidSpinStructure

open OrientedFrameBundle

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {H' : Type u} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
  {p₀ : OrientedFrameBundle o} {p₀' : OrientedFrameBundle o'}

open CategoryTheory in
omit [ConnectedSpace M'] in
/-- The class of a rigid structure has on a free loop the transport once around it. -/
theorem spinStructure_representsLoop (q : RigidSpinStructure o)
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} {γ : C(Circle, OrientedFrameBundle o)}
    (h : FundamentalGroup.RepresentsLoop g γ) :
    (q.spinStructure p₀).1 g = q.toFun (FundamentalGroup.circleLoop γ) := by
  obtain ⟨u, hu⟩ := FundamentalGroup.representsLoop_iff_exists_hom.1 h
  have h1 : q.onClasses (Groupoid.inv u) * q.onClasses u = 1 := by
    rw [← q.onClasses_trans]
    exact (congrArg q.onClasses (Groupoid.inv_comp u)).trans (q.map_refl _)
  have h2 : q.onClasses (Groupoid.inv u ≫ FundamentalGroup.toArrow g ≫ u) =
      q.onClasses (Groupoid.inv u) *
        (q.onClasses (FundamentalGroup.toPath g) * q.onClasses u) := by
    rw [← q.onClasses_trans, ← q.onClasses_trans]
    rfl
  rw [show q.toFun (FundamentalGroup.circleLoop γ) =
      q.onClasses (FundamentalGroup.toArrow (FundamentalGroup.circleClass γ)) from rfl,
    ← hu, h2, mul_left_comm, h1, mul_one]
  rfl

omit [ConnectedSpace M] [ConnectedSpace M'] in
/-- Carried loops have the transport of the exact pull-back. -/
private theorem toFun_circleLoop_comap (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (q' : RigidSpinStructure o') (γ : C(Circle, OrientedFrameBundle o)) :
    q'.toFun (FundamentalGroup.circleLoop ((push hf hc).comp γ)) =
      (comap hf hc q').toFun (FundamentalGroup.circleLoop γ) :=
  q'.transport.toFun_congr (FundamentalGroup.circleLoop ((push hf hc).comp γ))
    ((FundamentalGroup.circleLoop γ).map (push hf hc).continuous) fun _ => rfl

/-- **On connected manifolds pull-backs of rigid structures up to isomorphism are pull-backs of
their classes.** -/
theorem isPullback_spinStructure_iff (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (q : RigidSpinStructure o) (q' : RigidSpinStructure o') :
    GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) (q.spinStructure p₀) f
        (q'.spinStructure p₀') ↔ q.IsPullback f q' ∅ := by
  have key : q.IsPullback f q' ∅ ↔ q.spinStructure p₀ = (comap hf hc q').spinStructure p₀ := by
    rw [← isPullback_id_empty_iff_spinStructure_eq, isPullback_id_iff, isPullback_iff hf hc]
    exact exists_congr fun k => and_congr_right fun _ =>
      ⟨fun e => transport_injective e, fun e => congrArg transport e⟩
  rw [key]
  constructor
  · intro h
    refine Subtype.ext (MonoidHom.ext fun g => ?_)
    obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self g
    obtain ⟨γ', hi, hv⟩ := h γ
    have hγ' : γ' = (push hf hc).comp γ := ContinuousMap.ext fun z =>
      IsImageFrame.eq (hi z) (isImageFrame_push hf hc (γ z))
    subst hγ'
    have : PathConnectedSpace (OrientedFrameBundle o') := ⟨⟨p₀'⟩, OrientedFrameBundle.joined⟩
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop p₀' ((push hf hc).comp γ)
    exact (hv g g' hγ hg').trans ((spinStructure_representsLoop q' hg').trans
      ((toFun_circleLoop_comap hf hc q' γ).trans (spinStructure_representsLoop _ hγ).symm))
  · intro h γ
    refine ⟨(push hf hc).comp γ, fun z => isImageFrame_push hf hc (γ z), fun g g' hg hg' => ?_⟩
    exact (congrArg (fun s : SpinStructureB o p₀ => s.1 g) h).trans
      ((spinStructure_representsLoop _ hg).trans
        ((toFun_circleLoop_comap hf hc q' γ).symm.trans
          (spinStructure_representsLoop q' hg').symm))

omit [ConnectedSpace M] [ConnectedSpace M'] in
/-- A structure pulls back along a map to its exact pull-back along a retraction. -/
theorem isPullback_comap_of_leftInverse {g : M' → M} (hf : o.Preserves o' f)
    (hg : o'.Preserves o g) (hc : ContMDiff I I' 1 f) (hd : ContMDiff I' I 1 g)
    (hgf : g ∘ f = id) (q : RigidSpinStructure o) :
    q.IsPullback f (comap hg hd q) Set.univ := by
  refine (isPullback_iff hf hc).2 ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
  have hi : (push hg hd).comp (push hf hc) = ContinuousMap.id (OrientedFrameBundle o) :=
    ContinuousMap.ext fun p =>
      (push_push hf hg (hgf ▸ Orientation.Preserves.id o) hc hd p).trans
        ((isImageFrame_push _ _ p).eq ⟨(congrFun hgf _).symm, fun i => by
          rw [hgf, tangentMap_id]; rfl⟩)
  rw [transport_comap, ← PathTransport.comap_comp, hi]
  exact (PathTransport.gauge_one _).symm

end Manifold.RigidSpinStructure

namespace BordismB

/-- A bordism between empty surfaces has no frames of ends. -/
theorem endFrames_eq_empty {m : ℕ} {S T : ClosedOrientedManifold m} [IsEmpty S.carrier]
    [IsEmpty T.carrier] (W : BordismB S T) : W.endFrames = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h =>
    h.elim (fun ⟨p, _⟩ => isEmptyElim p.1.1) fun ⟨p, _⟩ => isEmptyElim p.1.1

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}

/-- **Every closed connected spin manifold with every weight is a spin bordism of the empty
surface.** -/
theorem exists_isSpinManifold [T2Space M] [CompactSpace M] (σ : Manifold.SpinStructureB o p₀)
    (n : ℤ) :
    ∃ X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty,
      X.toSpinBordism.IsSpinManifold σ ∧ X.toExtendedBordismB.weight = n := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q₀, rfl⟩ := Manifold.RigidSpinStructure.exists_eq_spinStructure σ
  let Φ := Manifold.OverHalfSpace.diffeomorph (2 + 1) M ∞
  have hΦ : o.Preserves (Manifold.OverHalfSpace.orientation (2 + 1) o) Φ :=
    Manifold.ModelChange.preserves_equiv _ _ o
  have hΨ : (Manifold.OverHalfSpace.orientation (2 + 1) o).Preserves o Φ.symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ o
  have hc : ContMDiff (𝓡 (2 + 1)) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡 (2 + 1)) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  have : ConnectedSpace (Manifold.OverHalfSpace (2 + 1) M) :=
    Φ.surjective.connectedSpace Φ.continuous
  let X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty :=
    .mk ⟨ofClosed (Manifold.OverHalfSpace (2 + 1) M)
        (Manifold.OverHalfSpace.orientation (2 + 1) o), n⟩
      (Manifold.RigidSpinStructure.comap hΨ hd q₀) (fun p _ _ => isEmptyElim p.1.1)
      (fun p _ _ => isEmptyElim p.1.1)
  exact ⟨X, ⟨this, Φ, Manifold.OrientedFrameBundle.push hΦ hc p₀, hΦ,
    (Manifold.RigidSpinStructure.isPullback_spinStructure_iff hΦ hc _ _).2
      ((Manifold.RigidSpinStructure.isPullback_comap_of_leftInverse hΦ hΨ hc hd
        (funext Φ.symm_apply_apply) q₀).mono (Set.subset_univ _))⟩, rfl⟩

/-- **Two spin bordisms that are one closed spin manifold are diffeomorphic.** -/
theorem SpinBordism.IsSpinManifold.exists_diffeomorph
    {σ : Manifold.SpinStructureB o p₀} {X X' : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (h : X.toSpinBordism.IsSpinManifold σ) (h' : X'.toSpinBordism.IsSpinManifold σ) :
    ∃ ψ : X.toExtendedBordismB.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        X'.toExtendedBordismB.toBordismB.carrier,
      X.toExtendedBordismB.toBordismB.orientation.Preserves
          X'.toExtendedBordismB.toBordismB.orientation ψ ∧
        X.spin.IsPullback ψ X'.spin X.toExtendedBordismB.toBordismB.endFrames := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  dsimp only [SpinBordism.IsSpinManifold, SpinBordism.IsSpinManifoldAlong,
    ExtendedSpinBordism.toSpinBordism] at h h'
  obtain ⟨_, Φ, p₁, hΦ, hp⟩ := h
  obtain ⟨_, Φ', p₁', hΦ', hp'⟩ := h'
  obtain ⟨q₀, rfl⟩ := Manifold.RigidSpinStructure.exists_eq_spinStructure σ
  have hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hc' : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ' := Φ'.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  have hΨ : X.toExtendedBordismB.toBordismB.orientation.Preserves o Φ.symm :=
    fun y => Manifold.Orientation.PreservesAt.of_comp_left (hΦ (Φ.symm y))
      (by
        rw [show ⇑Φ ∘ ⇑Φ.symm = id from funext Φ.apply_symm_apply]
        exact X.toExtendedBordismB.toBordismB.orientation.preservesAt_id y)
      (hc.mdifferentiable one_ne_zero _) (hd.mdifferentiable one_ne_zero _)
  have hψ : X.toExtendedBordismB.toBordismB.orientation.Preserves
      X'.toExtendedBordismB.toBordismB.orientation (Φ' ∘ Φ.symm) := fun x =>
    (hΦ' (Φ.symm x)).comp (hΨ x) (hc'.mdifferentiable one_ne_zero _)
      (hd.mdifferentiable one_ne_zero _)
  refine ⟨Φ.symm.trans Φ', hψ, ?_⟩
  rw [endFrames_eq_empty]
  have h₁ := ((Manifold.RigidSpinStructure.isPullback_spinStructure_iff hΦ hc _ _).1 hp).symm
    hΦ hΨ hc hd Φ.apply_symm_apply Φ.symm_apply_apply
  exact (h₁.comp hΨ hΦ' hψ hd hc'
    ((Manifold.RigidSpinStructure.isPullback_spinStructure_iff hΦ' hc' _ _).1 hp')
    fun _ ⟨_, hmem, _⟩ => hmem.elim).mono (Set.empty_subset _)

/-- A functor has one map on the spin bordisms of one weight that are one closed spin
manifold. -/
theorem SpinFunctor.map_eq_of_isSpinManifold (Z : SpinFunctor)
    {σ : Manifold.SpinStructureB o p₀} {X X' : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (h : X.toSpinBordism.IsSpinManifold σ) (h' : X'.toSpinBordism.IsSpinManifold σ)
    (hw : X.toExtendedBordismB.weight = X'.toExtendedBordismB.weight) : Z.map X = Z.map X' := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  obtain ⟨ψ, hψ, hs⟩ := h.exists_diffeomorph h'
  exact Z.map_congr X X' ψ hψ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩ hw hs

end BordismB

end
