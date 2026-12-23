/-
Rigid spin structures on open parts of manifolds, and maps between open parts.
-/
import Canon.Lemmas.SpinTQFT.Rigid.ClosedGluing
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Maps between open parts of manifolds

A map that carries an open part `U` of one manifold into an open part `U'` of another restricts to
a map of `U` to `U'`.  Its differential is that of the map, so it preserves the restricted
orientations where the map preserves orientation, and it carries frames as the map does.

## Main definitions

* `Manifold.opensMap f h`: the restricted map.
* `Manifold.OrientedFrameBundle.toPart g hg`: frames over the part as frames of the part.

## Main results

* `Manifold.Orientation.Preserves.opensMap`
-/

open scoped Manifold ContDiff
open Module TopologicalSpace

noncomputable section

namespace Manifold

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M']
  {U : Opens M} {U' : Opens M'} {f : M → M'}

/-- The map of open parts that a map restricts to. -/
def opensMap (f : M → M') (h : ∀ x ∈ U, f x ∈ U') : U → U' :=
  fun x => ⟨f x, h x x.2⟩

@[simp]
theorem coe_opensMap (h : ∀ x ∈ U, f x ∈ U') (x : U) : (opensMap f h x : M') = f x :=
  rfl

/-- The restriction of a continuously differentiable map is continuously differentiable. -/
theorem contMDiff_opensMap {n : ℕ∞ω} (hc : ContMDiff I I' n f) (h : ∀ x ∈ U, f x ∈ U') :
    ContMDiff I I' n (opensMap f h) := fun x =>
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (P := ContDiffWithinAtProp I I' n)
    (opensMap f h) ..).1
    ((hc.comp contMDiff_subtype_val).contMDiffAt (x := x))

/-- The differential of a restricted map is the differential of the map. -/
theorem mfderiv_opensMap (hc : ContMDiff I I' 1 f) (h : ∀ x ∈ U, f x ∈ U') (x : U) :
    (mfderiv I I' (opensMap f h) x : E →L[ℝ] E) = mfderiv I I' f (x : M) := by
  have hval : mfderiv I I' (Subtype.val ∘ opensMap f h) x =
      (mfderiv I I' f (x : M)).comp (mfderiv I I (Subtype.val : U → M) x) :=
    mfderiv_comp x (hc.mdifferentiable one_ne_zero _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
  have hres : mfderiv I I' (Subtype.val ∘ opensMap f h) x =
      (mfderiv I' I' (Subtype.val : U' → M') (opensMap f h x)).comp
        (mfderiv I I' (opensMap f h) x) :=
    mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((contMDiff_opensMap hc h).mdifferentiable one_ne_zero _)
  rw [mfderiv_opens_subtype_val] at hval hres
  exact hres.symm.trans hval

variable [IsManifold I 1 M] [IsManifold I' 1 M'] {o : Orientation I M} {o' : Orientation I' M'}

/-- The restriction of a map that preserves orientation on the part preserves the restricted
orientations. -/
theorem Orientation.Preserves.opensMap (hc : ContMDiff I I' 1 f) (h : ∀ x ∈ U, f x ∈ U')
    (hf : ∀ x ∈ U, o.PreservesAt o' f x) :
    (o.restrictOpens U).Preserves (o'.restrictOpens U') (Manifold.opensMap f h) := fun x => by
  obtain ⟨A, hA, hAo⟩ := hf x x.2
  exact ⟨A, fun v => (hA v).trans (DFunLike.congr_fun (mfderiv_opensMap hc h x) v).symm, hAo⟩

namespace OrientedFrameBundle

variable [FiniteDimensional ℝ E] {Z : Type*} [TopologicalSpace Z]

/-- The inclusion of an open part carries frames by an embedding. -/
theorem isEmbedding_push_val (o : Orientation I M) (U : Opens M) :
    Topology.IsEmbedding
      (push (o.restrictOpens_preserves U) (contMDiff_subtype_val (n := 1) (U := U))) :=
  isEmbedding_push _ _ Topology.IsEmbedding.subtypeVal

omit [FiniteDimensional ℝ E] in
/-- Carrying by a restricted map and then including is including and then carrying by the map. -/
theorem push_val_push_opensMap {f : M → M'} (hc : ContMDiff I I' 1 f) (h : ∀ x ∈ U, f x ∈ U')
    (hf : o.Preserves o' f) (a : OrientedFrameBundle (o.restrictOpens U)) :
    push (o'.restrictOpens_preserves U') (contMDiff_subtype_val (n := 1) (U := U'))
        (push (Orientation.Preserves.opensMap hc h fun x _ => hf x) (contMDiff_opensMap hc h) a) =
      push hf hc (push (o.restrictOpens_preserves U)
        (contMDiff_subtype_val (n := 1) (U := U)) a) := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  show tangentMap I' I' (Subtype.val : U' → M') (tangentMap I I' (opensMap f h) (a.1.2 _)) =
    tangentMap I I' f (tangentMap I I (Subtype.val : U → M) (a.1.2 _))
  refine (tangentMap_comp_at _ ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    ((contMDiff_opensMap hc h).mdifferentiable one_ne_zero _)).symm.trans ?_
  exact tangentMap_comp_at _ (hc.mdifferentiable one_ne_zero _)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)

/-- A continuous family of frames over an open part as frames of the part. -/
def toPart (g : C(Z, OrientedFrameBundle o)) (hg : ∀ z, proj (g z) ∈ U) :
    C(Z, OrientedFrameBundle (o.restrictOpens U)) :=
  g.liftOfEmbedding (isEmbedding_push_val o U) fun z =>
    mem_range_push _ _ _ ⟨⟨_, hg z⟩, rfl⟩

@[simp]
theorem push_toPart (g : C(Z, OrientedFrameBundle o)) (hg : ∀ z, proj (g z) ∈ U) (z : Z) :
    push (o.restrictOpens_preserves U) (contMDiff_subtype_val (n := 1) (U := U))
      (toPart g hg z) = g z :=
  ContinuousMap.apply_liftOfEmbedding (isEmbedding_push_val o U) g _ z

@[simp]
theorem coe_proj_toPart (g : C(Z, OrientedFrameBundle o)) (hg : ∀ z, proj (g z) ∈ U) (z : Z) :
    ((proj (o := o.restrictOpens U) (toPart g hg z) : U) : M) = proj (g z) :=
  congrArg (fun p : OrientedFrameBundle o => proj p) (push_toPart g hg z)

end OrientedFrameBundle

namespace RigidSpinStructure

open OrientedFrameBundle

/-- Along frames prescribed by a pull-back the transports are those of the image frames. -/
theorem IsPullback.comap_transport_eq {Z : Type max u v} [TopologicalSpace Z]
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {A : Set (OrientedFrameBundle o)}
    (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f) (h : q.IsPullback f q' A)
    (a : C(Z, OrientedFrameBundle o)) (ha : ∀ z, a z ∈ A) :
    q'.transport.comap ((push hf hc).comp a) = q.transport.comap a := by
  obtain ⟨k, hk, e⟩ := (isPullback_iff hf hc).1 h
  rw [e, PathTransport.comap_gauge, show k ∘ a = fun _ => 1 from funext fun z => hk _ (ha z),
    PathTransport.gauge_one, PathTransport.comap_comp]

end RigidSpinStructure

end Manifold

end
