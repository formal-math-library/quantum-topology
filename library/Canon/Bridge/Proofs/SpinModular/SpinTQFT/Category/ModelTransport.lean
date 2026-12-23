/-
Spin structures in rigid form pulled back along maps that change the model space.
-/
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# Spin structures along maps between different models

An orientation-preserving map between manifolds over models of one dimension carries frames to
frames and turns of planes to turns of planes, so it pulls spin structures in rigid form back.

## Main definitions

* `Manifold.RigidSpinStructure.comapModel hf hc h q`: the exact pull-back.

## Main results

* `Manifold.RigidSpinStructure.IsPullback.comapModel`: pull-backs along a commuting square.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''}
  {f : M → M'} {g : M' → M''}

namespace OrientedFrameBundle

/-- Carrying twice, whatever the models, is carrying by the composite. -/
theorem pushMap_pushMap (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hgf : o.Preserves o'' (g ∘ f)) (hc : ContMDiff I I' 1 f) (hd : ContMDiff I' I'' 1 g)
    (h : finrank ℝ E = finrank ℝ E') (h' : finrank ℝ E' = finrank ℝ E'')
    (p : OrientedFrameBundle o) :
    pushMap hg hd h' (pushMap hf hc h p) = pushMap hgf (hd.comp hc) (h.trans h') p := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  show tangentMap I' I'' g (tangentMap I I' f (p.1.2 _)) = tangentMap I I'' (g ∘ f) (p.1.2 _)
  exact (tangentMap_comp_at _ (hd.mdifferentiable (by simp) _)
    (hc.mdifferentiable (by simp) _)).symm

/-- Equal maps carry frames alike. -/
theorem pushMap_congr {f' : M → M'} (e : f = f') (hf : o.Preserves o' f)
    (hf' : o.Preserves o' f') (hc : ContMDiff I I' 1 f) (hc' : ContMDiff I I' 1 f')
    (h : finrank ℝ E = finrank ℝ E') : pushMap hf hc h = pushMap hf' hc' h := by
  subst e
  rfl

end OrientedFrameBundle

namespace RigidSpinStructure

open OrientedFrameBundle

/-- The exact pull-back of a spin structure in rigid form along an orientation-preserving map
between manifolds over models of one dimension. -/
def comapModel (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') (q : RigidSpinStructure o') : RigidSpinStructure o :=
  ofTransport (q.transport.comap (pushMap hf hc h)) fun p i j hij =>
    (q.transport.toFun_congr
        ((FundamentalGroup.circleLoop (rotationLoop p i j hij)).map (pushMap hf hc h).continuous)
        (FundamentalGroup.circleLoop (rotationLoop (pushMap hf hc h p) (Fin.cast h i) (Fin.cast h j)
          (fun e => hij (Fin.cast_injective h e)))) fun _ =>
      DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := hf) (hc := hc) (h := h) p hij)
        _).trans
      (q.map_rotationLoop _ _ _ _)

@[simp]
theorem transport_comapModel (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') (q : RigidSpinStructure o') :
    (comapModel hf hc h q).transport = q.transport.comap (pushMap hf hc h) :=
  rfl

section Square

variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {N' : Type} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' 1 N']
  {oN : Orientation I N} {oN' : Orientation I' N'} {k : N → N'} {φ : M → N} {ψ : M' → N'}

/-- A pull-back along `ψ` gives one of the exact pull-backs along a map `φ` with `k ∘ φ = ψ ∘ f`,
relative to the frames that `f` carries into the fixed ones. -/
theorem IsPullback.comapModel (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (hk : oN.Preserves oN' k) (hd : ContMDiff I I' 1 k) (h : finrank ℝ E = finrank ℝ E')
    (hφ : o.Preserves oN φ) (hφc : ContMDiff I I 1 φ) (hψ : o'.Preserves oN' ψ)
    (hψc : ContMDiff I' I' 1 ψ) (e : k ∘ φ = ψ ∘ f) {q : RigidSpinStructure o'}
    {q' : RigidSpinStructure oN'} {A : Set (OrientedFrameBundle o')}
    (hq : q.IsPullback ψ q' A) {B : Set (OrientedFrameBundle o)}
    (hB : ∀ p ∈ B, pushMap hf hc h p ∈ A) :
    (q.comapModel hf hc h).IsPullback φ (q'.comapModel hk hd h) B := by
  obtain ⟨m, hm, eq⟩ := (isPullback_iff hψ hψc).1 hq
  refine (isPullback_iff hφ hφc).2 ⟨m ∘ pushMap hf hc h, fun p hp => hm _ (hB p hp), ?_⟩
  rw [transport_comapModel, transport_comapModel, eq, PathTransport.comap_gauge,
    ← PathTransport.comap_comp, ← PathTransport.comap_comp]
  refine congrArg₂ PathTransport.gauge (congrArg _ (ContinuousMap.ext fun p => ?_)) rfl
  have h₁ : o.Preserves oN' (ψ ∘ f) := fun x =>
    (hψ _).comp (hf x) (hψc.mdifferentiable one_ne_zero _) (hc.mdifferentiable one_ne_zero _)
  have h₂ : o.Preserves oN' (k ∘ φ) := e ▸ h₁
  refine (pushMap_pushMap hf hψ h₁ hc hψc h rfl p).trans
    (Eq.trans ?_ (pushMap_pushMap hφ hk h₂ hφc hd rfl h p).symm)
  exact DFunLike.congr_fun (pushMap_congr e.symm _ _ _ _ _) p

end Square

end RigidSpinStructure

end Manifold

end
