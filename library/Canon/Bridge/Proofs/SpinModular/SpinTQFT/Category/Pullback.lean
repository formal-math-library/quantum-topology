/-
Factoring pull-backs of spin structures in rigid form through maps.
-/
import Canon.Lemmas.SpinTQFT.Rigid.Relative

/-!
# Factoring pull-backs through maps

A pull-back along a composite is a pull-back to the exact pull-back along the second map.  A
pull-back along a map that carries frames injectively is an exact pull-back of a structure with
marks changed over the image only.

## Main results

* `Manifold.RigidSpinStructure.IsPullback.comap_right`
* `Manifold.RigidSpinStructure.IsPullback.exists_gauge_eq_comap`
-/

open Set Function Module
open scoped Manifold

noncomputable section

namespace Manifold.RigidSpinStructure

open OrientedFrameBundle

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {M'' : Type v} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']
  {o : Orientation I M} {o' : Orientation I M'} {o'' : Orientation I M''}
  {f : M → M'} {g : M' → M''} {h : M → M''}

/-- A pull-back along a composite is one to the exact pull-back along the second map. -/
theorem IsPullback.comap_right (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hh : o.Preserves o'' h) (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 g)
    (he : g ∘ f = h) {q : RigidSpinStructure o} {q'' : RigidSpinStructure o''}
    {A : Set (OrientedFrameBundle o)} (hq : q.IsPullback h q'' A) :
    q.IsPullback f (comap hg hd q'') A := by
  subst he
  obtain ⟨k, hk, e⟩ := (isPullback_iff hh (hd.comp hc)).1 hq
  refine (isPullback_iff hf hc).2 ⟨k, hk, ?_⟩
  rw [e, transport_comap, ← PathTransport.comap_comp,
    show (push hg hd).comp (push hf hc) = push hh (hd.comp hc) from
      ContinuousMap.ext fun p => push_push hf hg hh hc hd p]

/-- A pull-back along a map injective on frames is the exact pull-back of a structure with marks
changed over the image only. -/
theorem IsPullback.exists_gauge_eq_comap (hf : o.Preserves o' f) (hc : ContMDiff I I 1 f)
    (hinj : Injective (push hf hc)) {q : RigidSpinStructure o} {q' : RigidSpinStructure o'}
    {A : Set (OrientedFrameBundle o)} (hq : q.IsPullback f q' A) :
    ∃ k : OrientedFrameBundle o' → ℤˣ, (∀ p ∈ A, k (push hf hc p) = 1) ∧
      (∀ p', p' ∉ range (push hf hc) → k p' = 1) ∧ q = comap hf hc (q'.gauge k) := by
  obtain ⟨k, hk, e⟩ := (isPullback_iff hf hc).1 hq
  refine ⟨extend (push hf hc) k (fun _ => 1),
    fun p hp => (hinj.extend_apply _ _ p).trans (hk p hp),
    fun p' hp' => extend_apply' _ _ _ fun ⟨p, hp⟩ => hp' ⟨p, hp⟩, transport_injective ?_⟩
  rw [e, transport_comap, transport_gauge, PathTransport.comap_gauge]
  exact congrArg _ (funext fun p => (hinj.extend_apply k _ p).symm)

end Manifold.RigidSpinStructure

end
