/-
Pull-backs from disjoint unions and frames of the ends of doubled collars.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BordismMorphism

/-!
# Pull-backs from disjoint unions

A structure on a disjoint union restricting exactly to two structures pulls back along a map given
on the parts when both of them do.  The frames of the ends of a bordism made of parts are found
among the images of those of the parts.

## Main results

* `Manifold.RigidSpinStructure.IsPullback.sumElim`
* `BordismB.exists_isEndFrame_elimCollar`, `BordismB.endFrames_subset`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.RigidSpinStructure

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M M' N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {o : Orientation I M} {o' : Orientation I M'} {o'' : Orientation I N}

/-- A pull-back relative to all frames is exact. -/
theorem IsPullback.transport_eq_comap {f : M → M'} (hf : o.Preserves o' f)
    (hc : ContMDiff I I 1 f) {q : RigidSpinStructure o} {q' : RigidSpinStructure o'}
    (h : q.IsPullback f q' univ) : q.transport = q'.transport.comap (push hf hc) := by
  obtain ⟨k, hk, e⟩ := (isPullback_iff hf hc).1 h
  rw [e, show k = fun _ => 1 from funext fun p => hk p (mem_univ p), PathTransport.gauge_one]

/-- **Pull-backs from a disjoint union** along a map given on the parts. -/
theorem IsPullback.sumElim [FiniteDimensional ℝ E] {q : RigidSpinStructure (o.sum o')}
    {q₁ : RigidSpinStructure o} {q₂ : RigidSpinStructure o'}
    (h₁ : q₁.IsPullback (M' := M ⊕ M') Sum.inl q univ)
    (h₂ : q₂.IsPullback (M' := M ⊕ M') Sum.inr q univ)
    {f : M → N} {g : M' → N} (hf : o.Preserves o'' f) (hg : o'.Preserves o'' g)
    (hfg : (o.sum o').Preserves o'' (Sum.elim f g))
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 g) {r : RigidSpinStructure o''}
    {A₁ : Set (OrientedFrameBundle o)} {A₂ : Set (OrientedFrameBundle o')}
    (k₁ : q₁.IsPullback f r A₁) (k₂ : q₂.IsPullback g r A₂)
    {A : Set (OrientedFrameBundle (o.sum o'))}
    (hA : ∀ a ∈ A, (∃ x ∈ A₁, push (Orientation.preserves_inl o o') ContMDiff.inl x = a) ∨
      ∃ y ∈ A₂, push (Orientation.preserves_inr o o') ContMDiff.inr y = a) :
    q.IsPullback (Sum.elim f g) r A := by
  let P := push (Orientation.preserves_inl o o') (ContMDiff.inl (I := I) (n := 1))
  let P' := push (Orientation.preserves_inr o o') (ContMDiff.inr (I := I) (n := 1))
  have hPi : Injective P := (isEmbedding_push _ _ Topology.IsEmbedding.inl).injective
  have hPi' : Injective P' := (isEmbedding_push _ _ Topology.IsEmbedding.inr).injective
  have hne : ∀ x y, P x ≠ P' y := fun x y e => Sum.inl_ne_inr (congrArg proj e)
  obtain ⟨u₁, hu₁, e₁⟩ := (isPullback_iff hf hc).1 k₁
  obtain ⟨u₂, hu₂, e₂⟩ := (isPullback_iff hg hd).1 k₂
  let U := Function.extend P u₁ (Function.extend P' u₂ fun _ => 1)
  have hU₁ : ∀ x, U (P x) = u₁ x := fun x => hPi.extend_apply _ _ x
  have hU₂ : ∀ y, U (P' y) = u₂ y := fun y =>
    (Function.extend_apply' _ _ _ fun ⟨x, e⟩ => hne x y e).trans (hPi'.extend_apply _ _ y)
  refine (isPullback_iff hfg (hc.sumElim hd)).2 ⟨U, fun a ha => ?_, ?_⟩
  · rcases hA a ha with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (hU₁ x).trans (hu₁ x hx)
    · exact (hU₂ y).trans (hu₂ y hy)
  · refine PathTransport.eq_of_comap_frames_sum o o'
      ((h₁.transport_eq_comap _ _).symm.trans ?_) ((h₂.transport_eq_comap _ _).symm.trans ?_)
    · rw [e₁, PathTransport.comap_gauge, ← PathTransport.comap_comp]
      refine congrArg₂ PathTransport.gauge (congrArg _ (ContinuousMap.ext fun x => ?_))
        (funext fun x => (hU₁ x).symm)
      exact (push_push _ hfg hf ContMDiff.inl (hc.sumElim hd) x).symm
    · rw [e₂, PathTransport.comap_gauge, ← PathTransport.comap_comp]
      refine congrArg₂ PathTransport.gauge (congrArg _ (ContinuousMap.ext fun x => ?_))
        (funext fun x => (hU₂ x).symm)
      exact (push_push _ hfg hg ContMDiff.inr (hc.sumElim hd) x).symm

end Manifold.RigidSpinStructure

namespace BordismB

variable {A B P P' : ClosedOrientedManifold 2} {W : BordismB A B}
  {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
  {c' : EuclideanHalfSpace 1 × P'.carrier → W.carrier} {s : ℝ}
  {S : Set (Manifold.OrientedFrameBundle W.orientation)}

/-- The frames of a doubled collar are among those of its parts. -/
theorem exists_isEndFrame_elimCollar
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (Manifold.elimCollar c c'))
    (h : ∀ p, ∃ a ∈ S, W.IsEndFrame c s p a) (h' : ∀ p, ∃ a ∈ S, W.IsEndFrame c' s p a)
    (r : Manifold.OrientedFrameBundle (P.sum P').orientation) :
    ∃ a ∈ S, W.IsEndFrame (Manifold.elimCollar c c') s r a := by
  rcases PathTransport.exists_frame_sum (o := P.orientation) (o' := P'.orientation) r with
    ⟨x, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨a, ha, e⟩ := h x
    exact ⟨a, ha, e.elimCollar_inl hc⟩
  · obtain ⟨a, ha, e⟩ := h' y
    exact ⟨a, ha, e.elimCollar_inr hc⟩

/-- The frames of a carried collar are carried from those of the collar. -/
theorem exists_isEndFrame_push {C D : ClosedOrientedManifold 2} (Z : BordismB C D)
    {f : W.carrier → Z.carrier} (hf : W.orientation.Preserves Z.orientation f)
    (hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (h : ∀ p, ∃ a ∈ S, W.IsEndFrame c s p a) (p : Manifold.OrientedFrameBundle P.orientation) :
    ∃ a ∈ Manifold.OrientedFrameBundle.push hf hd '' S, Z.IsEndFrame (f ∘ c) s p a := by
  obtain ⟨a, ha, e⟩ := h p
  exact ⟨_, mem_image_of_mem _ ha, e.push hf hd hc ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- The frames of a collar read through a map of the end are among those of the collar. -/
theorem exists_isEndFrame_comp_map {g : P'.carrier → P.carrier}
    (hg : P'.orientation.Preserves P.orientation g) (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 c)
    (h : ∀ p, ∃ a ∈ S, W.IsEndFrame c s p a) (p : Manifold.OrientedFrameBundle P'.orientation) :
    ∃ a ∈ S, W.IsEndFrame (c ∘ Prod.map id g) s p a := by
  obtain ⟨a, ha, e⟩ := h (Manifold.OrientedFrameBundle.push hg hgd p)
  exact ⟨a, ha, e.comp_map hg hgd hc⟩

/-- The frames of the ends lie in a set that has the frames of both collars. -/
theorem endFrames_subset (hin : ∀ p, ∃ a ∈ S, W.IsEndFrame W.inCollar 1 p a)
    (hout : ∀ p, ∃ a ∈ S, W.IsEndFrame W.outCollar (-1) p a) : W.endFrames ⊆ S := by
  rintro a (⟨p, hp⟩ | ⟨p, hp⟩)
  · obtain ⟨b, hb, e⟩ := hin p
    exact e.eq hp ▸ hb
  · obtain ⟨b, hb, e⟩ := hout p
    exact e.eq hp ▸ hb

end BordismB

end
