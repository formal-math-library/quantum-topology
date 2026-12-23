/-
Lemmas only: the number of hits of a moving curve with a chain.
-/
import Canon.Lemmas.BareCurves.HitParts
import Canon.Lemmas.BareCurves.SkewHits

/-!
# Hits of moving curves

A curve that passes a node is no longer clean, but its number of hits with a chain may still exist,
on the part where its interior does not meet the threefold.  Then it is constant at near times.

## Main results

* `BareCurves.ChainSystem.hits_eq`, `BareCurves.ChainSystem.hits_image_eq`: the number of hits.
* `BareCurves.ChainSystem.eventually_hasHits_of_isEdgeMotion`: the hits of moving curves.
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The number of hits depends on the values on the part of the surface only. -/
theorem HasHits.congr {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {K : Set S} {f f' : S → Room} {g : W → Room} {n : ℤ}
    (h : HasHits o K f g n) (hf : EqOn f f' K) : HasHits o K f' g n := by
  obtain ⟨κ, κ', h1, h2, h3⟩ := h
  exact ⟨κ, κ', h1, h2, h3.congr fun r hr => congrArg (· - g r.2) (hf hr)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι}
  {J : ℝ → EndoField E X} {i : thickening F → X} (C : ChainSystem part J i)

namespace ChainSystem

/-- The number of hits of a curve with a chain. -/
theorem hits_eq {k : ι} {t : ℝ} {η : R3} (hη : η ∈ ball 0 1) {u : BareMap (range i)}
    {K : Set u.carrier} (hK : IsOpen K) {n : ℤ}
    (h : HasHits (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k (t, η)) n) :
    C.hits k (t, η) u K = n := by
  rw [hits, hitNumber, dif_pos ⟨n, h⟩]
  exact HasHits.unique hK
    (C.contMDiff_room.continuous.comp u.continuous_toFun).continuousOn
    (C.isWall k t η hη).contMDiff.continuous (Exists.choose_spec _) h

/-- The number of hits does not depend on the parametrisation. -/
theorem hits_image_eq {k : ι} {t : ℝ} {η : R3} (hη : η ∈ ball 0 1) {u v : BareMap (range i)}
    {e : u.carrier → v.carrier} (he : IsOrientedDiffeo e) {K : Set u.carrier} (hK : IsOpen K)
    {n : ℤ} (h : HasHits (C.orientation k) K (C.room ∘ v.toFun ∘ e) (C.toFun k (t, η)) n) :
    C.hits k (t, η) v (e '' K) = n := by
  obtain ⟨⟨Φ, rfl⟩, ho⟩ := he
  refine C.hits_eq hη (Φ.toHomeomorph.isOpenMap K hK) ((hasHits_image_iff hK Φ.contMDiff.contMDiffOn
    Φ.injective.injOn (fun p _ => ho p) fun p _ => ?_).2 h)
  exact Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) p

/-- A curve that moves does not touch a chain at the boundary, if its interior does not meet the
threefold. -/
theorem isApart_of_isEdgeMotion (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {t₀ : ℝ}
    {u : BareMap (range i)} {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) {η : R3}
    (hη : η ∈ ball 0 1) (h : C.IsSkew (t₀, η) u) (k : ι) {K : Set u.carrier}
    (hu : ∀ p ∈ K ∩ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i) :
    IsApart (C.core k) K (C.room ∘ u.toFun) (C.toFun k (t₀, η)) := by
  obtain ⟨-, hw0, hw1, hw2⟩ := hw
  obtain ⟨v, _, hv, ⟨⟨Φ, rfl⟩, -⟩, hΦ⟩ := hw2.self_of_nhds
  exact C.isApart_of_notMem hi hv Φ (hΦ.trans hw0) hw1 hη h k hu

/-- **The number of hits of a moving curve** does not change at first. -/
theorem eventually_hasHits_of_isEdgeMotion [IsManifold 𝓘(ℝ, E) ∞ X] (hi : IsEmbedding i)
    {t₀ : ℝ} {u : BareMap (range i)}
    {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) {η : R3} (hη : η ∈ ball 0 1) (k : ι)
    {K A : Set u.carrier} (hK : IsOpen K) (hA : IsCompact A) (hAK : A ⊆ K)
    (h : IsApart (C.core k) K (C.room ∘ u.toFun) (C.toFun k (t₀, η)))
    (hout : ∀ᶠ t in 𝓝 t₀, hitSet K (C.room ∘ w t) (C.toFun k (t, η)) ⊆ A ×ˢ univ) {n : ℤ}
    (hn : HasHits (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k (t₀, η)) n) :
    ∀ᶠ t in 𝓝 t₀, HasHits (C.orientation k) K (C.room ∘ w t) (C.toFun k (t, η)) n := by
  obtain ⟨hw1, hw0, -, hw2⟩ := hw
  have h1 (t : ℝ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w t) :=
    hw1.comp (contMDiff_const.prodMk contMDiff_id)
  rw [← hw0] at h hn
  refine eventually_hasHits hi tendsto_id hη hK hA hAK (h1 t₀).contMDiffOn
    (.of_forall fun t => (h1 t).contMDiffOn) (tendsC1_of_contMDiffAt (f := w)
      (fun x _ => (hw1 _).of_le (by simp)) tendsto_id) ?_ k h hout hn
  filter_upwards [hw2] with t ⟨v, e, _, ⟨⟨Φ, hΦ⟩, _⟩, ht⟩ p hp
  rw [← ht, ← hΦ]
  exact v.mapsTo_boundary ((Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) p).2
    hp.2)

end ChainSystem

end BareCurves
