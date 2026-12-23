/-
The number of hits of a curve with a chain does not change under small changes.
-/
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.BareCurves.HitStability
import Canon.Lemmas.BareCurves.SmoothLimits

/-!
# Hits with a system of chains

## Main results

* `BareCurves.ChainSystem.room_mem_range_core`: the parts of the threefold.
* `BareCurves.ChainSystem.eventually_hasHits`: the number of hits does not change when the curve and
  the time change a little.
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type} {part : R3 → ι}
  {J : ℝ → EndoField E X} {i : thickening F → X} (C : ChainSystem part J i)

namespace ChainSystem

/-- A part of the threefold in six-space. -/
def core (k : ι) (m : C.piece k) : Room :=
  C.room (i ⟨m, C.piece_le k m.2⟩)

variable {C}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The boundary of a chain lies on its part of the threefold. -/
theorem mem_range_core {k : ι} {t : ℝ} {η : R3} (hη : η ∈ ball 0 1) {w : C.carrier k}
    (hw : w ∈ (𝓡∂ 4).boundary (C.carrier k)) : C.toFun k (t, η) w ∈ range (C.core k) := by
  have h := C.isWall k t η hη
  obtain ⟨m, rfl⟩ := h.isBoundary.2.2.1.symm ▸ hw
  exact ⟨_, (h.apply_edge m).symm⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The points of a part of the threefold. -/
theorem room_mem_range_core (hi : Function.Injective i) {k : ι} {m : thickening F} :
    C.room (i m) ∈ range (C.core k) ↔ part m = k := by
  rw [← C.mem_piece_iff m m.2]
  refine ⟨?_, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩
  rintro ⟨m', hm'⟩
  obtain rfl := hi (C.isOpenEmbedding_room.injective hm')
  exact m'.2

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The chains are smooth families. -/
theorem contMDiff_toFun (k : ι) {η : R3} (hη : η ∈ ball 0 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞
      fun q : ℝ × C.carrier k => C.toFun k (q.1, η) q.2 :=
  (C.contMDiffOn_toFun k).comp_contMDiff ((contMDiff_fst.prodMk_space contMDiff_const).prodMk
    contMDiff_snd) fun _ => ⟨⟨mem_univ _, hη⟩, mem_univ _⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **The number of hits with a chain** does not change when the curve and the time change a
little. -/
theorem eventually_hasHits (hi : IsEmbedding i) {κ : Type*} {l : Filter κ} {τ : κ → ℝ} {t : ℝ}
    (hτ : Tendsto τ l (𝓝 t)) {η : R3} (hη : η ∈ ball 0 1) {K A : Set S} (hK : IsOpen K)
    (hA : IsCompact A) (hAK : A ⊆ K) {f : S → X} {f' : κ → S → X}
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ f K)
    (hf' : ∀ᶠ a in l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' a) K)
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f' f K)
    (hb : ∀ᶠ a in l, ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f' a p ∈ range i) (k : ι)
    (h0 : IsApart (C.core k) K (C.room ∘ f) (C.toFun k (t, η)))
    (hout : ∀ᶠ a in l, hitSet K (C.room ∘ f' a) (C.toFun k (τ a, η)) ⊆ A ×ˢ univ) {n : ℤ}
    (hn : HasHits (C.orientation k) K (C.room ∘ f) (C.toFun k (t, η)) n) :
    ∀ᶠ a in l, HasHits (C.orientation k) K (C.room ∘ f' a) (C.toFun k (τ a, η)) n := by
  classical
  let f₁ (a : κ) : S → X := if ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' a) K then f' a else f
  have hf₁ (a : κ) : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f₁ a) K := by
    unfold f₁
    split_ifs with ha
    exacts [ha, hf]
  have hf₁' : ∀ᶠ a in l, f₁ a = f' a := hf'.mono fun a ha => if_pos ha
  have hff' : TendsC1 (𝓡∂ 2) 𝓘(ℝ, Room) l (fun a => C.room ∘ f₁ a) (C.room ∘ f) K :=
    (h.congr' (hf₁'.mono fun _ ha => ha.symm)).comp_left hK
      (.of_forall fun a => (hf₁ a).mdifferentiableOn (by simp)) (hf.mdifferentiableOn (by simp))
      (C.contMDiff_room.of_le (by simp))
  -- a compact neighbourhood of the image
  obtain ⟨Z, hZ, hAZ, hZr⟩ := exists_compact_between (hA.image_of_continuousOn
    (C.contMDiff_room.continuous.comp_continuousOn (hf.continuousOn.mono hAK)))
      C.isOpenEmbedding_room.isOpen_range (by rintro _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨Y, hY, hZY⟩ := C.exists_isCompact k (closedBall t 1) (isCompact_closedBall t 1) Z hZr hZ
  have key := HasHits.eventually (l := l) (f := C.room ∘ f) (f' := fun a => C.room ∘ f₁ a)
    (g := C.toFun k (t, η)) (g' := fun a => C.toFun k (τ a, η)) (C.isCore t k) hK hA hAK
    (C.contMDiff_room.comp_contMDiffOn hf) (fun a => C.contMDiff_room.comp_contMDiffOn (hf₁ a))
    (C.isWall k t η hη).contMDiff (fun a => (C.isWall k (τ a) η hη).contMDiff) hff'
    (tendsC1_of_contMDiffAt (f := fun t => C.toFun k (t, η))
      (fun w _ => (contMDiff_toFun k hη (t, w)).of_le (by simp)) hτ) h0 ?_
    (fun a w => mem_range_core hη) hAZ hY
    ((hτ.eventually (closedBall_mem_nhds t one_pos)).mono fun a ha w => hZY _ ha η hη w) ?_ hn
  · filter_upwards [key, hf₁'] with a ha ha'
    rwa [ha'] at ha
  · rintro p ⟨hp, hp'⟩ ⟨m, hm⟩
    obtain ⟨O, hO, hOk⟩ := (C.isOpenEmbedding_room.isEmbedding.comp hi).isInducing.isOpen_iff.1
      ((C.piece k).isOpen.preimage continuous_subtype_val)
    have hmO (m : thickening F) : C.room (i m) ∈ O ↔ C.room (i m) ∈ range (C.core k) := by
      rw [room_mem_range_core hi.injective, ← C.mem_piece_iff m m.2]
      exact Set.ext_iff.1 hOk m
    have h2 := hff'.tendsto_apply hp
    rw [← hm] at h2
    filter_upwards [h2.eventually (hO.mem_nhds ((hmO ⟨m, C.piece_le k m.2⟩).2 ⟨m, rfl⟩)),
      tendsto_fst.eventually hb, tendsto_fst.eventually hf₁',
      tendsto_snd.eventually (hK.mem_nhds hp)] with q h3 h4 h5 h6 h7
    obtain ⟨m', hm'⟩ := h4 q.2 ⟨h6, h7⟩
    rw [Function.comp_apply, h5, ← hm'] at h3 ⊢
    exact (hmO m').1 h3
  · filter_upwards [hout, hf₁'] with a ha ha'
    rwa [ha']

end ChainSystem

end BareCurves
