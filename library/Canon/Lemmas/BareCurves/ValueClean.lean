/-
The value of a curve does not change near clean curves.
-/
import Canon.Lemmas.BareCurves.CloseBoundary
import Canon.Lemmas.BareCurves.NearClean
import Canon.Lemmas.BareCurves.NodeHits
import Canon.Lemmas.BareCurves.ValueChange
import Canon.Lemmas.BareCurves.ValueField

/-!
# The value of a curve near a clean curve

## Main results

* `BareCurves.ChainSystem.eventually_value_eq`: the value is constant near clean curves.
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X]

/-- Maps to an open part of a normed space that are close to each other are homotopic. -/
private theorem eventually_exists_homotopy_of_tendsto {V S κ : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {room : X → V} (hr : IsOpenEmbedding room) [TopologicalSpace S]
    [CompactSpace S] {f : S → X} (hf : Continuous f) {l : Filter κ} {f' : κ → S → X}
    (hf' : ∀ᶠ k in l, Continuous (f' k))
    (h : ∀ p, Tendsto (fun q : κ × S => f' q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 (f p))) :
    ∀ᶠ k in l, ∃ H : ℝ × S → X, Continuous H ∧ (∀ p, H (0, p) = f p) ∧ ∀ p, H (1, p) = f' k p := by
  have h1 : ∀ᶠ q in l ×ˢ 𝓝ˢ (univ : Set S),
      segment ℝ (room (f q.2)) (room (f' q.1 q.2)) ⊆ range room :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun p _ => by
      obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hr.isOpen_range _ (mem_range_self (f p))
      have h2 := hr.continuous.tendsto (f p)
      filter_upwards [(h2.comp (h p)).eventually (ball_mem_nhds _ hr0),
        (h2.comp ((hf.tendsto p).comp tendsto_snd)).eventually (ball_mem_nhds _ hr0)]
        with q h3 h4 using ((convex_ball _ _).segment_subset h4 h3).trans hball
  filter_upwards [h1.curry, hf'] with k h2 hk
  have h3 (q : ℝ × S) : ∃ x, room x = AffineMap.lineMap (room (f q.2)) (room (f' k q.2))
      (projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) := by
    have h4 := h2.self_of_nhdsSet q.2 trivial
    rw [segment_eq_image_lineMap] at h4
    exact h4 ⟨_, (projIcc (0 : ℝ) 1 zero_le_one q.1).2, rfl⟩
  choose H hH using h3
  refine ⟨H, hr.isEmbedding.continuous_iff.2 ?_, fun p => hr.injective ?_, fun p => hr.injective ?_⟩
  · rw [show room ∘ H = _ from funext hH]
    exact (hr.continuous.comp (hf.comp continuous_snd)).lineMap
      (hr.continuous.comp (hk.comp continuous_snd))
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
  · simp [hH]
  · simp [hH]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : thickening F → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
  (C : ChainSystem part J i)

namespace ChainSystem

include hi

/-- The numbers of hits of close curves with a chain are equal. -/
theorem eventually_hits_image_eq {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u)
    (hu' : IsEdgeHolomorphic (J t) u.toFun) {η : R3} (hη : η ∈ ball 0 1) (h : C.IsSkew (t, η) u)
    {κ : Type*} {l : Filter κ} {τ : κ → ℝ} (hτ : Tendsto τ l (𝓝 t)) {v : κ → BareMap (range i)}
    {e : ∀ k, u.carrier → (v k).carrier}
    (he : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v k).toFun ∧ IsOrientedDiffeo (e k))
    (hv : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun k => (v k).toFun ∘ e k) u.toFun univ) (k : ι)
    {K : Set u.carrier} (hK : IsClopen K) :
    ∀ᶠ a in l, C.hits k (τ a, η) (v a) (e a '' K) = C.hits k (t, η) u K := by
  have h1 := C.eventually_hasHits (f' := fun a => (v a).toFun ∘ e a) hi.isEmbedding hτ hη hK.isOpen
    hK.isClosed.isCompact subset_rfl hu.1.contMDiffOn ?_ (fun ξ _ => hv ξ trivial) ?_ k
      (C.isApart hi hu' hu hη h k K) (.of_forall fun a q hq => ⟨hq.1.1, trivial⟩)
        (C.hasHits hi hu' hu hη h k hK)
  · filter_upwards [h1, he] with a h2 h3 using C.hits_image_eq hη h3.2 hK.isOpen h2
  · filter_upwards [he] with a ha
    obtain ⟨ha, ⟨Φ, hΦ⟩, -⟩ := ha
    exact (hΦ ▸ ha.comp Φ.contMDiff).contMDiffOn
  · filter_upwards [he] with a ha p hp
    exact (v a).mapsTo_boundary (ha.2.mem_boundary_iff.2 hp.2)

variable [FiniteDimensional ℝ E] [Fintype ι] {R V : Type*} [CommRing R] [AddCommGroup V]
  [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R} {Φ : Homfly.ClosedLink F → V}

/-- **The value of a curve** is constant near clean curves. -/
theorem eventually_value_eq (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) (hb : IsHomotopyInvariant b) {t : ℝ}
    {u : BareMap (range i)} (hu : IsClean E u) (hu' : IsEdgeHolomorphic (J t) u.toFun) {κ : Type*}
    {l : Filter κ} {τ : κ → ℝ} (hτ : Tendsto τ l (𝓝 t)) {v : κ → BareMap (range i)}
    {e : ∀ k, u.carrier → (v k).carrier}
    (he : ∀ᶠ k in l, IsEdgeHolomorphic (J (τ k)) (v k).toFun ∧ IsOrientedDiffeo (e k))
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun k => (v k).toFun ∘ e k) u.toFun univ) :
    ∀ᶠ k in l, C.value a z b Φ (τ k, v k) = C.value a z b Φ (t, u) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : R3)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hx
  obtain ⟨η, ⟨-, hη⟩, hs, -⟩ := C.exists_isSkew hi hu.1 hu.2.2.1 t (m := 0) hxy isOpen_univ
    ⟨0, trivial, by simp⟩
  have he' := he.mono fun k hk => And.intro hk.1.1 hk.2
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  have hhits {K : Set u.carrier} (hK : IsClopen K) : ∀ᶠ k in l, ∀ j,
      C.hits j (τ k, η) (v k) (e k '' K) = C.hits j (t, η) u K := eventually_all.2 fun j =>
    C.eventually_hits_image_eq hi hu hu' hη hs hτ he' h j hK
  have hhom := eventually_exists_homotopy_of_tendsto C.isOpenEmbedding_room u.continuous_toFun
    (l := l) (f' := fun k => (v k).toFun ∘ e k) ?_ fun p => h.tendsto trivial
  · filter_upwards [he, C.eventually_isClean hi hu hu' he' h,
      C.eventually_boundaryClass_eq hi hΦ hu hs hτ he' h, hhits (isClopen_closedPart ∅).compl,
      eventually_all.2 fun c : ConnectedComponents u.carrier =>
        hhits ⟨isClosed_connectedComponent, isOpen_connectedComponent (x := Quotient.out c)⟩, hhom]
      with k h1 h2 h3 h4 h5 ⟨H, hH, h6, h7⟩
    rw [C.value_eq_valueAt hi hpart hΦ h2 h1.1 hη h3.1, C.value_eq_valueAt hi hpart hΦ hu hu' hη hs,
      C.valueAt_eq_of_isOrientedDiffeo hb h1.2 hH h6 h7,
      C.valueAt_eq_of_isOrientedDiffeo hb (u := u) (v := u) (e := id)
        ⟨⟨Diffeomorph.refl _ _ _, rfl⟩, Manifold.Orientation.preservesAt_id _⟩
        (H := fun q => u.toFun q.2) (u.continuous_toFun.comp continuous_snd) (fun _ => rfl)
        fun _ => rfl]
    simp only [image_id, h3.2, h4, h5]
  · filter_upwards [he] with k hk
    obtain ⟨hk, ⟨Φ, hΦ⟩, -⟩ := hk
    exact hΦ ▸ (v k).continuous_toFun.comp Φ.continuous

end ChainSystem

end BareCurves
