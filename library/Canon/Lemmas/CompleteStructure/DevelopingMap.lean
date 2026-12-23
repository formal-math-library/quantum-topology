import Canon.Hyperbolic.Manifold.DevelopingMap
import Canon.Lemmas.CompleteStructure.Continuation
import Canon.Lemmas.CompleteStructure.OrbitSpace

/-!
# Developing maps by analytic continuation

The developing map that continues a chart `φ₀` of a hyperbolic structure analytically along all
paths is the only map on the universal covering space that is near each point a chart composed with
the projection and followed by an isometry, and that is given by `φ₀` near the base point.

## Main results

* `ComparisonTheorems.Developing.isDevelopingMap_iff`: the description of developing maps by charts.
* `ComparisonTheorems.Developing.existsUnique_isDevelopingMap`: every chart has exactly one developing
  map.
* `ComparisonTheorems.Developing.IsDevelopingMap.isLocalHomeomorph`: it is a local homeomorphism.
* `ComparisonTheorems.Developing.isComplete_iff_exists`: a connected manifold is complete when one of its
  developing maps is a covering map.
* `ComparisonTheorems.Developing.IsDevelopingMap.isCoveringMap_iff_isComplete`: completeness does not
  depend on the developing map.
* `ComparisonTheorems.Developing.exists_isComplete`: the orbit spaces of hyperbolic 3-space are complete.
-/

open Hyperbolic Topology Filter unitInterval

namespace ComparisonTheorems.Developing

open CompleteStructure

universe u v

variable {X : Type u} [TopologicalSpace X] {E : Type v} [TopologicalSpace E]

/-- A property holds near a point `e` for all points `p q` if and only if it holds near `p e`, for a
local homeomorphism `p`. -/
theorem eventually_comp_iff {p : E → X} (hp : IsLocalHomeomorph p) {e : E} {P : X → Prop} :
    (∀ᶠ q in 𝓝 e, P (p q)) ↔ ∀ᶠ y in 𝓝 (p e), P y := by
  rw [← hp.map_nhds_eq e]
  exact Iff.rfl

/-- **The developing map is locally a chart.** A map `D` on the total space of a universal covering
`p : E → X` is the developing map that continues the chart `φ₀` analytically along paths if and only
if it is near each point a chart composed with `p` and followed by an isometry, and is `φ₀ ∘ p` near
the base point. -/
theorem isDevelopingMap_iff {H : HyperbolicStructure X} {p : C(E, X)} {e₀ : E}
    {φ₀ : ChartAt H (p e₀)} {D : E → H3} :
    IsDevelopingMap H p e₀ φ₀ D ↔ IsUniversalCovering p e₀ (p e₀) ∧
      (∀ φ ∈ H.atlas, ∀ e : E, p e ∈ φ.source →
        ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, D q = g (φ (p q))) ∧
      ∀ᶠ q in 𝓝 e₀, D q = φ₀.chart (p q) := by
  constructor
  · rintro ⟨⟨hp, hE, h0⟩, hD⟩
    refine ⟨⟨hp, hE, h0⟩, ?_⟩
    have hloc := hp.isLocalHomeomorph
    obtain ⟨dev, ⟨hdev, hdev0⟩, -⟩ := existsUnique_dev hloc H.exists_mem_atlas
      H.compatible φ₀.mem_atlas φ₀.mem_source
    suffices h : D = dev by
      rw [h]
      exact ⟨hdev, hdev0⟩
    funext e
    let a : Path e₀ e := PathConnectedSpace.somePath e₀ e
    obtain ⟨f, ⟨hf, hf0, hff⟩, hDe⟩ := hD e a
    obtain ⟨c, hc, hcc, hcdev⟩ := exists_continuation hloc hdev a.toContinuousMap
    have h1 : ∀ᶠ y in 𝓝 (p e₀), c 0 y = φ₀.chart y := by
      rw [← eventually_comp_iff hloc]
      have h2 := hcdev 0
      rw [show a.toContinuousMap 0 = e₀ from a.source] at h2
      filter_upwards [hdev0, h2] with q k1 k2
      rw [← k1, k2]
    have h3 := eventually_continuation_eq (atlas := H.atlas)
      (γ := (a.map p.continuous).toContinuousMap) (f := f) (c := c)
      (fun t => ?_) hff hc hcc ?_ 1
    · have h4 : f 1 (p (a 1)) = c 1 (p (a 1)) := h3.self_of_nhds
      have h5 : dev (a 1) = c 1 (p (a 1)) := (hcdev 1).self_of_nhds
      rw [a.target] at h4 h5
      rw [hDe, h4, h5]
    · obtain ⟨φ, F, hF, hFf⟩ := hf t
      exact ⟨φ.chart, φ.mem_atlas, φ.mem_source, F, hF, hFf⟩
    · rw [show (a.map p.continuous).toContinuousMap 0 = p e₀ from (a.map p.continuous).source]
      filter_upwards [hf0, h1] with y k1 k2
      rw [k1, k2]
  · rintro ⟨hp, hdev, hdev0⟩
    have hloc := hp.1.isLocalHomeomorph
    refine ⟨hp, fun e a => ?_⟩
    obtain ⟨c, hc, hcc, hcdev⟩ := exists_continuation hloc hdev a.toContinuousMap
    refine ⟨c, ⟨fun t => ?_, ?_, hcc⟩, ?_⟩
    · obtain ⟨φ, hφ, ht⟩ := H.exists_mem_atlas (p (a t))
      obtain ⟨g, hg⟩ := hc t φ hφ ht
      obtain ⟨F, hF, hFg⟩ := exists_analyticAt_isometry g
      refine ⟨⟨φ, hφ, ht⟩, F, hF _ (φ (p (a t))).t_pos, ?_⟩
      filter_upwards [hg] with y hy
      rw [hy]
      exact hFg (φ y)
    · have h2 := hcdev 0
      rw [show a.toContinuousMap 0 = e₀ from a.source] at h2
      rw [← eventually_comp_iff hloc]
      filter_upwards [hdev0, h2] with q k1 k2
      rw [← k1, k2]
    · have h5 : D (a 1) = c 1 (p (a 1)) := (hcdev 1).self_of_nhds
      rwa [a.target] at h5

/-- Every chart over the base point of a universal covering continues to exactly one developing
map. -/
theorem existsUnique_isDevelopingMap {H : HyperbolicStructure X} {p : C(E, X)} {e₀ : E}
    (hp : IsUniversalCovering p e₀ (p e₀)) (φ₀ : ChartAt H (p e₀)) :
    ∃! D : E → H3, IsDevelopingMap H p e₀ φ₀ D := by
  have := hp.2.1
  obtain ⟨D, hD, huniq⟩ := existsUnique_dev hp.1.isLocalHomeomorph H.exists_mem_atlas
    H.compatible φ₀.mem_atlas φ₀.mem_source
  exact ⟨D, isDevelopingMap_iff.2 ⟨hp, hD⟩, fun D' hD' => huniq D' (isDevelopingMap_iff.1 hD').2⟩

/-- A developing map is a local homeomorphism. -/
theorem IsDevelopingMap.isLocalHomeomorph {H : HyperbolicStructure X} {p : C(E, X)} {e₀ : E}
    {φ₀ : ChartAt H (p e₀)} {D : E → H3} (h : IsDevelopingMap H p e₀ φ₀ D) :
    IsLocalHomeomorph D := by
  obtain ⟨⟨hp, -, -⟩, hD, -⟩ := isDevelopingMap_iff.1 h
  refine IsLocalHomeomorph.mk D fun e => ?_
  obtain ⟨φ, hφ, he⟩ := H.exists_mem_atlas (p e)
  obtain ⟨g, hg⟩ := hD φ hφ e he
  obtain ⟨s, hs, hps⟩ := hp.isLocalHomeomorph e
  obtain ⟨V, hV, hVo, heV⟩ := mem_nhds_iff.1 hg
  refine ⟨((s.trans φ).trans g.toHomeomorph.toOpenPartialHomeomorph).restrOpen V hVo,
    ⟨⟨⟨hs, ?_⟩, trivial⟩, heV⟩, fun q hq => ?_⟩
  · rwa [hps] at he
  · rw [show D q = g (φ (p q)) from hV hq.2, hps]
    rfl

/-- A hyperbolic structure is complete if some map on some universal covering space that is near
each point a chart composed with the projection and followed by an isometry is a covering map. -/
theorem isComplete_of_isCoveringMap [ConnectedSpace X] [SimplyConnectedSpace E]
    {H : HyperbolicStructure X} {p : E → X} (hp : IsCoveringMap p) {D : E → H3}
    (hD : ∀ φ ∈ H.atlas, ∀ e : E, p e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, D q = g (φ (p q)))
    (hc : IsCoveringMap D) : IsComplete H := by
  intro E' _ p' e₁ φ₁ D' hD'
  obtain ⟨⟨hp', hE', -⟩, hD₁, -⟩ := isDevelopingMap_iff.1 hD'
  exact (isCoveringMap_dev_iff hp hp' H.exists_mem_atlas hD hD₁).1 hc

/-- A hyperbolic structure on a connected space is complete if and only if one of its developing
maps is a covering map. -/
theorem isComplete_iff_exists [ConnectedSpace X] {H : HyperbolicStructure X} :
    IsComplete H ↔ ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, X)) (e₀ : E)
      (φ₀ : ChartAt H (p e₀)) (D : E → H3), IsDevelopingMap H p e₀ φ₀ D ∧ IsCoveringMap D := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨E, _, p, hp, -, hE⟩ := exists_universalCovering H.exists_mem_atlas
    obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
    obtain ⟨φ, hφ, hx⟩ := H.exists_mem_atlas (p e₀)
    obtain ⟨D, hD, -⟩ := existsUnique_isDevelopingMap (p := ⟨p, hp.continuous⟩)
      ⟨hp, hE, rfl⟩ ⟨φ, hφ, hx⟩
    exact ⟨E, inferInstance, _, e₀, _, D, hD, h E _ _ _ _ hD⟩
  · rintro ⟨E, _, p, e₀, φ₀, D, hD, hc⟩
    obtain ⟨⟨hp, hE, -⟩, hD', -⟩ := isDevelopingMap_iff.1 hD
    exact isComplete_of_isCoveringMap hp hD' hc

/-- Completeness does not depend on the developing map. -/
theorem IsDevelopingMap.isCoveringMap_iff_isComplete [ConnectedSpace X] {H : HyperbolicStructure X}
    {p : C(E, X)} {e₀ : E} {φ₀ : ChartAt H (p e₀)} {D : E → H3} (h : IsDevelopingMap H p e₀ φ₀ D) :
    IsCoveringMap D ↔ IsComplete H := by
  obtain ⟨⟨hp, hE, -⟩, hD, -⟩ := isDevelopingMap_iff.1 h
  refine ⟨isComplete_of_isCoveringMap hp hD, fun hH => ?_⟩
  obtain ⟨E', _, p', e₁, φ₁, D', hD', hc⟩ := isComplete_iff_exists.1 hH
  obtain ⟨⟨hp', hE', -⟩, hD₁, -⟩ := isDevelopingMap_iff.1 hD'
  exact (isCoveringMap_dev_iff hp hp' H.exists_mem_atlas hD hD₁).2 hc

/-- The orbit spaces of hyperbolic 3-space are complete: the structure whose charts are the local
inverses of the projection is complete. -/
theorem exists_isComplete (S : CompleteStructure X) : ∃ H : HyperbolicStructure X,
    {φ : OpenPartialHomeomorph X H3 | ∀ y ∈ φ.source, projection S (φ y) = y} = H.atlas ∧
      IsComplete H := by
  obtain ⟨H, hH⟩ := exists_atlas_eq_localInverses S
  have hq := S.proj_isQuotientCoveringMap
  have : ConnectedSpace X := hq.surjective.connectedSpace hq.continuous
  refine ⟨H, hH.symm, isComplete_of_isCoveringMap hq.isCoveringMap (D := id)
    (fun φ hφ q hx => eventually_eq_localInverse S ?_ hx) (Homeomorph.refl H3).isCoveringMap⟩
  rw [hH] at hφ
  exact hφ

end ComparisonTheorems.Developing
