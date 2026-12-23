/-
Tests for developing maps by analytic continuation.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Hyperbolic.CompleteManifold
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Hyperbolic.HyperbolicManifold.Sanity
import Canon.Hyperbolic.Manifold.DevelopingMap
import Canon.Lemmas.CompleteStructure.DevelopingMap
import Canon.Lemmas.Hyperbolic.CompactVolume
import Canon.Lemmas.Hyperbolic.CompletenessCriteria
import Canon.Lemmas.Hyperbolic.PuncturedHalfSpace
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Tests for developing maps by analytic continuation

* Charts: two charts at a point differ by an isometry, so a homeomorphism that changes distances is
  no chart beside the identity of `H³`.
* Real analytic maps: the notion does not depend on the chart and is that of Mathlib, `ContMDiffAt`
  of order `ω`; a chart followed by an isometry is real analytic, and some continuous map is not.
* Analytic continuation: it exists along every path, is near each point a chart followed by an
  isometry, and depends only on the homotopy class of the path. On an orbit space `H³/Γ` a loop that
  belongs to `γ` in `Γ` continues a chart `φ` to `γ ∘ φ`.
* Developing maps: the developing map is the only map that is near each point a chart composed with
  the projection and followed by an isometry, and that starts with the given chart. It is the one of
  `Hyperbolic.DevelopingPair` and of `GXStructure.IsDevelopingMap`. For an orbit space it is the
  identity of `H³`, for the complement of a point of `H³` the inclusion. It is not constant, and it
  lives on the universal cover: an orbit space by a group with more than one element has no
  developing map of its own.
* Projection: the projection from `H³` onto an orbit space `H³/Γ` is a covering map onto it, and its
  fibres are the orbits of `Γ`.
* Holonomy: a developing map has exactly one holonomy, which is that of `Hyperbolic.DevelopingPair`.
  For an orbit space `H³/Γ` it is the inclusion of `Γ`.
* Completeness: a connected hyperbolic manifold is complete exactly when it is a complete space for
  the infimum of the lengths of paths, as closed manifolds are. The complement of the Borromean
  rings has a complete structure; the complement of a point in `H³` is not complete.
-/

namespace ComparisonTheorems.DevelopingSanity

open ComparisonTheorems.CompleteStructure ComparisonTheorems.Developing Filter Hyperbolic Topology unitInterval
open scoped ContDiff Manifold

universe u v

variable {X : Type u} [TopologicalSpace X] {H : HyperbolicStructure X} {x y : X}

/-! ### Charts -/

/-- There is a chart at each point. -/
theorem nonempty_chartAt (H : HyperbolicStructure X) (x : X) : Nonempty (ChartAt H x) :=
  let ⟨φ, hφ, hx⟩ := H.exists_mem_atlas x
  ⟨⟨φ, hφ, hx⟩⟩

/-- The transition functions: two charts at a point differ near this point by an isometry. -/
theorem exists_isometry_chart (φ ψ : ChartAt H x) :
    ∃ g : H3 ≃ᵢ H3, ∀ᶠ y in 𝓝 x, ψ.chart y = g (φ.chart y) :=
  H.compatible _ φ.mem_atlas _ ψ.mem_atlas x ⟨φ.mem_source, ψ.mem_source⟩

/-- A chart at a point maps the neighbourhoods of this point onto neighbourhoods in `H³`. -/
theorem map_chart_nhds (φ : ChartAt H x) : map φ.chart (𝓝 x) = 𝓝 (φ.chart x) :=
  φ.chart.map_nhds_eq φ.mem_source

/-- **Non-example.** The homeomorphism `(z, t) ↦ (z, 2 t)` of `H³` changes distances, so it is no
chart, near any point, of a hyperbolic structure that has the identity as a chart there. -/
theorem not_eventually_chart_eq_double {H : HyperbolicStructure H3} {q : H3} (φ ψ : ChartAt H q)
    (hφ : ∀ᶠ p in 𝓝 q, φ.chart p = p) :
    ¬ ∀ᶠ p in 𝓝 q, (ψ.chart p).z = p.z ∧ (ψ.chart p).t = 2 * p.t := by
  intro hψ
  obtain ⟨g, hg⟩ := exists_isometry_chart φ ψ
  have hd : ∀ᶠ p in 𝓝 q, dist (ψ.chart p) (ψ.chart q) = dist p q := by
    filter_upwards [hg, hφ] with p h1 h2
    rw [h1, hg.self_of_nhds, h2, hφ.self_of_nhds, g.dist_eq]
  let c : ℝ → H3 := fun s => Hyperbolic.UpperHalfSpace.mk (q.z + s) q.t q.t_pos
  have hc : Continuous c := by
    rw [Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    change Continuous fun s : ℝ => (q.z + s, q.t)
    fun_prop
  have hc0 : Tendsto c (𝓝[≠] 0) (𝓝 q) := by
    have h : c 0 = q := Hyperbolic.UpperHalfSpace.ext (by simp [c]) rfl
    exact (h ▸ hc.continuousAt : Tendsto c (𝓝 0) (𝓝 q)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ := ((hc0.eventually (hd.and hψ)).and self_mem_nhdsWithin).exists
  have h3 := congrArg Real.cosh h1
  have h4 := hψ.self_of_nhds
  have h5 : ∀ p r : H3, Real.cosh (dist p r) =
      1 + (Complex.normSq (p.z - r.z) + (p.t - r.t) ^ 2) / (2 * p.t * r.t) := fun p r =>
    HalfSpaceAux.cosh_rawDist p.z r.z p.t_pos r.t_pos
  rw [h5, h5, h2.1, h2.2, h4.1, h4.2] at h3
  have h6 := q.t_pos
  simp only [c, Hyperbolic.UpperHalfSpace.mk_z, Hyperbolic.UpperHalfSpace.mk_t,
    add_sub_cancel_left, sub_self, Complex.normSq_ofReal] at h3
  field_simp at h3
  exact hs (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-! ### Real analytic maps -/

/-- Whether a map is real analytic at a point can be tested in any chart at this point. -/
theorem isAnalyticAt_iff_of_chart {f : X → H3} (φ : ChartAt H x) : IsAnalyticAt H f x ↔
    ∃ F : ℂ × ℝ → ℂ × ℝ, AnalyticAt ℝ F ((φ.chart x).z, (φ.chart x).t) ∧
      ∀ᶠ y in 𝓝 x, ((f y).z, (f y).t) = F ((φ.chart y).z, (φ.chart y).t) := by
  refine ⟨?_, fun ⟨F, hF, h⟩ => ⟨φ, F, hF, h⟩⟩
  rintro ⟨ψ, F, hF, h⟩
  obtain ⟨g, hg⟩ := exists_isometry_chart φ ψ
  obtain ⟨G, hG, hGg⟩ := CompleteStructure.exists_analyticAt_isometry g
  have h0 : G ((φ.chart x).z, (φ.chart x).t) = ((ψ.chart x).z, (ψ.chart x).t) := by
    rw [hg.self_of_nhds]
    exact (hGg (φ.chart x)).symm
  refine ⟨F ∘ G, (h0 ▸ hF).comp (hG _ (φ.chart x).t_pos), ?_⟩
  filter_upwards [h, hg] with y h1 h2
  rw [h1, h2, Function.comp_apply]
  exact congrArg F (hGg (φ.chart y))

/-- **Agreement with Mathlib.** Let the preferred chart at `x` of a charted space `X` modelled on
`ℂ × ℝ` be, near `x`, a chart of `H` in the coordinates `(z, t)`. Then a map from `X` to `H³` is
real analytic at `x` exactly when its coordinates are analytic, `ContMDiffAt` of order `ω`. -/
theorem isAnalyticAt_iff_contMDiffAt [ChartedSpace (ℂ × ℝ) X] (φ : ChartAt H x)
    (hφ : ∀ᶠ y in 𝓝 x, chartAt (ℂ × ℝ) x y = ((φ.chart y).z, (φ.chart y).t)) {f : X → H3} :
    IsAnalyticAt H f x ↔
      ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ω (fun y => ((f y).z, (f y).t)) x := by
  have hx := mem_chart_source (ℂ × ℝ) x
  have hsymm := (chartAt (ℂ × ℝ) x).continuousAt_symm (mem_chart_target (ℂ × ℝ) x)
  rw [ContinuousAt, (chartAt (ℂ × ℝ) x).left_inv hx] at hsymm
  have hc : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ω (fun y => ((f y).z, (f y).t)) x ↔
      ContinuousAt (fun y => ((f y).z, (f y).t)) x ∧ ContDiffAt ℝ ω
        (fun v => ((f ((chartAt (ℂ × ℝ) x).symm v)).z, (f ((chartAt (ℂ × ℝ) x).symm v)).t))
        (chartAt (ℂ × ℝ) x x) := by
    rw [contMDiffAt_iff]
    simp only [mfld_simps, contDiffWithinAt_univ]
    rfl
  rw [hc, isAnalyticAt_iff_of_chart φ, ← hφ.self_of_nhds]
  constructor
  · rintro ⟨F, hF, h⟩
    have h' : ∀ᶠ y in 𝓝 x, ((f y).z, (f y).t) = F (chartAt (ℂ × ℝ) x y) := by
      filter_upwards [h, hφ] with y h1 h2
      rw [h1, h2]
    refine ⟨?_, hF.contDiffAt.congr_of_eventuallyEq ?_⟩
    · exact (hF.continuousAt.comp (f := chartAt (ℂ × ℝ) x)
        ((chartAt (ℂ × ℝ) x).continuousAt hx)).congr (h'.mono fun y hy => hy.symm)
    · filter_upwards [hsymm.eventually h',
        (chartAt (ℂ × ℝ) x).open_target.mem_nhds (mem_chart_target (ℂ × ℝ) x)] with v h1 h2
      rw [h1, (chartAt (ℂ × ℝ) x).right_inv h2]
  · rintro ⟨-, h⟩
    refine ⟨_, h.analyticAt, ?_⟩
    filter_upwards [hφ, (chartAt (ℂ × ℝ) x).open_source.mem_nhds hx] with y h1 h2
    rw [← h1, (chartAt (ℂ × ℝ) x).left_inv h2]

/-- A chart followed by an isometry is real analytic. -/
theorem isAnalyticAt_isometry_comp_chart (φ : ChartAt H x) (g : H3 ≃ᵢ H3) :
    IsAnalyticAt H (fun y => g (φ.chart y)) x := by
  obtain ⟨G, hG, hGg⟩ := CompleteStructure.exists_analyticAt_isometry g
  exact ⟨φ, G, hG _ (φ.chart x).t_pos, Eventually.of_forall fun y => hGg (φ.chart y)⟩

/-- **Non-example.** A continuous map need not be real analytic: where the identity of `H³` is a
chart, the map that sends `(x + i y, t)` to `(|x - a|, t)` is not real analytic at the points of the
plane `x = a`. -/
theorem exists_continuous_not_isAnalyticAt {H : HyperbolicStructure H3} {q : H3} (φ : ChartAt H q)
    (hφ : ∀ᶠ p in 𝓝 q, φ.chart p = p) : ∃ f : H3 → H3, Continuous f ∧ ¬ IsAnalyticAt H f q := by
  refine ⟨fun p => Hyperbolic.UpperHalfSpace.mk (|p.z.re - q.z.re| : ℝ) p.t p.t_pos, ?_,
    fun h => ?_⟩
  · rw [Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    have hc := Hyperbolic.UpperHalfSpace.continuous_coords
    have hz : Continuous fun p : H3 => p.z := continuous_fst.comp hc
    have ht : Continuous fun p : H3 => p.t := continuous_snd.comp hc
    exact (Complex.continuous_ofReal.comp
      ((Complex.continuous_re.comp hz).sub continuous_const).abs).prodMk ht
  obtain ⟨F, hF, hFf⟩ := (isAnalyticAt_iff_of_chart φ).1 h
  rw [hφ.self_of_nhds] at hF
  let c : ℝ → H3 := fun s => Hyperbolic.UpperHalfSpace.mk (q.z + s) q.t q.t_pos
  have hc0 : c 0 = q := Hyperbolic.UpperHalfSpace.ext (by simp [c]) rfl
  have hc : Continuous c := by
    rw [Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    change Continuous fun s : ℝ => (q.z + s, q.t)
    fun_prop
  have h0 : Tendsto c (𝓝 0) (𝓝 q) := hc0 ▸ hc.continuousAt
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, |s| = (F (q.z + s, q.t)).1.re := by
    filter_upwards [h0.eventually hFf, h0.eventually hφ] with s h1 h2
    rw [h2] at h1
    change _ = F (q.z + s, q.t) at h1
    rw [← h1]
    simp [c]
  have hF' : DifferentiableAt ℝ F (q.z + ((0 : ℝ) : ℂ), q.t) := by
    rw [Complex.ofReal_zero, add_zero]
    exact hF.differentiableAt
  refine not_differentiableAt_abs_zero (DifferentiableAt.congr_of_eventuallyEq ?_ h1)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (q.z + s, q.t)) 0 := by fun_prop
  exact Complex.reCLM.differentiableAt.comp _ ((hF'.comp (0 : ℝ) h2).fst)

/-! ### Analytic continuation -/

section Lift

variable {E : Type v} [TopologicalSpace E]

/-- The developing map is given by every analytic continuation: if `f` continues the chart `φ₀`
along the image of a path `a` from the base point, then `D` is `f s ∘ p` near `a s`. -/
theorem eventually_eq_continuation_comp {p : C(E, X)} {e₀ e : E} {φ₀ : ChartAt H (p e₀)}
    {D : E → H3} (hD : IsDevelopingMap H p e₀ φ₀ D) (a : Path e₀ e) {f : I → X → H3}
    (hf : IsAnalyticContinuation H φ₀ (a.map p.continuous) f) (s : I) :
    ∀ᶠ q in 𝓝 (a s), D q = f s (p q) := by
  obtain ⟨⟨hp, -, -⟩, hdev, hD0⟩ := isDevelopingMap_iff.1 hD
  have hp' := hp.isLocalHomeomorph
  obtain ⟨c, hc, hcc, hcD⟩ := CompleteStructure.exists_continuation hp' hdev a.toContinuousMap
  have h := CompleteStructure.eventually_continuation_eq (atlas := H.atlas)
    (γ := (a.map p.continuous).toContinuousMap) (f := f) (c := c) (fun t => ?_) hf.eventually_eq
    hc hcc ?_ s
  · filter_upwards [hcD s, p.continuous.continuousAt.eventually h] with q h1 h2
    rw [h1, h2]
  · obtain ⟨φ, F, hF, hFf⟩ := hf.isAnalyticAt t
    exact ⟨φ.chart, φ.mem_atlas, φ.mem_source, F, hF, hFf⟩
  · have h0 := hcD 0
    rw [show a.toContinuousMap 0 = e₀ from a.source] at h0
    rw [show (a.map p.continuous).toContinuousMap 0 = p e₀ from (a.map p.continuous).source,
      ← hp'.map_nhds_eq e₀]
    refine eventually_map.2 ?_
    have h2 := hf.eventually_eq_chart
    filter_upwards [h0, hD0, p.continuous.continuousAt.eventually h2] with q h1 h2 h3
    rw [h3, ← h1, h2]

/-- A path of the base of a covering is the image of a path of the total space. -/
theorem exists_path_map_eq {p : C(E, X)} (hp : IsCoveringMap p) {e₀ : E} (α : Path (p e₀) y) :
    ∃ (e : E) (he : y = p e) (a : Path e₀ e), a.map p.continuous = α.cast rfl he.symm := by
  have h0 : α.toContinuousMap 0 = p e₀ := α.source
  let a : Path e₀ (hp.liftPath α.toContinuousMap e₀ h0 1) :=
    ⟨hp.liftPath α.toContinuousMap e₀ h0, hp.liftPath_zero α.toContinuousMap e₀ h0, rfl⟩
  have ha : ∀ s, p (a s) = α s := fun s => congrFun (hp.liftPath_lifts α.toContinuousMap e₀ h0) s
  have h1 : y = p (hp.liftPath α.toContinuousMap e₀ h0 1) := α.target.symm.trans (ha 1).symm
  exact ⟨_, h1, a, Path.ext (funext ha)⟩

end Lift

/-- Every chart can be continued analytically along every path that starts in its domain. -/
theorem exists_isAnalyticContinuation [ConnectedSpace X] (φ₀ : ChartAt H x) (α : Path x y) :
    ∃ f, IsAnalyticContinuation H φ₀ α f := by
  obtain ⟨E, _, p, hp, hs, hE⟩ := CompleteStructure.exists_universalCovering H.exists_mem_atlas
  obtain ⟨e₀, rfl⟩ := hs x
  obtain ⟨D, hD, -⟩ := existsUnique_isDevelopingMap (p := ⟨p, hp.continuous⟩) ⟨hp, hE, rfl⟩ φ₀
  obtain ⟨e, rfl, a, ha : _ = α⟩ := exists_path_map_eq (p := ⟨p, hp.continuous⟩) hp α
  subst ha
  obtain ⟨f, hf, -⟩ := hD.exists_continuation e a
  exact ⟨f, hf⟩

/-- The analytic continuation of a chart along a path is, near each point of the path, each chart
there followed by an isometry. -/
theorem exists_isometry_continuation [ConnectedSpace X] {φ₀ : ChartAt H x} {α : Path x y}
    {f : I → X → H3} (hf : IsAnalyticContinuation H φ₀ α f) (s : I) (φ : ChartAt H (α s)) :
    ∃ g : H3 ≃ᵢ H3, ∀ᶠ z in 𝓝 (α s), f s z = g (φ.chart z) := by
  obtain ⟨E, _, p, hp, hs, hE⟩ := CompleteStructure.exists_universalCovering H.exists_mem_atlas
  obtain ⟨e₀, rfl⟩ := hs x
  obtain ⟨D, hD, -⟩ := existsUnique_isDevelopingMap (p := ⟨p, hp.continuous⟩) ⟨hp, hE, rfl⟩ φ₀
  obtain ⟨e, rfl, a, ha : _ = α⟩ := exists_path_map_eq (p := ⟨p, hp.continuous⟩) hp α
  subst ha
  obtain ⟨g, hg⟩ := (isDevelopingMap_iff.1 hD).2.1 φ.chart φ.mem_atlas (a s) φ.mem_source
  refine ⟨g, (eventually_comp_iff hp.isLocalHomeomorph).1 ?_⟩
  filter_upwards [eventually_eq_continuation_comp hD a hf s, hg] with q h1 h2
  exact h1.symm.trans h2

/-- **Monodromy.** The analytic continuations of a chart along two homotopic paths agree near the
common end of the paths. In particular the continuation along one path is unique there. -/
theorem eventually_eq_of_homotopic [ConnectedSpace X] {φ₀ : ChartAt H x} {α β : Path x y}
    (h : α.Homotopic β) {f g : I → X → H3} (hf : IsAnalyticContinuation H φ₀ α f)
    (hg : IsAnalyticContinuation H φ₀ β g) : ∀ᶠ z in 𝓝 y, f 1 z = g 1 z := by
  obtain ⟨E, _, p, hp, hs, hE⟩ := CompleteStructure.exists_universalCovering H.exists_mem_atlas
  obtain ⟨e₀, rfl⟩ := hs x
  obtain ⟨D, hD, -⟩ := existsUnique_isDevelopingMap (p := ⟨p, hp.continuous⟩) ⟨hp, hE, rfl⟩ φ₀
  obtain ⟨e, rfl, a, ha : _ = α⟩ := exists_path_map_eq (p := ⟨p, hp.continuous⟩) hp α
  obtain ⟨e', he, b, hb⟩ := exists_path_map_eq (p := ⟨p, hp.continuous⟩) hp β
  have h1 : e' = e := by
    have ha' := (hp.eq_liftPath_iff' (γ := α.toContinuousMap) (e := e₀) α.source
      (Γ := a.toContinuousMap)).2 ⟨funext fun s => congrArg (fun c : Path _ _ => c s) ha, a.source⟩
    have hb' := (hp.eq_liftPath_iff' (γ := β.toContinuousMap) (e := e₀) β.source
      (Γ := b.toContinuousMap)).2 ⟨funext fun s => congrArg (fun c : Path _ _ => c s) hb, b.source⟩
    have h := hp.liftPath_apply_one_eq_of_homotopicRel h e₀ α.source β.source
    rw [← ha', ← hb'] at h
    exact b.target.symm.trans (h.symm.trans a.target)
  subst h1 ha
  have hb : _ = β := hb
  subst hb
  refine (eventually_comp_iff hp.isLocalHomeomorph).1 ?_
  have h2 := eventually_eq_continuation_comp hD a hf 1
  have h3 := eventually_eq_continuation_comp hD b hg 1
  rw [a.target] at h2
  rw [b.target] at h3
  filter_upwards [h2, h3] with q h4 h5
  exact h4.symm.trans h5

/-- The projection of an orbit space of `H³` is a universal covering of it, at each point. -/
theorem isUniversalCovering_projection (S : CompleteStructure X) (q : H3) :
    IsUniversalCovering (projection S) q (projection S q) :=
  ⟨S.proj_isQuotientCoveringMap.isCoveringMap,
    inferInstanceAs (SimplyConnectedSpace Hyperbolic.UpperHalfSpace), rfl⟩

/-! ### Developing maps -/

section

variable {E : Type v} [TopologicalSpace E] {p : C(E, X)} {e₀ : E} {φ₀ : ChartAt H (p e₀)}
  {D : E → H3}

/-- **The developing map is locally a chart.** On the universal covering `p`, the map `D` is the
developing map that continues `φ₀` if and only if it is near each point each chart there composed
with `p` and followed by an isometry, and is `φ₀ ∘ p` near the base point. -/
theorem isDevelopingMap_iff_chart (hp : IsUniversalCovering p e₀ (p e₀)) :
    IsDevelopingMap H p e₀ φ₀ D ↔
      (∀ (e : E) (φ : ChartAt H (p e)), ∃ g : H3 ≃ᵢ H3, ∀ᶠ q in 𝓝 e, D q = g (φ.chart (p q))) ∧
        ∀ᶠ q in 𝓝 e₀, D q = φ₀.chart (p q) := by
  rw [isDevelopingMap_iff]
  exact ⟨fun h => ⟨fun e φ => h.2.1 φ.chart φ.mem_atlas e φ.mem_source, h.2.2⟩,
    fun h => ⟨hp, fun φ hφ e he => h.1 e ⟨φ, hφ, he⟩, h.2⟩⟩

/-- **The developing map.** Every chart over the base point of a universal covering continues to
exactly one developing map. -/
theorem existsUnique_developingMap (hp : IsUniversalCovering p e₀ (p e₀))
    (φ₀ : ChartAt H (p e₀)) : ∃! D : E → H3, IsDevelopingMap H p e₀ φ₀ D :=
  existsUnique_isDevelopingMap hp φ₀

/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_developingMap (h : IsDevelopingMap H p e₀ φ₀ D) : IsLocalHomeomorph D :=
  h.isLocalHomeomorph

/-- **Non-example.** A constant map is not a developing map. -/
theorem ne_const_of_isDevelopingMap (h : IsDevelopingMap H p e₀ φ₀ D) (q : H3) :
    D ≠ fun _ => q := by
  rintro rfl
  have := h.isUniversalCovering.2.1
  have h1 := h.isLocalHomeomorph.isOpenMap.isOpen_range
  rw [Set.range_const] at h1
  exact _root_.not_isOpen_singleton q h1

/-- **Agreement with `GXStructure.IsDevelopingMap`.** -/
theorem gxStructure_isDevelopingMap (h : IsDevelopingMap H p e₀ φ₀ D)
    (T : GXStructure (H3 ≃ᵢ H3) H3 X)
    (hT : T.atlas = (fun φ : OpenPartialHomeomorph X H3 => φ.toPartialHomeomorph) '' H.atlas) :
    T.IsDevelopingMap p D := by
  intro e φ hφ he
  rw [hT] at hφ
  obtain ⟨φ, hφ, rfl⟩ := hφ
  exact (isDevelopingMap_iff.1 h).2.1 φ hφ e he

end

/-- **Agreement with the developing pairs of the library.** -/
theorem isDevelopingMap_developingPair_iff {E : Type v} [TopologicalSpace E] {Γ : Type*} [Group Γ]
    [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) {p : C(E, X)}
    (hp : ∀ q, p q = e.symm (Quotient.mk _ q)) {e₀ : E}
    {φ₀ : ChartAt P.toHyperbolicStructure (p e₀)} {D : E → H3} :
    IsDevelopingMap P.toHyperbolicStructure p e₀ φ₀ D ↔
      (∃ g : H3 ≃ᵢ H3, D = g ∘ P.dev) ∧ ∀ᶠ q in 𝓝 e₀, D q = φ₀.chart (p q) := by
  have hp' : ⇑p = fun q => e.symm (Quotient.mk _ q) := funext hp
  have hc : IsCoveringMap p := hp' ▸ P.isQuotientCoveringMap_proj.isCoveringMap
  have := P.simplyConnectedSpace
  have hdev : ∀ φ ∈ P.atlas, ∀ q : E, p q ∈ φ.source →
      ∃ g : H3 ≃ᵢ H3, ∀ᶠ r in 𝓝 q, P.dev r = g (φ (p r)) := by
    rw [hp']
    exact P.dev_eventuallyEq
  rw [isDevelopingMap_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    obtain ⟨g, hg⟩ := exists_isometry_forall_dev_eq hc.isLocalHomeomorph P.exists_mem_atlas hdev h1
    exact ⟨⟨g, funext hg⟩, h2⟩
  · rintro ⟨⟨g, rfl⟩, h2⟩
    refine ⟨⟨hc, inferInstance, rfl⟩, fun φ hφ q hq => ?_, h2⟩
    obtain ⟨g', hg'⟩ := hdev φ hφ q hq
    exact ⟨g * g', hg'.mono fun r hr => congrArg g hr⟩

/-- **Example: orbit spaces.** Let the charts of `H` be the local inverses of the projection from
`H³` onto the orbit space `X = H³/Γ`. Then the developing map that continues the local inverse with
the value `q` is the identity of `H³`. -/
theorem isDevelopingMap_id (S : CompleteStructure X)
    (hH : ∀ φ ∈ H.atlas, ∀ x ∈ φ.source, projection S (φ x) = x) (q : H3)
    (φ₀ : ChartAt H (projection S q)) (h₀ : φ₀.chart (projection S q) = q) :
    IsDevelopingMap H ⟨projection S, (isUniversalCovering_projection S q).1.continuous⟩ q φ₀
      id := by
  refine isDevelopingMap_iff.2 ⟨isUniversalCovering_projection S q,
    fun φ hφ e he => CompleteStructure.eventually_eq_localInverse S (hH φ hφ) he, ?_⟩
  have hc : ContinuousAt (projection S) q :=
    (isUniversalCovering_projection S q).1.continuous.continuousAt
  obtain ⟨g, hg, h⟩ := CompleteStructure.exists_eventually_eq_of_proj_eq S (f' := id)
    (ContinuousAt.comp (f := projection S) (φ₀.chart.continuousAt φ₀.mem_source) hc) continuousAt_id
    (hc.eventually (φ₀.chart.open_source.mem_nhds φ₀.mem_source) |>.mono fun z hz =>
      (hH _ φ₀.mem_atlas _ hz).symm)
  have h1 : g q = q := by
    have h2 := h.self_of_nhds
    rw [Function.comp_apply, h₀] at h2
    exact h2.symm
  rw [S.free g hg q h1] at h
  exact h

/-- **Monodromy of an orbit space.** Let the charts of `H` be the local inverses of the projection
from `H³` onto the orbit space `X = H³/Γ`, and let `γ` be in `Γ`. A path from `q` to `γ q` gives a
loop of `X`. Continuing the local inverse with the value `q` along this loop leads to the same local
inverse followed by `γ`. -/
theorem eventually_eq_of_loop (S : CompleteStructure X)
    (hH : ∀ φ ∈ H.atlas, ∀ x ∈ φ.source, projection S (φ x) = x) {q : H3}
    (φ₀ : ChartAt H (projection S q)) (h₀ : φ₀.chart (projection S q) = q) {γ : H3 ≃ᵢ H3}
    (hγ : γ ∈ S.Γ) (a : Path q (γ q)) {f : I → X → H3}
    (hf : IsAnalyticContinuation H φ₀
      (a.map (isUniversalCovering_projection S q).1.continuous) f) :
    ∀ᶠ x in 𝓝 (projection S q), f 1 x = γ (φ₀.chart x) := by
  have hD := isDevelopingMap_id S hH q φ₀ h₀
  have hp := (isUniversalCovering_projection S q).1.isLocalHomeomorph
  have hinv : ∀ z, projection S (γ z) = projection S z := fun z =>
    S.proj_isQuotientCoveringMap.map_smul ⟨γ, hγ⟩
  have h1 := eventually_eq_continuation_comp hD a hf 1
  rw [a.target] at h1
  have h2 := (isDevelopingMap_iff.1 hD).2.2
  refine (eventually_comp_iff hp).1 ?_
  filter_upwards [γ.continuous.continuousAt.eventually h1, h2] with z h3 h4
  have h5 : γ z = f 1 (projection S (γ z)) := h3
  have h6 : z = φ₀.chart (projection S z) := h4
  rw [← hinv, ← h5, hinv, ← h6]

/-- **Example: the complement of a point.** The complement of a point `o` of `H³` is simply
connected, hence its own universal cover. With the inclusion into `H³` as its charts, its developing
map is the inclusion. -/
theorem isDevelopingMap_val {o : H3} {H : HyperbolicStructure ({o}ᶜ : Set H3)}
    (hH : ∀ φ ∈ H.atlas, ∀ q ∈ φ.source, φ q = q) (q : ({o}ᶜ : Set H3)) (φ₀ : ChartAt H q) :
    IsDevelopingMap H (ContinuousMap.id _) q φ₀ Subtype.val :=
  isDevelopingMap_iff.2 ⟨⟨(Homeomorph.refl _).isCoveringMap,
    Hyperbolic.UpperHalfSpace.simplyConnectedSpace_compl_singleton o, rfl⟩,
    fun φ hφ e he => ⟨1, by
      filter_upwards [φ.open_source.mem_nhds he] with z hz using (hH φ hφ z hz).symm⟩, by
    filter_upwards [φ₀.chart.open_source.mem_nhds φ₀.mem_source] with z hz
      using (hH _ φ₀.mem_atlas z hz).symm⟩

/-- **Non-example.** The developing map lives on the universal cover. If the group `Γ` of the orbit
space `X = H³/Γ` has an element other than `1`, no map from `X` itself is a developing map, since a
chart comes back changed from a loop. -/
theorem not_isDevelopingMap_orbitSpace (S : CompleteStructure X)
    (hH : ∀ φ ∈ H.atlas, ∀ x ∈ φ.source, projection S (φ x) = x) {q : H3}
    (φ₀ : ChartAt H (projection S q)) (h₀ : φ₀.chart (projection S q) = q) {γ : H3 ≃ᵢ H3}
    (hγ : γ ∈ S.Γ) (hγ1 : γ ≠ 1) (D : X → H3) :
    ¬ IsDevelopingMap H (ContinuousMap.id X) (projection S q) φ₀ D := by
  intro h
  have hγq : projection S (γ q) = projection S q := S.proj_isQuotientCoveringMap.map_smul ⟨γ, hγ⟩
  have h0 : D (projection S q) = q := (isDevelopingMap_iff.1 h).2.2.self_of_nhds.trans h₀
  obtain ⟨f, hf, hD⟩ := h.exists_continuation (projection S (γ q))
    ((PathConnectedSpace.somePath q (γ q)).map (isUniversalCovering_projection S q).1.continuous)
  have h1 : f 1 (projection S q) = γ (φ₀.chart (projection S q)) :=
    (eventually_eq_of_loop S hH φ₀ h₀ hγ _ hf).self_of_nhds
  rw [hγq, h0] at hD
  refine hγ1 (S.free γ hγ q ?_)
  rw [h₀] at h1
  exact h1.symm.trans hD.symm

/-! ### The projection onto an orbit space -/

/-- The projection of `H³` onto an orbit space is that of `Hyperbolic.CompleteStructure.proj`. -/
theorem projection_eq_proj (S : CompleteStructure X) : projection S = S.proj :=
  rfl

/-- Two points of `H³` have the same projection if and only if an element of the group maps one to
the other. -/
theorem projection_eq_iff (S : CompleteStructure X) (p q : H3) :
    projection S p = projection S q ↔ ∃ g ∈ S.Γ, g p = q :=
  S.proj_eq_iff_exists_mem

/-- The projection of `H³` onto an orbit space is a covering map. -/
theorem isCoveringMap_projection (S : CompleteStructure X) : IsCoveringMap (projection S) :=
  S.proj_isQuotientCoveringMap.isCoveringMap

/-- The projection of `H³` onto an orbit space is onto. -/
theorem surjective_projection (S : CompleteStructure X) : Function.Surjective (projection S) :=
  S.proj_isQuotientCoveringMap.surjective

/-! ### Holonomy -/

section

variable {E : Type v} [TopologicalSpace E]

/-- A developing map has exactly one holonomy. -/
theorem existsUnique_isHolonomy [ConnectedSpace X] {H : HyperbolicStructure X} {p : C(E, X)}
    {e₀ : E} {φ₀ : ChartAt H (p e₀)} {D : E → H3} (hD : IsDevelopingMap H p e₀ φ₀ D) :
    ∃! h, IsHolonomy H p D h := by
  obtain ⟨⟨hp, hE, -⟩, hD', -⟩ := isDevelopingMap_iff.1 hD
  obtain ⟨h, hh, huniq⟩ := existsUnique_hol hp H.exists_mem_atlas hD'
  exact ⟨h, ⟨⟨e₀, φ₀, hD⟩, fun T => funext (hh T)⟩,
    fun h' hh' => huniq h' fun T e => congrFun (hh'.comp_eq T) e⟩

/-- Only a local homeomorphism has a holonomy. -/
theorem IsHolonomy.isLocalHomeomorph {H : HyperbolicStructure X} {p : C(E, X)} {D : E → H3}
    {h : deckTransformations p →* (H3 ≃ᵢ H3)} (hh : IsHolonomy H p D h) : IsLocalHomeomorph D :=
  have ⟨_, _, hD⟩ := hh.isDevelopingMap
  hD.isLocalHomeomorph

/-- **Agreement with the developing pairs of the library.** The holonomy of the developing map of a
developing pair sends the covering transformation `q ↦ γ q` to the holonomy of `γ`. -/
theorem IsHolonomy.eq_hol {Γ : Type*} [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) {p : C(E, X)}
    {h : deckTransformations p →* (H3 ≃ᵢ H3)} (hh : IsHolonomy P.toHyperbolicStructure p P.dev h)
    {T : deckTransformations p} {γ : Γ} (hT : ∀ q, (T : E ≃ₜ E) q = γ • q) : h T = P.hol γ := by
  have := P.simplyConnectedSpace
  refine eq_of_forall_apply_dev_eq P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
    P.exists_mem_atlas P.dev_eventuallyEq fun q => ?_
  rw [← P.dev_apply, ← hT]
  exact (congrFun (hh.comp_eq T) q).symm

/-- **The holonomy of an orbit space.** Let `H` be the hyperbolic structure on an orbit space `X` of
`H³` by a group `Γ` whose charts are the local inverses of the projection. The projection is a
universal covering of `X`, the identity of `H³` is a developing map, and its holonomy sends each
covering transformation to itself, so that the holonomy group is `Γ`. -/
theorem exists_isHolonomy_id (S : CompleteStructure X) {H : HyperbolicStructure X}
    (hH : {φ : OpenPartialHomeomorph X H3 | ∀ y ∈ φ.source, projection S (φ y) = y} = H.atlas)
    {p : C(H3, X)} (hp : p = projection S) :
    ∃ h, IsHolonomy H p id h ∧ (∀ T q, h T q = (T : H3 ≃ₜ H3) q) ∧ h.range = S.Γ := by
  let q : H3 := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  have hc := (isUniversalCovering_projection S q).1
  have hE := (isUniversalCovering_projection S q).2.1
  have := (surjective_projection S).connectedSpace hc.continuous
  obtain rfl : p = ⟨projection S, hc.continuous⟩ := ContinuousMap.ext fun x => congrFun hp x
  obtain ⟨s, hs, hsp⟩ := hc.isLocalHomeomorph q
  have hφ : s.symm ∈ H.atlas := hH.subset fun y hy => by rw [hsp]; exact s.right_inv hy
  have h₀ : s.symm (projection S q) = q := by rw [hsp]; exact s.left_inv hs
  obtain ⟨h, hh, -⟩ := existsUnique_isHolonomy (isDevelopingMap_id S (fun φ hφ => hH.ge hφ) q
    ⟨s.symm, hφ, by rw [hsp]; exact s.map_source hs⟩ h₀)
  exact ⟨h, hh, fun T q => (congrFun (hh.comp_eq T) q).symm,
    (Γ_eq_range_hol hc (fun T q => congrFun (hh.comp_eq T) q) continuous_id S fun _ => rfl).symm⟩

/-- **Completeness by the developing map is completeness by Cauchy sequences.** Let `X` be connected
with a hyperbolic structure `H`, and let `S` be the hyperbolic structure of dimension 3 that
contains the charts of `H`. The developing map of `H` is a covering map if and only if `X` is a
complete space for the infimum of the lengths of paths. -/
theorem isComplete_iff_isComplete_manifoldStructure [ConnectedSpace X] (H : HyperbolicStructure X)
    (S : ManifoldStructure 3 X) (hS : ∀ φ ∈ H.atlas,
      φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas) :
    IsComplete H ↔ CompleteSpace S.Metrized := by
  have := H.t2Space
  have := H.secondCountableTopology
  let ι := upperHalfSpaceIsometryEquiv
  constructor
  · intro h
    obtain ⟨E, _, p, e₀, φ₀, D, hD, hc⟩ := isComplete_iff_exists.1 h
    obtain ⟨⟨-, hE, -⟩, hD', -⟩ := isDevelopingMap_iff.1 hD
    obtain ⟨f, rfl⟩ : ∃ f : E ≃ₜ H3, D = f :=
      ⟨(isCoveringMap_iff_isHomeomorph.1 hc).homeomorph D, rfl⟩
    obtain ⟨hq, rfl⟩ := S.exists_eq_ofCovering_of_forall_eventually
      (p := fun a => p (f.symm (ι.symm a)))
      (p.continuous.comp (f.symm.continuous.comp ι.symm.continuous)) fun a => by
        obtain ⟨φ, hφ, hx⟩ := H.exists_mem_atlas (p (f.symm (ι.symm a)))
        obtain ⟨g, hg⟩ := hD' φ hφ _ hx
        have hev : ∀ᶠ e in 𝓝 (f.symm (ι.symm a)), p e ∈ φ.source ∧ f e = g (φ (p e)) :=
          (p.continuous.continuousAt.eventually (φ.open_source.mem_nhds hx)).and hg
        refine ⟨_, hS φ hφ, ι.symm.trans (g.symm.trans ι),
          ((f.symm.continuous.comp ι.symm.continuous).continuousAt.eventually hev).mono
            fun b hb => ⟨⟨hb.1, trivial⟩, ?_⟩⟩
        have h1 : ι.symm b = g (φ (p (f.symm (ι.symm b)))) :=
          (f.apply_symm_apply _).symm.trans hb.2
        exact congrArg ι ((g.symm_apply_apply _).symm.trans (congrArg g.symm h1.symm))
    exact ManifoldStructure.completeSpace_ofCovering hq
  · intro h
    obtain ⟨q, hq, rfl⟩ := S.exists_eq_ofCovering h
    refine isComplete_of_isCoveringMap (p := q ∘ ι) (D := id) ?_ (fun φ hφ y hx => ?_)
      (Homeomorph.refl H3).isCoveringMap
    · exact hq.isCoveringMap.comp_homeomorph ι.toHomeomorph
    · obtain ⟨ψ, hψ, hs, hev⟩ := ManifoldStructure.exists_chart_ofCovering hq (ι y)
      obtain ⟨g, hg⟩ := (ManifoldStructure.ofCovering hq).compatible _ (hS φ hφ) _ hψ (q (ι y))
        ⟨⟨hx, trivial⟩, hs⟩
      have h1 : ∀ᶠ b in 𝓝 (ι y), b = g (ι (φ (q b))) :=
        (hev.and (hq.isCoveringMap.continuous.continuousAt.eventually hg)).mono fun b hb =>
          hb.1.symm.trans hb.2
      refine ⟨ι.trans (g.trans ι.symm), (ι.continuous.continuousAt.eventually h1).mono
        fun z hz => ?_⟩
      change z = ι.symm (g (ι (φ (q (ι z)))))
      rw [← hz, ι.symm_apply_apply]

/-- **A complete manifold is the quotient by its holonomy group.** If `H` is complete and `h` is the
holonomy of its developing map `D`, then `X` is the orbit space of `H³` by the image of `h`, and `D`
followed by the projection of `H³` onto `X` is the universal covering. -/
theorem exists_completeStructure_of_isComplete [ConnectedSpace X] {H : HyperbolicStructure X}
    (hH : IsComplete H) {p : C(E, X)} {D : E → H3} {h : deckTransformations p →* (H3 ≃ᵢ H3)}
    (hh : IsHolonomy H p D h) :
    ∃ S : CompleteStructure X, S.Γ = h.range ∧ projection S ∘ D = p := by
  obtain ⟨e₀, φ₀, hD⟩ := hh.isDevelopingMap
  obtain ⟨hp, hE, -⟩ := hD.isUniversalCovering
  have := H.t2Space
  have hs : Function.Surjective p := (isQuotientCoveringMap_deck hp H.exists_mem_atlas).surjective
  obtain ⟨S, hS, hSD⟩ := exists_completeStructure_of_isCoveringMap hp hs
    (fun T e => congrFun (hh.comp_eq T) e) (hD.isCoveringMap_iff_isComplete.2 hH)
  exact ⟨S, hS, funext hSD⟩

/-- A closed hyperbolic manifold is complete. -/
theorem isComplete_of_compactSpace [ConnectedSpace X] [CompactSpace X] (H : HyperbolicStructure X) :
    IsComplete H := by
  obtain ⟨S, hS, -⟩ := H.existsUnique_manifoldStructure
  exact (isComplete_iff_isComplete_manifoldStructure H S hS).2 S.completeSpace_of_compactSpace

/-- The hyperbolic structure of a developing pair is complete if and only if the developing map of
the pair is a covering map. -/
theorem isComplete_toHyperbolicStructure_iff {Γ : Type*} [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) :
    IsComplete P.toHyperbolicStructure ↔ P.IsComplete := by
  have := P.simplyConnectedSpace
  have := P.connectedSpace_base
  have hp := P.isQuotientCoveringMap_proj.isCoveringMap
  refine ⟨fun h => ?_, isComplete_of_isCoveringMap hp P.dev_eventuallyEq⟩
  obtain ⟨E', _, p', e₁, φ₁, D', hD', hc⟩ := isComplete_iff_exists.1 h
  obtain ⟨⟨hp', hE', -⟩, hD₁, -⟩ := isDevelopingMap_iff.1 hD'
  exact (isCoveringMap_dev_iff hp hp' P.exists_mem_atlas P.dev_eventuallyEq hD₁).2 hc

/-- **Example.** The complement of the Borromean rings in the 3-sphere has a complete hyperbolic
structure. -/
theorem exists_isComplete_borromeanRings :
    ∃ H : HyperbolicStructure ↥Knot.borromeanRings.complement, IsComplete H := by
  obtain ⟨-, -, -, -, -, -, -, S, -, hS, -⟩ :=
    CompleteStructure.exists_developingPair_borromeanRings
  exact ⟨_, (isComplete_toHyperbolicStructure_iff _).2 hS⟩

/-- **Non-example.** The complement of a point in `H³`, with the structure whose chart is the
inclusion into `H³`, is not complete: its developing map, the inclusion, misses the point. -/
theorem exists_not_isComplete_compl_singleton (p : H3) :
    ∃ H : HyperbolicStructure ({p}ᶜ : Set H3),
      (∃ φ ∈ H.atlas, φ.source = Set.univ ∧ ∀ q : ({p}ᶜ : Set H3), φ q = q) ∧ ¬ IsComplete H := by
  obtain ⟨P, -, -, hP, hφ⟩ := DevelopingPair.exists_dev_eq_val_compl_singleton p
  exact ⟨P.toHyperbolicStructure, hφ, fun h => hP ((isComplete_toHyperbolicStructure_iff P).1 h)⟩

end

end ComparisonTheorems.DevelopingSanity
