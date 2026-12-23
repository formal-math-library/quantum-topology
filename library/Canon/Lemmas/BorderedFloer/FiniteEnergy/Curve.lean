/-
The curves of a bordered diagram by properness and finite energy.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.FiniteEnergy.Corner

/-!
# Curves of finite energy

Lipshitz, Ozsváth and Thurston define the holomorphic curves of a bordered diagram by ten
conditions on a map of a punctured surface, among them properness and finite energy, and conclude
that the curves are asymptotic to points where α- and β-curves meet.  The library's
`AnalyticBorderedDiagram.IsCurve` says this continuous extension instead.  Both are the same by
`AnalyticBorderedDiagram.isFiniteEnergyCurve_iff`.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram.IsFiniteEnergyCurve`: the ten conditions.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.isProperMap_restrict_iff`: proper maps of punctured
  compact spaces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A map of the decorated source `S`, less its punctures, to `Σ × [0, 1] × ℝ` with the ten
conditions of the source: `u` and `v` are its projections to `Σ` and to the strip, with the values
of the extension at the punctures `e`; their values at the punctures `-` and `+` do not matter.
The area form of the metric `g` is the symplectic form of the filled surface.

See more: lot-bordered-heegaard-floer p.50 -/
structure IsFiniteEnergyCurve
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : H.admissibleStructures) (S : DecoratedSource k)
    [ChartedSpace (EuclideanHalfSpace 2) S.Surface] (u : S.Surface → H.Surface)
    (v : S.Surface → ℂ) : Prop where
  /-- The source is a Riemann surface with its punctures on the boundary. -/
  source : BorderedRiemannSurface S.Surface ∧
    S.minus ∪ S.plus ∪ S.east ⊆ (𝓡∂ 2).boundary S.Surface
  /-- The map goes to `Σ × [0, 1] × ℝ`. -/
  mapsTo : MapsTo (fun q => (u q, v q)) (S.minus ∪ S.plus ∪ S.east)ᶜ
    ({H.puncture}ᶜ ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1})
  /-- With the punctures `e` filled in it goes to the product with the filled surface. -/
  mapsTo_filled : MapsTo (fun q => (u q, v q)) (S.minus ∪ S.plus)ᶜ
    (univ ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1})
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary S.Surface \ (S.minus ∪ S.plus ∪ S.east),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- The map is smooth, also at the boundary. -/
  smooth : ∀ q ∉ S.minus ∪ S.plus ∪ S.east,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u q ∧ ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v q
  /-- (1) It is holomorphic. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface, ∀ z ∈ insideTarget e,
    DifferentiableAt ℂ (v ∘ insideParam e) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ insideParam e) z Complex.I =
        J.1 ((v ∘ insideParam e) z).re ((u ∘ insideParam e) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ insideParam e) z (1 : ℂ))
  /-- (2) It is proper. -/
  proper : IsProperMap (mapsTo.restrict _ _ _)
  /-- (3) It extends over the punctures `e` to a proper map. -/
  proper_filled : IsProperMap (mapsTo_filled.restrict _ _ _)
  /-- (4) Its energy is finite, on the domain of each chart, finitely many of which cover the
  source: the integral of the symplectic form of the surface, and together the integrals of
  `φ(t) ds ∧ dt` for the densities `φ` of total mass one on the line. -/
  energy : ∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∫⁻ z in insideTarget e, ENNReal.ofReal (areaJacobian g (u ∘ insideParam e) z) ≤ C ∧
      ∀ φ : ℝ → ℝ≥0∞, Measurable φ → ∫⁻ t, φ t = 1 →
        ∫⁻ z in insideTarget e, φ ((v ∘ insideParam e) z).im *
          ‖deriv (v ∘ insideParam e) z‖ₑ ^ 2 ≤ C
  /-- (5) The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  branchedCover : (∀ q c, ∃ r ∈ connectedComponent q \ (S.minus ∪ S.plus ∪ S.east), v r ≠ c) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ S.minus ∪ S.plus ∪ S.east ∧ v q = w}.ncard = H.genus
  /-- (6) The height tends to `-∞` at the punctures `-`. -/
  tendsto_bot : ∀ q ∈ S.minus, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot
  /-- (7) It tends to `+∞` at the punctures `+`. -/
  tendsto_top : ∀ q ∈ S.plus, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- (8) At the punctures `e` the map tends to their chords. -/
  hasChord : ∀ q : S.east, H.HasChord u q (S.chord q)
  /-- (9) The region of the basepoint is not covered. -/
  avoids : ∀ q ∉ S.minus ∪ S.plus ∪ S.east, u q ∉ H.baseRegion
  /-- (10) Each β-circle and each α-circle is met once at every height. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ S.minus ∪ S.plus ∪ S.east ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    ∀ i, ∃! q, q ∉ S.minus ∪ S.plus ∪ S.east ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)

/-- A map of a subset of a compact space to a subset of another is proper exactly when it is
continuous and has no cluster point in the target where the subset ends. -/
theorem isProperMap_restrict_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {s : Set X} {t : Set Y} (h : MapsTo f s t) :
    IsProperMap (h.restrict f s t) ↔
      ContinuousOn f s ∧ ∀ x ∉ s, ∀ y ∈ t, ¬ MapClusterPt y (𝓝[s] x) f := by
  rw [isProperMap_iff_ultrafilter_of_t2]
  have hco : Continuous (h.restrict f s t) ↔ ContinuousOn f s := by
    rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
    rfl
  rw [hco]
  refine and_congr_right fun hc => ⟨fun hp x hx y hy hcl => ?_, fun hp 𝒰 y hy => ?_⟩
  · obtain ⟨𝒱, h𝒱, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hs : s ∈ 𝒱 := h𝒱 self_mem_nhdsWithin
    have hrange : range (Subtype.val : s → X) ∈ 𝒱 := by rwa [Subtype.range_val]
    set 𝒰 : Ultrafilter s := 𝒱.comap Subtype.val_injective hrange
    have hmap : map (Subtype.val : s → X) 𝒰 = 𝒱 := by
      rw [Ultrafilter.coe_comap, map_comap_of_mem hrange]
    obtain ⟨x', hx'⟩ := hp (𝒰 := 𝒰) (y := ⟨y, hy⟩) (by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      have : Tendsto (f ∘ Subtype.val) (𝒰 : Filter s) (𝓝 y) := by
        rw [← tendsto_map'_iff, hmap]
        exact hlim
      exact this)
    have h1 : (𝒱 : Filter X) ≤ 𝓝 (x' : X) := by
      rw [← hmap]
      exact (map_mono hx').trans (continuous_subtype_val.tendsto x')
    have h2 : (𝒱 : Filter X) ≤ 𝓝 x := h𝒱.trans nhdsWithin_le_nhds
    exact hx ((tendsto_nhds_unique (f := id) h1 h2) ▸ x'.2)
  · obtain ⟨x, hx⟩ : ∃ x, map (Subtype.val : s → X) 𝒰 ≤ 𝓝 x := by
      obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Subtype.val) (by simp)
      exact ⟨x, hx⟩
    by_cases hxs : x ∈ s
    · refine ⟨⟨x, hxs⟩, ?_⟩
      rw [nhds_subtype_eq_comap]
      exact map_le_iff_le_comap.1 hx
    · refine (hp x hxs y y.2 (mapClusterPt_iff_ultrafilter.2 ⟨𝒰.map Subtype.val, ?_, ?_⟩)).elim
      · refine le_inf hx (le_principal_iff.2 ?_)
        exact mem_map.2 (univ_mem' fun q => q.2)
      · exact (continuous_subtype_val.tendsto y).comp hy

/-- The equation of a curve at a point only depends on the map near the point. -/
theorem equation_congr {J : H.StructureFamily} {U U' : ℂ → H.Surface} {z : ℂ} {s : ℝ}
    (hU : U =ᶠ[𝓝 z] U') (h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U' z Complex.I =
      J s (U' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U' z (1 : ℂ))) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
      J s (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) := by
  have hd : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z : ℂ →L[ℝ] ℂ) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U' z :=
    hU.mfderiv_eq
  have hJ : ∀ b c : H.Surface, b = c → ∀ w : ℂ, (J s b w : ℂ) = J s c w := fun b c hbc w => by
    rw [hbc]
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hd).trans (Eq.trans h
    ((hJ _ _ hU.self_of_nhds.symm _).trans
      (congrArg (fun L : ℂ →L[ℝ] ℂ => (J s (U z) (L 1) : ℂ)) hd.symm)))

end BorderedFloer.AnalyticBorderedDiagram
