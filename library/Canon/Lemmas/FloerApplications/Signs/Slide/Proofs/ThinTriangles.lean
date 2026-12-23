/-
Lemmas only: the small triangles from the crossings to their translates of a thin slide are alone.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinRegions
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinUniqueness
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSplit

/-!
# The small triangles of translates

In given neighbourhoods of the crossings every choice of crossings, one on each circle, bounds
with its translates and the rising zeros disjoint regions of small translates, each meeting the
circles before the slide and the thin family in those of its band only.  A multi-periodic domain
that is not negative outside them is zero: they keep clear of the falling zeros.  These are the
data of the count of one triangle from each generator to its translate.

## Main results

* `FarFloer.Signs.exists_thinTriangles`: the regions and the uniqueness.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- **The small triangles of translates.**  For small parameters the crossings and their
translates bound with the rising zeros disjoint regions off the avoided set, outside of which no
non-trivial multi-periodic domain with a witness in that set is non-negative. -/
theorem exists_thinTriangles {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) :
    ∃ U : S → Set S, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        (∀ l, thinTop B ν η l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) ∧
        ∀ (Kw : Set S) (circ : S → Fin d) (lo hi : S → ℝ) (V : S → Set S) (T T' : S → S),
          IsThinTranslates B ν η a Kw circ lo hi V T T' →
          (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, V p ⊆ U p) →
          ∀ (x : Fin d → S) (τ : Equiv.Perm (Fin d)),
            (∀ c, x c ∈ range (a c) ∩ range (B.coreCurve (τ c))) →
            ∃ (Kr E : Fin d → Set S) (Φ : Fin d → S → ℂ) (Ψ : Fin d → ℂ → S)
              (χ : Fin d → OpenPartialHomeomorph S ℂ),
              (∀ c, IsTranslateRegion (circleSet a) (a c) (B.coreCurve (τ c))
                (thinFamily B ν η (τ c)) (Kr c) (E c) (Φ c) (Ψ c) (χ c)) ∧
              Pairwise (onFun Disjoint Kr) ∧
              (∀ c, circleSet B.coreCurve ∩ Kr c ⊆ range (B.coreCurve (τ c))) ∧
              (∀ c, circleSet (thinFamily B ν η) ∩ Kr c ⊆ range (thinFamily B ν η (τ c))) ∧
              (∀ c, Ψ c (-Complex.I) = x c ∧ Ψ c Complex.I = T (x c) ∧
                Ψ c (-1) = thinTop B ν η (τ c)) ∧
              (∀ c, Disjoint (Kr c) K) ∧
              ∀ (W Tw : Set S), W.Nonempty → W ⊆ K → Tw ⊆ K →
                IsCircleWitness W Tw a B.coreCurve →
                (∀ (i : Fin 3) p, p ∈ (⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r)) ∩
                    (⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r)) →
                  ∃ ch, IsCrossingChart univ
                    (⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))
                    (⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r))
                    p ch) →
                circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅ →
                Dense (⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))ᶜ →
                ∀ φ : S → ℤ, (∀ i : Fin 3,
                  IsPeriodicDomain univ (⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))
                    (⋃ j ∈ {j | j ≠ i}, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] j r))
                    W φ) →
                (∀ p ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r),
                  p ∉ ⋃ c, Kr c → 0 ≤ φ p) →
                ∀ p ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r), φ p = 0 := by
  classical
  obtain ⟨U, hU, hev⟩ := exists_thinRegions ha hae hb hab haA hcor
  refine ⟨U, hU, ?_⟩
  filter_upwards [hev, eventually_eq_zero_of_nonneg_near_bottom ha haA] with ν h1 h2
  filter_upwards [h1, h2] with η ⟨P, hzeros, hreg⟩ ⟨_, htest⟩
  refine ⟨P, fun l => (hzeros l).1, fun Kw circ lo hi V T T' H hV x τ hx => ?_⟩
  have hxm : ∀ c, x c ∈ circleSet a ∩ circleSet B.coreCurve := fun c =>
    ⟨mem_iUnion.2 ⟨c, (hx c).1⟩, mem_iUnion.2 ⟨τ c, (hx c).2⟩⟩
  have hregion : ∀ c, ∃ (Kr E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet a) (a c) (B.coreCurve (τ c)) (thinFamily B ν η (τ c))
        Kr E Φ Ψ χ ∧
      Kr ⊆ posBand B (τ c) '' {q | |q.2| < 1} ∧
      (∀ q ∈ Kr, q ∈ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) →
        q ∈ range (B.coreCurve (τ c)) ∪ range (thinFamily B ν η (τ c))) ∧
      thinBottom B ν η (τ c) ∉ Kr ∧
      Ψ (-Complex.I) = x c ∧ Ψ Complex.I = T (x c) ∧ Ψ (-1) = thinTop B ν η (τ c) := fun c => by
    have hT : T (x c) ∈ range (thinFamily B ν η (τ c)) := by
      by_cases hl : τ c = B.slid
      · have := H.inter_slid.symm.subset (Or.inl ⟨x c, ⟨(hxm c).1, hl ▸ (hx c).2⟩, rfl⟩)
        exact hl ▸ this.2
      · exact ((H.bijOn _ hl).mapsTo ⟨(hxm c).1, (hx c).2⟩).2
    obtain ⟨Kr, E, Φ, Ψ, χ, hR, hsub, h⟩ := hreg c (τ c) (x c) (hx c) (T (x c))
      (hV _ (hxm c) (H.near _ (hxm c)).1) ⟨((H.near _ (hxm c)).2 c).1 (hx c).1, hT⟩
      fun hl => H.left _ ⟨(hxm c).1, hl ▸ (hx c).2⟩
    exact ⟨Kr, E, Φ, Ψ, χ, hR, hsub, h⟩
  choose Kr E Φ Ψ χ hR hstrip hother hbot hvert using hregion
  have hband : ∀ c l q, q ∈ Kr c → q ∈ posBand B l '' {q | |q.2| < 1} → l = τ c := by
    rintro c l q hq ⟨r, hr, rfl⟩
    obtain ⟨r', hr', he⟩ := hstrip c hq
    obtain ⟨r'', hr'', he''⟩ := exists_shell_eq_posBand B (τ c) r'
    exact eq_of_posBand_eq_shell hr (hr''.symm ▸ hr') (he''.trans he).symm
  have hcore : ∀ l q, q ∈ range (B.coreCurve l) → q ∈ posBand B l '' {q | |q.2| < 1} :=
    fun l q hq => by
      obtain ⟨s, rfl⟩ := (range_posBand_zero B l).symm.subset hq
      exact ⟨(s, 0), by simp, rfl⟩
  refine ⟨Kr, E, Φ, Ψ, χ, hR, fun c c' hne => disjoint_left.2 fun q hq hq' => hne (τ.injective
    (hband c' (τ c) q hq' (hstrip c hq))), fun c q hq => ?_, fun c q hq => ?_,
    fun c => ⟨(hvert c).1, (hvert c).2.1, (hvert c).2.2⟩, fun c => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
    exact hband c j q hq.2 (hcore j q hj) ▸ hj
  · rcases hother c q hq.2 (Or.inr hq.1) with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
      exact eq_of_mem_thinFamily P h hj ▸ hj
    · exact h
  · refine disjoint_left.2 fun q hq hqK => ?_
    obtain ⟨r, hr, rfl⟩ := hstrip c hq
    obtain ⟨r', hr', he⟩ := exists_shell_eq_posBand B (τ c) r
    exact B.isBandFamily_shell.notMem (τ c) r' (hr'.symm ▸ hr) (he.symm ▸ hqK)
  intro W Tw hW hWK hTwK hwit hchart h3 hdense φ hφ hpos p hp
  have hKclosed : IsClosed (⋃ c, Kr c) :=
    isClosed_iUnion_of_finite fun c => by
      rw [← (hR c).region.image_eq]
      exact ((isCompact_closedBall 0 1).image_of_continuousOn
        (hR c).region.inv_continuousOn).isClosed
  have hKavoid : ∀ q ∈ K, q ∉ ⋃ c, Kr c := fun q hq h => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 h
    obtain ⟨r, hr, rfl⟩ := hstrip c hc
    obtain ⟨r', hr', he⟩ := exists_shell_eq_posBand B (τ c) r
    exact B.isBandFamily_shell.notMem (τ c) r' (hr'.symm ▸ hr) (he.symm ▸ hq)
  have hTw : ∀ q ∈ Tw, q ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r) := by
    intro q hq h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact disjoint_left.1 hwit.1 (Or.inr hq) (Or.inl hi)
    · exact disjoint_left.1 hwit.1 (Or.inr hq) (Or.inr hi)
    · exact disjoint_left.1 (thinFamily_spec P).2 (hTwK hq) hi
  obtain ⟨μ, n, hμ, hφn⟩ := exists_eq_sum_thinDomain P hb hW hWK hTwK hwit hchart h3 hφ
    fun q hq => hpos q (hTw q hq) (hKavoid q (hTwK hq))
  have hn : n = 0 := htest n _ hdense fun l => by
    have hl : thinBottom B ν η l ∉ ⋃ c, Kr c := fun h => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 h
      have := hband c l _ hc (hcore l _ (hzeros l).2.1.1)
      exact hbot c (this ▸ hc)
    filter_upwards [hKclosed.isOpen_compl.mem_nhds hl] with y hy hyE
    exact hφn y hyE ▸ mul_nonneg hμ.le (hpos y hyE hy)
  simpa [hn, hμ.ne'] using hφn p hp

end FarFloer.Signs

end
