/-
Lemmas only: the small triangle at a crossing for a zero in a given interval.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandDirections
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion

/-!
# The small triangle at a crossing for a moving zero

The thin circles of a slide meet the circles before it at zeros that move with the parameters,
while the neighbourhood of a crossing in which a translate is looked for is chosen before them.
So the strand, the core and the graph of a small flat function bound a triangle for every zero
in a given interval away from the crossing, with one neighbourhood and one bound.

## Main results

* `FarFloer.Signs.exists_movingRegion`: the region.
* `FarFloer.Signs.isTranslateRegion_of_graphs`: it serves any circles along the same graphs.
-/

noncomputable section

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real ComplexConjugate

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Circles along one graph over an open set of angles have the same directions there. -/
theorem exists_turn_eq_of_graph {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {c c' : Circle → S} {w : ℝ → ℝ}
    (hw : Differentiable ℝ w) (hper : Periodic w (2 * π))
    (hc : ∀ s, c (Circle.exp s) = G (s, w s))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) (hinj : Injective c')
    (hv : ∀ σ, velocity c' σ ≠ 0) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {I : Set ℝ} (hI : IsOpen I)
    (hmem : ∀ s ∈ I, G (s, w s) ∈ range c') (hsmall : ∀ s, |w s| < 1) {u : Circle} {p : ℝ × ℝ}
    (hp : p.1 ∈ I) (hp1 : |p.2| < 1) (hu : c u = G p) (hsrc : G p ∈ φ.source) :
    ∃ u', c' u' = c u ∧ turn (chartVelocity φ c' u') = turn (chartVelocity φ c u) := by
  obtain ⟨s', rfl⟩ := Circle.exp_surjective u
  obtain ⟨h2, m, hm⟩ := hG.injective p (s', w s') hp1 (hsmall _) (hu.symm.trans (hc s'))
  have he : Circle.exp s' = Circle.exp p.1 := Circle.exp_eq_exp.2 ⟨-m, by push_cast; linarith⟩
  have hpw : p = (p.1, w p.1) := Prod.ext rfl (h2.trans (by
    rw [show p.1 = s' + m * (2 * π) by linarith [hm]]; exact (hper.int_mul m s').symm))
  rw [he]
  rw [hpw] at hsrc
  obtain ⟨σ, hσ⟩ := hmem _ hp
  refine ⟨σ, hσ.trans (hc _).symm, ?_⟩
  rw [hG.turn_chartVelocity_of_graph_mem hpos hc' hinj hv hφ (hsmall _) hσ hsrc
    (Filter.mem_of_superset (hI.mem_nhds hp) hmem) (hw _).hasDerivAt]
  refine congrArg turn (Eq.symm ?_)
  have hd : DifferentiableAt ℝ (fun q => φ (G q)) (p.1, w p.1) :=
    (((contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas
      (mem_maximalAtlas_real hφ) hsrc).of_le (by simp)).comp _
        (hG.contMDiff.of_le (by simp) _))).differentiableAt one_ne_zero))
  have h1 : HasDerivAt (fun t : ℝ => (p.1 + t, w (p.1 + t))) ((1 : ℝ), deriv w p.1) 0 := by
    have hd0 : HasDerivAt (fun t : ℝ => p.1 + t) 1 0 := (hasDerivAt_id 0).const_add p.1
    have hw0 : HasDerivAt w (deriv w p.1) (p.1 + 0) := by simpa using (hw p.1).hasDerivAt
    simpa using hd0.prodMk (hw0.comp (0 : ℝ) hd0)
  refine (((?_ : HasFDerivAt (fun q => φ (G q)) (fderiv ℝ (fun q => φ (G q)) (p.1, w p.1))
    (p.1 + 0, w (p.1 + 0))).comp_hasDerivAt (0 : ℝ) h1).congr_of_eventuallyEq ?_).deriv
  · simpa using hd.hasFDerivAt
  · exact Eventually.of_forall fun t => by simp [← Circle.exp_add, hc]

/-- **A region serves any circles along the same graphs.** -/
theorem isTranslateRegion_of_graphs {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {A : Set S} {α β γ β' γ' : Circle → S} {K E : Set S}
    {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (hR : IsTranslateRegion A α β γ K E Φ Ψ φ) {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hper : Periodic h (2 * π)) (hsmall : ∀ s, |h s| < 1)
    (hβ : ∀ s, β (Circle.exp s) = G (s, 0)) (hγ : ∀ s, γ (Circle.exp s) = G (s, h s))
    {I : Set ℝ} (hI : IsOpen I) (hK : K ⊆ G '' {p | p.1 ∈ I ∧ |p.2| < 1})
    (hβ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β' (Circle.exp θ)) (hβinj : Injective β')
    (hβv : ∀ σ, velocity β' σ ≠ 0)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ' (Circle.exp θ)) (hγinj : Injective γ')
    (hγv : ∀ σ, velocity γ' σ ≠ 0)
    (hmemβ : ∀ s ∈ I, G (s, 0) ∈ range β') (hmemγ : ∀ s ∈ I, G (s, h s) ∈ range γ')
    (hside : ∀ q ∈ K, q ∈ range β' ∪ range γ' → q ∈ range β ∪ range γ) :
    IsTranslateRegion A α β' γ' K E Φ Ψ φ := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hR.directions
  have hmapK : ∀ t : ℝ, Ψ (exp (t * Complex.I)) ∈ K := fun t =>
    hR.region.inv_mapsTo (mem_closedBall_zero_iff.2 (by simp [Complex.norm_exp_ofReal_mul_I]))
  have key : ∀ {c c' : Circle → S} {w : ℝ → ℝ}, Differentiable ℝ w → Periodic w (2 * π) →
      (∀ s, |w s| < 1) → (∀ s, c (Circle.exp s) = G (s, w s)) →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun θ : ℝ => c' (Circle.exp θ)) → Injective c' →
      (∀ σ, velocity c' σ ≠ 0) → (∀ s ∈ I, G (s, w s) ∈ range c') → ∀ u, c u ∈ K →
      ∃ u', c' u' = c u ∧ turn (chartVelocity φ c' u') = turn (chartVelocity φ c u) := by
    intro c c' w hw hwp hws hc hc' hinj hv hmem u hu
    obtain ⟨p, ⟨hp, hp1⟩, hpu⟩ := hK hu
    exact exists_turn_eq_of_graph hG hpos hw hwp hc hc' hinj hv hR.mem_maximalAtlas hI hmem hws hp
      hp1 hpu.symm (hpu ▸ hR.subset_source hu)
  have hb : ∀ t : ℝ, ∃ u', t ∈ Icc π (3 * π / 2) → β' u' = Ψ (exp (t * Complex.I)) ∧
      turn (chartVelocity φ β' u') = exp ((2 * Lb t : ℝ) * Complex.I) := fun t => by
    by_cases ht : t ∈ Icc π (3 * π / 2)
    · obtain ⟨u', h1, h2⟩ := key (differentiable_const 0) (fun _ => rfl) (by simp) hβ hβ' hβinj hβv
        hmemβ _ (k3 t ht ▸ hmapK t)
      exact ⟨u', fun _ => ⟨h1.trans (k3 t ht), h2.trans (k9 t ht)⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  have hc : ∀ t : ℝ, ∃ u', t ∈ Icc (π / 2) π → γ' u' = Ψ (exp (t * Complex.I)) ∧
      turn (chartVelocity φ γ' u') = exp ((2 * Lc t : ℝ) * Complex.I) := fun t => by
    by_cases ht : t ∈ Icc (π / 2) π
    · obtain ⟨u', h1, h2⟩ := key hh hper hsmall hγ hγ' hγinj hγv hmemγ _ (k2 t ht ▸ hmapK t)
      exact ⟨u', fun _ => ⟨h1.trans (k2 t ht), h2.trans (k8 t ht)⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  choose σb' hσb using hb
  choose σc' hσc using hc
  exact { hR with
    region := { hR.region with
      side_left := fun q hq hqB => hR.region.side_left q hq (hside q hq hqB) }
    directions := ⟨σa, σb', σc', La, Lb, Lc, k1, fun t ht => (hσc t ht).1,
      fun t ht => (hσb t ht).1, k4, k5, k6, k7, fun t ht => (hσc t ht).2,
      fun t ht => (hσb t ht).2, k10⟩ }

/-- A point of a wedge is between the core and the graph. -/
theorem exists_of_mem_wedge_uIcc {θ s₁ : ℝ} {σ h : ℝ → ℝ} {J : Set ℝ}
    (hD : IsShapeData θ s₁ σ h J) {p : ℝ × ℝ} (hp : p ∈ wedge θ s₁ σ h) :
    ∃ t ∈ J, ∃ q ∈ Icc (0 : ℝ) 1, p.1 = θ + q * (σ t - θ) ∧ p.2 ∈ J ∧
      p.2 ∈ uIcc 0 (h p.1) := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hx : triangleCoord z ∈ shapeDomain := triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
  obtain ⟨-, hτ, hq, hB, ht⟩ := hD.shapeCoord_mem hx
  refine ⟨_, hτ, _, hq, rfl, ht, ?_⟩
  rw [← segment_eq_uIcc]
  refine ⟨_, _, sub_nonneg.2 hB.2, hB.1, sub_add_cancel 1 _, ?_⟩
  simp [shapeCoord]

variable [PreconnectedSpace S]

/-- **The triangle at a crossing, uniformly in the zero.**  For the strand `a k` through
`G (s₀, 0)` and an interval of zeros away from `[s₀ - ρ, s₀ + ρ]` there are a neighbourhood `N`
and a bound `τ`: a graph below `τ` with derivative below `τ` which rises at a zero `θ` of the
interval and has no other zero up to `[s₀ - ρ, s₀ + ρ]` bounds a region with the strand and the
core at each common point with the strand in `N`. -/
theorem exists_movingRegion {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d)
    {β : Circle → S}
    (hβ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ))
    (hβ : ∀ s : ℝ, β (Circle.exp s) = G (s, 0)) {u₀ : Circle} {s₀ : ℝ}
    (h₀ : a k u₀ = G (s₀, 0))
    (htr : (conj (velocity (a k) u₀) * velocity β (Circle.exp s₀)).im ≠ 0)
    {lo hi θ₁ θ₂ ρ : ℝ} (hwidth : hi - lo ≤ 2 * π) (hlo : lo < θ₁) (hhi : θ₂ < hi) (hρ : 0 < ρ)
    (hnear : Icc (s₀ - ρ) (s₀ + ρ) ⊆ Ioo lo hi)
    (haway : Disjoint (Icc (s₀ - ρ) (s₀ + ρ)) (Icc θ₁ θ₂)) :
    ∃ N ∈ 𝓝 (G (s₀, 0)), ∃ τ > 0, ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → Periodic h (2 * π) →
      (∀ s, |h s| < τ) → (∀ s, |deriv h s| < τ) →
      ∀ θ ∈ Icc θ₁ θ₂, h θ = 0 → 0 < deriv h θ →
      (∀ s' ∈ Icc (s₀ - ρ) (s₀ + ρ), ∀ s ∈ uIcc θ s', s ≠ θ → 0 < (s - θ) * h s) →
      ∀ γ : Circle → S, (∀ s : ℝ, γ (Circle.exp s) = G (s, h s)) →
      ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
        K ⊆ G '' {p | (∃ s' ∈ Icc (s₀ - ρ) (s₀ + ρ), p.1 ∈ uIcc θ s') ∧ p.2 ∈ uIcc 0 (h p.1) ∧
          |p.2| < 1} ∧
        Ψ (-I) = G (s₀, 0) ∧ Ψ I = v ∧ Ψ (-1) = G (θ, 0) := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
  obtain ⟨σ, ε, ⟨hε, hερ⟩, r, ⟨hr, hr1⟩, Ls, hσ0, hσ, hσ', huniq, hrun⟩ :=
    exists_strand hG (ha.injective k) (ha.contMDiff k) hβ1 hβ h₀ htr hρ
  set J := Ioo (-(r / 2)) (r / 2) with hJdef
  have hJ : ∀ t ∈ J, t ∈ Ioo (-r) r := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hσI : ∀ t ∈ J, σ t ∈ Icc (s₀ - ρ) (s₀ + ρ) := fun t ht => by
    have := abs_lt.1 (hσ t (hJ t ht)).1
    constructor <;> linarith [this.1, this.2]
  -- the hull of the zeros and the strand, and the box of the strand
  set L := min θ₁ (s₀ - ρ)
  set U := max θ₂ (s₀ + ρ)
  have hs : s₀ - ρ ∈ Ioo lo hi ∧ s₀ + ρ ∈ Ioo lo hi :=
    ⟨hnear ⟨le_rfl, by linarith⟩, hnear ⟨by linarith, le_rfl⟩⟩
  obtain ⟨L₂, hL₂, hL⟩ := exists_between (show lo < L from lt_min hlo hs.1.1)
  obtain ⟨U₂, hU, hU₂⟩ := exists_between (show U < hi from max_lt hhi hs.2.2)
  set W : Set (ℝ × ℝ) := Ioo lo hi ×ˢ Ioo (-1) 1
  have hstrip : ∀ p ∈ W, |p.2| < 1 := fun p hp => abs_lt.2 hp.2
  have hinjW : InjOn G W := hG.injOn hstrip fun p hp q hq => by
    rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  set B : Set (ℝ × ℝ) := Ioo (s₀ - ε) (s₀ + ε) ×ˢ J
  have hBW : B ⊆ W := fun p hp => ⟨hnear ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hBo : IsOpen (G '' B) :=
    hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => hstrip p (hBW hp)
  have hbox : ∀ p ∈ B, |p.1 - s₀| < ε ∧ |p.2| < r := fun p hp =>
    ⟨abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, abs_lt.2 (hJ _ hp.2)⟩
  refine ⟨G '' B, hBo.mem_nhds ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      rfl⟩, min (r / 2) (1 / (|Ls| + 1)), lt_min (half_pos hr) (by positivity), ?_⟩
  rintro h hh hper hval hder θ hθ hzero hslope hsgn γ hγ v ⟨hva, hvc⟩ ⟨p₁, hp₁, rfl⟩
  have hvalJ : ∀ s, h s ∈ J := fun s => abs_lt.1 ((hval s).trans_le (min_le_left _ _))
  -- the translate as a point of the strand and the graph
  obtain ⟨u, hu⟩ := hvc
  obtain ⟨s', rfl⟩ := Circle.exp_surjective u
  have hp₁2 : p₁.2 = h p₁.1 := eq_apply_of_band_eq hG hper (hstrip p₁ (hBW hp₁))
    ((abs_lt.2 (hJ _ (hvalJ s'))).trans_le hr1) (hu.symm.trans (hγ s'))
  have hp₁1 : p₁.1 = σ p₁.2 := huniq p₁ (hbox p₁ hp₁).1 (hbox p₁ hp₁).2 hva
  set s₁ := p₁.1
  have hs₁ : s₁ ∈ Icc (s₀ - ρ) (s₀ + ρ) := hp₁1 ▸ hσI _ hp₁.2
  have hside : ∀ t ∈ J, 0 < (s₁ - θ) * (σ t - θ) := fun t ht => by
    rcases lt_or_ge θ (s₀ - ρ) with hlt | hge
    · exact mul_pos (by linarith [hs₁.1]) (by linarith [(hσI t ht).1])
    · have hgt : s₀ + ρ < θ :=
        not_le.1 fun hle => disjoint_left.1 haway ⟨hge, hle⟩ hθ
      exact mul_pos_of_neg_of_neg (by linarith [hs₁.2]) (by linarith [(hσI t ht).2])
  have hseg : ∀ t, ∀ p ∈ Icc (0 : ℝ) 1, θ + p * (σ t - θ) ∈ uIcc θ (σ t) := fun t p hp => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - p, p, sub_nonneg.2 hp.2, hp.1, by ring, by simp only [smul_eq_mul]; ring⟩
  have hD : IsShapeData θ s₁ σ h J :=
    { convex := convex_Ioo _ _
      zero_mem := ⟨by linarith, half_pos hr⟩
      top_mem := hvalJ _
      zero := hzero
      corner := by rw [← hp₁2]; exact hp₁1.symm
      diff_strand := fun t ht => (hσ t (hJ t ht)).2.1
      side := hside
      diff_graph := fun t _ p _ => (hh.differentiable one_ne_zero) _
      pos := fun t ht p hp => by
        have hd := hside t ht
        have hne : p * (σ t - θ) ≠ 0 :=
          mul_ne_zero hp.1.ne' fun e => hd.ne' (by rw [e, mul_zero])
        have hs := hsgn (σ t) (hσI t ht) _ (hseg t p ⟨hp.1.le, hp.2⟩) (by simpa using hne)
        rw [add_sub_cancel_left] at hs
        by_contra hneg
        nlinarith [mul_pos hd hs, mul_nonneg (mul_nonneg hp.1.le (sq_nonneg (σ t - θ)))
          (neg_nonneg.2 (not_lt.1 hneg))]
      height_mem := fun t _ p _ => hvalJ _
      flat := fun t ht => by
        rw [abs_mul]
        calc |deriv h (σ t)| * |deriv σ t| ≤ 1 / (|Ls| + 1) * |Ls| :=
              mul_le_mul ((hder _).le.trans (min_le_right _ _))
                ((hσ t (hJ t ht)).2.2.1.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
          _ < 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
            linarith }
  have hwedge : ∀ p ∈ wedge θ s₁ σ h, (∃ s' ∈ Icc (s₀ - ρ) (s₀ + ρ), p.1 ∈ uIcc θ s') ∧
      p.1 ∈ Icc L U ∧ p.2 ∈ J ∧ p.2 ∈ uIcc 0 (h p.1) := fun p hp => by
    obtain ⟨t, ht, q, hq, e, hp2, hle⟩ := exists_of_mem_wedge_uIcc hD hp
    have hm : p.1 ∈ uIcc θ (σ t) := e ▸ hseg t q hq
    exact ⟨⟨σ t, hσI t ht, hm⟩, uIcc_subset_Icc
      ⟨(min_le_left _ _).trans hθ.1, hθ.2.trans (le_max_left _ _)⟩
      ⟨(min_le_right _ _).trans (hσI t ht).1, (hσI t ht).2.trans (le_max_right _ _)⟩ hm, hp2, hle⟩
  have hsubW : wedge θ s₁ σ h ⊆ W := fun p hp => by
    obtain ⟨-, h1, h2, -⟩ := hwedge p hp
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  set V := G '' B
  obtain ⟨Φ, Ψ, pos, hR, hc, hmaps, hΨ, hx, hv, hy, hright, hupper, hlower⟩ :=
    exists_wedgeRegion (isOpen_Ioo.prod isOpen_Ioo) ((hG.contMDiff.of_le (by simp)).contMDiffOn)
      hinjW (fun p hp => hG.bandArea_pos hpos (hstrip p hp)) hD hsubW
      (A := range (a k) ∩ V) (B := range β ∪ range γ)
      (fun p hp hpA => by
        obtain ⟨q, hq, hqp⟩ := hpA.2
        obtain rfl := hinjW (hBW hq) (hsubW hp) hqp
        exact huniq q (hbox q hq).1 (hbox q hq).2 hpA.1)
      fun p hp hpB => by
        rcases hpB with ⟨w, hw⟩ | ⟨w, hw⟩ <;> obtain ⟨s, rfl⟩ := Circle.exp_surjective w
        · exact Or.inl (hG.injective p (s, 0) (hstrip p (hsubW hp)) (by simp)
            (hw.symm.trans (hβ s))).1
        · exact Or.inr (eq_apply_of_band_eq hG hper (hstrip p (hsubW hp))
            ((abs_lt.2 (hJ _ (hvalJ s))).trans_le hr1) (hw.symm.trans (hγ s)))
  -- the short side
  set E : Set S := Ψ '' (closedBall 0 1 ∩ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re})
  have hEA : E ⊆ range (a k) ∩ V := by
    rintro _ ⟨z, ⟨hz, hz1, hre⟩, rfl⟩
    obtain ⟨ht, e⟩ := hright z hz1 hre
    obtain ⟨he, -, -, hmem⟩ := hσ _ (hJ _ ht)
    rw [← e] at he hmem
    rw [hΨ z hz]
    exact ⟨hmem, pos z, ⟨⟨by linarith [(abs_lt.1 he).1], by linarith [(abs_lt.1 he).2]⟩, ht⟩, rfl⟩
  -- a chart and the directions
  have hKW : Icc L₂ U₂ ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4) ⊆ W := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hLU : L ≤ U := (min_le_right _ _).trans ((by linarith : s₀ - ρ ≤ s₀ + ρ).trans
    (le_max_right _ _))
  obtain ⟨φ, hφ, hsrc⟩ := Isotopy.exists_chart_of_injOn (G := G)
    (K := Icc L₂ U₂ ×ˢ Icc (-(3 / 4)) (3 / 4)) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(L, 0), by rw [interior_prod_eq, interior_Icc, interior_Icc]; constructor <;> constructor <;>
      linarith⟩
    hG.contMDiff.continuous.continuousOn (hinjW.mono hKW)
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  set P : Set (ℝ × ℝ) := Icc L U ×ˢ Icc (-(r / 2)) (r / 2)
  have hPO : P ⊆ Ioo L₂ U₂ ×ˢ Ioo (-(3 / 4)) (3 / 4) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsubP : wedge θ s₁ σ h ⊆ P := fun p hp =>
    ⟨(hwedge p hp).2.1, Ioo_subset_Icc_self (hwedge p hp).2.2.1⟩
  have hdir := exists_wedgeDirections hφ (isOpen_Ioo.prod isOpen_Ioo) hPO
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    ((hG.contMDiff.of_le (by simp)).contMDiffOn) (mapsTo_iff_image_subset.2 hsrc)
    (fun p hp => hG.bandArea_pos hpos (abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩))
    hD hsubP hc hmaps hΨ hv hy hright hupper hlower (hσ'.mono hJ)
    hh.continuous_deriv_one.continuousOn hslope (α := a k) (β := β) (γ := γ)
    (fun p _ hp e => by
      obtain ⟨u, hu⟩ := (hσ _ (hJ _ hp)).2.2.2
      obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := hrun _ (hJ _ hp) u hu
      have ep : ((σ p.2, p.2) : ℝ × ℝ) = p := Prod.ext e.symm rfl
      exact ⟨u, by rw [← ep]; exact hu, q, μ, hμ, by simpa using hq, hq0.trans ep, hev⟩)
    (fun p _ hp => by
      have := runsAlong_of_graph (G := G) (c := β) (s := p.1) (w := fun _ => 0)
        (Eventually.of_forall hβ) (hasDerivAt_const _ _)
      rwa [show (p.1, (0 : ℝ)) = p from Prod.ext rfl hp.symm] at this)
    fun p _ hp => by
      have := runsAlong_of_graph (G := G) (c := γ) (Eventually.of_forall hγ)
        ((hh.differentiable one_ne_zero) p.1).hasDerivAt
      rwa [show (p.1, h p.1) = p from Prod.ext rfl hp.symm] at this
  have hcK : IsClosed (G '' wedge θ s₁ σ h) := (hR.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.inv_continuousOn).isClosed
  refine ⟨G '' wedge θ s₁ σ h, E, Φ, Ψ, φ,
    ⟨{ hR with side_right := fun q hq hqE => hR.side_right q hq (hEA hqE) }, ?_, ?_,
      mem_image_of_mem Ψ ⟨by simp, by simp, by simp⟩, ?_, hφ, ?_, hdir⟩, ?_, ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall (0 : ℂ) 1).inter_right
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)))).image_of_continuousOn
      (hR.inv_continuousOn.mono inter_subset_left)
  · intro q hq
    refine ⟨(hEA hq).1, ?_⟩
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hq
    exact hΨ z hz ▸ mem_image_of_mem G (hmaps hz)
  · -- the strands off the short side
    have hVo : IsOpen (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j)) :=
      hBo.sdiff ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (ha.continuous j)).isClosed)
    rw [show (circleSet a ∩ G '' wedge θ s₁ σ h) \ E =
      (circleSet a ∩ G '' wedge θ s₁ σ h) ∩ (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j))ᶜ from ?_]
    · exact ((isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed).inter
        hcK).inter hVo.isClosed_compl
    ext q
    refine ⟨fun ⟨hq, hqE⟩ => ⟨hq, fun ⟨hqV, hqo⟩ => hqE ?_⟩, fun ⟨hq, hqV⟩ => ⟨hq, fun hqE => ?_⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
      obtain rfl : j = k := by
        by_contra hjk
        exact hqo (mem_biUnion (show j ∈ ({k}ᶜ : Set (Fin d)) from hjk) hj)
      obtain ⟨h1, h2⟩ := hR.side_right q hq.2 ⟨hj, hqV⟩
      exact ⟨Φ q, ⟨hR.mapsTo hq.2, h1, h2⟩, hR.left_inv q hq.2⟩
    · refine hqV ⟨(hEA hqE).2, fun hqo => ?_⟩
      obtain ⟨j, hjk, hj⟩ := mem_iUnion₂.1 hqo
      exact disjoint_left.1 (ha.disjoint (show j ≠ k from hjk)) hj (hEA hqE).1
  · rintro _ ⟨p, hp, rfl⟩
    exact hsrc ⟨p, hPO (hsubP hp), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨(hwedge p hp).1, (hwedge p hp).2.2.2, hstrip p (hsubW hp)⟩, rfl⟩
  · rw [hΨ _ (by simp), hx, hσ0]
  · rw [hΨ _ (by simp), hv, ← hp₁2]
  · rw [hΨ _ (by simp), hy]

end FarFloer.Signs

end
