/-
The triangular region of a small translate at one crossing of a band.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandCrossing
import Canon.Lemmas.FloerAnalysis.HS.CrossingStrand
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# The small triangle at a crossing

A strand of a curve family `a` crosses the core `b` of a positive band at an angle `s₀`.  Let `c`
be the graph of a small flat function that increases through zero at an angle `θ` and has no
other zero on an interval of angles that holds `θ` and `s₀`.  Then the strand, the core and the
graph bound a triangular region with vertices the crossing, its translate and `(θ, 0)`.  The
other strands of `a` in it form a closed set, it lies in one chart and its sides have continuous
arguments with corner shifts `1`, `0` and `1`.

## Main results

* `FloerAnalysis.HS.IsTranslateRegion`: these properties.
* `FloerAnalysis.HS.exists_translateRegion`: the region.
-/

noncomputable section

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerAnalysis.HS

/-- A function that increases through a zero at `θ` and has no other zero on an interval has the
sign of `s - θ` there. -/
theorem mul_sub_pos_of_deriv_pos {h : ℝ → ℝ} (hc : Continuous h) {lo hi θ : ℝ}
    (hθ : θ ∈ Ioo lo hi) (h0 : h θ = 0) (hd : 0 < deriv h θ)
    (hne : ∀ s ∈ Ioo lo hi, s ≠ θ → h s ≠ 0) {s : ℝ} (hs : s ∈ Ioo lo hi) (hsθ : s ≠ θ) :
    0 < (s - θ) * h s := by
  have hdiff : DifferentiableAt ℝ h θ := differentiableAt_of_deriv_ne_zero hd.ne'
  have hev : ∀ᶠ u in 𝓝[≠] θ, 0 < (u - θ) * h u := by
    filter_upwards [(hdiff.hasDerivAt.tendsto_slope).eventually_const_lt hd,
      self_mem_nhdsWithin] with u hu hne'
    rw [slope_def_field, h0, sub_zero] at hu
    have := mul_pos hu (mul_self_pos.2 (sub_ne_zero.2 (show u ≠ θ from hne')))
    rwa [← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.2 (show u ≠ θ from hne')), mul_comm] at this
  rcases lt_or_gt_of_ne hsθ with hlt | hgt
  · obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE θ)).and (Ioo_mem_nhdsLT hlt)).exists
    have hu0 : h u < 0 := neg_of_mul_pos_right hu (by linarith [hu'.2])
    refine mul_pos_of_neg_of_neg (by linarith)
      (lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (hne s hs hsθ))
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo' hu'.1.le hc.continuousOn ⟨hu0, hpos⟩
    exact hne w ⟨hs.1.trans hw.1, by linarith [hw.2, hu'.2, hθ.2]⟩ (by linarith [hw.2, hu'.2]) hw0
  · obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE θ)).and (Ioo_mem_nhdsGT hgt)).exists
    have hu0 : 0 < h u := pos_of_mul_pos_right hu (by linarith [hu'.1])
    refine mul_pos (by linarith) (lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (hne s hs hsθ).symm)
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo' hu'.2.le hc.continuousOn ⟨hneg, hu0⟩
    exact hne w ⟨by linarith [hw.1, hu'.1, hθ.1], hw.2.trans hs.2⟩ (by linarith [hw.1, hu'.1]) hw0

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The properties of the triangular region of a small translate: a triangle with the short side
`E` on `α`, the other strands of `A` forming a closed set, in a chart `φ`, with continuous
arguments of the sides and corner shifts `1`, `0`, `1`. -/
structure IsTranslateRegion (A : Set S) (α β γ : Circle → S) (K E : Set S) (Φ : S → ℂ)
    (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) : Prop where
  /-- The conformal map. -/
  region : IsTriangleRegion K E (range β ∪ range γ) Φ Ψ
  /-- The short side is closed. -/
  isCompact_side : IsCompact E
  /-- It lies on the strand, inside the region. -/
  side_subset : E ⊆ range α ∩ K
  /-- The first vertex is on it. -/
  vertex_mem : Ψ (-I) ∈ E
  /-- The other strands in the region form a closed set. -/
  isClosed_rest : IsClosed ((A ∩ K) \ E)
  /-- The chart is holomorphic. -/
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  /-- The region lies in the chart. -/
  subset_source : K ⊆ φ.source
  /-- The sides and their arguments. -/
  directions : ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
    (∀ t ∈ Icc (-(π / 2)) (π / 2), α (σa t) = Ψ (exp (t * I))) ∧
    (∀ t ∈ Icc (π / 2) π, γ (σc t) = Ψ (exp (t * I))) ∧
    (∀ t ∈ Icc π (3 * π / 2), β (σb t) = Ψ (exp (t * I))) ∧
    ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
    ContinuousOn Lb (Icc π (3 * π / 2)) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2),
      turn (chartVelocity φ α (σa t)) = exp ((2 * La t : ℝ) * I)) ∧
    (∀ t ∈ Icc (π / 2) π, turn (chartVelocity φ γ (σc t)) = exp ((2 * Lc t : ℝ) * I)) ∧
    (∀ t ∈ Icc π (3 * π / 2), turn (chartVelocity φ β (σb t)) = exp ((2 * Lb t : ℝ) * I)) ∧
    Lb (3 * π / 2) - La (-(π / 2)) + π ∈ Ioo 0 π ∧ Lc π - Lb π ∈ Ioo 0 π ∧
    Lc (π / 2) - La (π / 2) + π ∈ Ioo 0 π

variable [PreconnectedSpace S]

/-- **The triangle at a crossing.**  For the strand `a k` through `G (s₀, 0)` there are a
neighbourhood `N` and a bound `τ` such that for every graph below `τ` with derivative below `τ`,
every common point of the graph and the strand in `N` is the second vertex of a region over
angles in `(lo, hi)` under the graph. -/
theorem exists_translateRegion {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d)
    {β : Circle → S}
    (hβ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ))
    (hβ : ∀ s : ℝ, β (Circle.exp s) = G (s, 0)) {u₀ : Circle} {s₀ : ℝ}
    (h₀ : a k u₀ = G (s₀, 0))
    (htr : (conj (velocity (a k) u₀) * velocity β (Circle.exp s₀)).im ≠ 0)
    {lo hi θ : ℝ} (hwidth : hi - lo ≤ 2 * π) (hθ : θ ∈ Ioo lo hi) (hs₀ : s₀ ∈ Ioo lo hi)
    (hne : s₀ ≠ θ) :
    ∃ N ∈ 𝓝 (G (s₀, 0)), ∃ τ > 0, ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → Periodic h (2 * π) →
      (∀ s, |h s| < τ) → (∀ s, |deriv h s| < τ) → h θ = 0 → 0 < deriv h θ →
      (∀ s ∈ Ioo lo hi, s ≠ θ → h s ≠ 0) →
      ∀ γ : Circle → S, (∀ s : ℝ, γ (Circle.exp s) = G (s, h s)) →
      ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
        K ⊆ G '' {p | p.1 ∈ Ioo lo hi ∧ |p.2| ≤ |h p.1| ∧ |p.2| < 1} ∧
        Ψ (-I) = G (s₀, 0) ∧ Ψ I = v ∧ Ψ (-1) = G (θ, 0) := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
  -- the interval inside the window
  set m := (lo + hi) / 2
  set half := (hi - lo) / 2
  have hm : ∀ {u : ℝ}, u ∈ Ioo lo hi ↔ |u - m| < half := fun {u} => by
    simp only [mem_Ioo, abs_lt, m, half]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]
  set δ := min (|s₀ - θ| / 2) ((half - |s₀ - m|) / 2)
  have hδ : 0 < δ := lt_min (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))
    (half_pos (sub_pos.2 (hm.1 hs₀)))
  obtain ⟨σ, ε, ⟨hε, hεδ⟩, r, ⟨hr, hr1⟩, Ls, hσ0, hσ, hσ', huniq, hrun⟩ :=
    exists_strand hG (ha.injective k) (ha.contMDiff k) hβ1 hβ h₀ htr hδ
  have hε1 : ε ≤ |s₀ - θ| / 2 := hεδ.trans (min_le_left _ _)
  have hε2 : ε ≤ (half - |s₀ - m|) / 2 := hεδ.trans (min_le_right _ _)
  obtain ⟨r', hr'r, hr'⟩ : ∃ r', r' + r' = r ∧ 0 < r' := ⟨r / 2, by ring, half_pos hr⟩
  have hJ : ∀ t ∈ Ioo (-r') r', t ∈ Ioo (-r) r := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set A := max |θ - m| (|s₀ - m| + ε)
  have hA : A < half := max_lt (hm.1 hθ) (by linarith [hm.1 hs₀])
  have hseg : ∀ t ∈ Ioo (-r') r', ∀ p ∈ Icc (0 : ℝ) 1, |θ + p * (σ t - θ) - m| ≤ A := by
    intro t ht p hp
    have h1 : |σ t - m| ≤ A := le_max_of_le_right (by
      linarith [abs_sub_le (σ t) s₀ m, (hσ t (hJ t ht)).1])
    have h2 : |θ - m| ≤ A := le_max_left _ _
    rw [show θ + p * (σ t - θ) - m = (1 - p) * (θ - m) + p * (σ t - m) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hp.2), abs_of_nonneg hp.1]
    nlinarith [hp.1, hp.2]
  set W : Set (ℝ × ℝ) := Ioo lo hi ×ˢ Ioo (-1) 1
  set B : Set (ℝ × ℝ) := Ioo (s₀ - ε) (s₀ + ε) ×ˢ Ioo (-r') r'
  have hBW : B ⊆ W := fun p hp => ⟨hm.2 (by
      have h1 : |p.1 - s₀| < ε := abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      linarith [abs_sub_le p.1 s₀ m, hm.1 hs₀]),
    by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hstrip : ∀ p ∈ W, |p.2| < 1 := fun p hp => abs_lt.2 hp.2
  have hinjW : InjOn G W := hG.injOn hstrip fun p hp q hq => by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have hBo : IsOpen (G '' B) :=
    hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => hstrip p (hBW hp)
  have hbox : ∀ p ∈ B, |p.1 - s₀| < ε ∧ |p.2| < r := fun p hp =>
    ⟨abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, (abs_lt.2 hp.2).trans_le (by linarith)⟩
  refine ⟨G '' B, hBo.mem_nhds ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, hr'⟩, rfl⟩,
    min r' (1 / (|Ls| + 1)), lt_min hr' (by positivity), ?_⟩
  rintro h hh hper hval hder hzero hslope hnz γ hγ v ⟨hva, hvc⟩ ⟨p₁, hp₁, rfl⟩
  have hval' : ∀ s, |h s| < r' := fun s => (hval s).trans_le (min_le_left _ _)
  -- the translate as a point of the strand and the graph
  obtain ⟨u, hu⟩ := hvc
  obtain ⟨s', rfl⟩ := Circle.exp_surjective u
  have hp₁2 : p₁.2 = h p₁.1 := eq_apply_of_band_eq hG hper (hstrip p₁ (hBW hp₁))
    ((hval' s').trans (by linarith)) (hu.symm.trans (hγ s'))
  have hp₁1 : p₁.1 = σ p₁.2 := huniq p₁ (hbox p₁ hp₁).1 (hbox p₁ hp₁).2 hva
  set s₁ := p₁.1
  have hside : ∀ t ∈ Ioo (-r') r', 0 < (s₁ - θ) * (σ t - θ) := by
    intro t ht
    have h1 := (hσ t (hJ t ht)).1
    have h2 := (hbox p₁ hp₁).1
    rw [abs_lt] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hε1
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [abs_of_pos (sub_pos.2 hgt)] at hε1
      exact mul_pos (by linarith) (by linarith)
  have hsign : ∀ t ∈ Ioo (-r') r', ∀ p ∈ Ioc (0 : ℝ) 1,
      0 < (s₁ - θ) * h (θ + p * (σ t - θ)) := by
    intro t ht p hp
    have hmem : θ + p * (σ t - θ) ∈ Ioo lo hi :=
      hm.2 ((hseg t ht p ⟨hp.1.le, hp.2⟩).trans_lt hA)
    have hd := hside t ht
    have hne' : σ t - θ ≠ 0 := fun e => by rw [e, mul_zero] at hd; exact lt_irrefl _ hd
    have hpos' := mul_sub_pos_of_deriv_pos hh.continuous hθ hzero hslope hnz hmem
      (by simpa using mul_ne_zero hp.1.ne' hne')
    rw [add_sub_cancel_left] at hpos'
    by_contra hneg
    nlinarith [mul_pos hd hpos', mul_nonneg (mul_nonneg hp.1.le (sq_nonneg (σ t - θ)))
      (neg_nonneg.2 (not_lt.1 hneg))]
  have hD : IsShapeData θ s₁ σ h (Ioo (-r') r') :=
    { convex := convex_Ioo _ _
      zero_mem := ⟨by linarith, hr'⟩
      top_mem := abs_lt.1 (hval' _)
      zero := hzero
      corner := by rw [← hp₁2]; exact hp₁1.symm
      diff_strand := fun t ht => (hσ t (hJ t ht)).2.1
      side := hside
      diff_graph := fun t _ p _ => (hh.differentiable one_ne_zero) _
      pos := hsign
      height_mem := fun t _ p _ => abs_lt.1 (hval' _)
      flat := fun t ht => by
        rw [abs_mul]
        calc |deriv h (σ t)| * |deriv σ t| ≤ 1 / (|Ls| + 1) * |Ls| :=
              mul_le_mul ((hder _).le.trans (min_le_right _ _))
                ((hσ t (hJ t ht)).2.2.1.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
          _ < 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
            linarith }
  have hwedge : ∀ p ∈ wedge θ s₁ σ h, |p.1 - m| ≤ A ∧ p.2 ∈ Ioo (-r') r' ∧ |p.2| ≤ |h p.1| :=
    fun p hp => by
      obtain ⟨t, ht, p', hp', e, hp2, hle⟩ := hD.exists_of_mem_wedge hp
      exact ⟨e ▸ hseg t ht p' hp', hp2, hle⟩
  have hsubW : wedge θ s₁ σ h ⊆ W := fun p hp =>
    ⟨hm.2 ((hwedge p hp).1.trans_lt hA), by linarith [(hwedge p hp).2.1.1],
      by linarith [(hwedge p hp).2.1.2]⟩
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
            ((hval' s).trans (by linarith)) (hw.symm.trans (hγ s)))
  -- the short side
  set E : Set S := Ψ '' (closedBall 0 1 ∩ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re})
  have hEpos : ∀ q ∈ E, ∃ p ∈ wedge θ s₁ σ h, G p = q ∧ p.2 ∈ Ioo (-r') r' ∧ p.1 = σ p.2 := by
    rintro _ ⟨z, ⟨hz, hz1, hre⟩, rfl⟩
    exact ⟨pos z, hmaps hz, (hΨ z hz).symm, hright z hz1 hre⟩
  have hEA : E ⊆ range (a k) ∩ V := fun q hq => by
    obtain ⟨p, -, rfl, ht, e⟩ := hEpos q hq
    obtain ⟨he, -, -, hmem⟩ := hσ _ (hJ _ ht)
    rw [← e] at he hmem
    exact ⟨hmem, p, ⟨⟨by linarith [(abs_lt.1 he).1], by linarith [(abs_lt.1 he).2]⟩, ht⟩, rfl⟩
  -- a chart and the directions
  obtain ⟨A₂, hA₂, hA₂'⟩ : ∃ A₂, A < A₂ ∧ A₂ < half := exists_between hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hKW : Icc (m - A₂) (m + A₂) ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4) ⊆ W := fun p hp =>
    ⟨hm.2 (by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2]), by linarith [hp.2.1],
      by linarith [hp.2.2]⟩
  obtain ⟨φ, hφ, hsrc⟩ := Isotopy.exists_chart_of_injOn (G := G)
    (K := Icc (m - A₂) (m + A₂) ×ˢ Icc (-(3 / 4)) (3 / 4)) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(m, 0), by rw [interior_prod_eq, interior_Icc, interior_Icc]; constructor <;> constructor <;>
      linarith⟩
    hG.contMDiff.continuous.continuousOn (hinjW.mono hKW)
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  set P : Set (ℝ × ℝ) := Icc (m - A) (m + A) ×ˢ Icc (-r') r'
  have hPO : P ⊆ Ioo (m - A₂) (m + A₂) ×ˢ Ioo (-(3 / 4)) (3 / 4) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsubP : wedge θ s₁ σ h ⊆ P := fun p hp => by
    obtain ⟨h1, h2, -⟩ := hwedge p hp
    rw [abs_le] at h1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, Ioo_subset_Icc_self h2⟩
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
  refine ⟨G '' wedge θ s₁ σ h, E, Φ, Ψ, φ,
    ⟨{ hR with side_right := fun q hq hqE => hR.side_right q hq (hEA hqE) }, ?_,
      fun q hq => ?_, ?_, ?_, hφ, ?_, hdir⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall (0 : ℂ) 1).inter_right
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)))).image_of_continuousOn
      (hR.inv_continuousOn.mono inter_subset_left)
  · obtain ⟨p, hp, rfl, -⟩ := hEpos q hq
    exact ⟨(hEA hq).1, mem_image_of_mem G hp⟩
  · exact mem_image_of_mem Ψ ⟨by simp, by simp, by simp⟩
  · have hclosed : IsClosed (circleSet a) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed
    have hVo : IsOpen (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j)) :=
      hBo.sdiff ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (ha.continuous j)).isClosed)
    have hK : IsClosed (G '' wedge θ s₁ σ h) := (hR.image_eq ▸
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.inv_continuousOn).isClosed
    rw [show (circleSet a ∩ G '' wedge θ s₁ σ h) \ E =
      (circleSet a ∩ G '' wedge θ s₁ σ h) ∩ (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j))ᶜ from ?_]
    · exact (hclosed.inter hK).inter hVo.isClosed_compl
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
    exact ⟨p, ⟨(hsubW hp).1, (hwedge p hp).2.2, hstrip p (hsubW hp)⟩, rfl⟩
  · rw [hΨ _ (by simp), hx, hσ0]
  · rw [hΨ _ (by simp), hv, ← hp₁2]
  · rw [hΨ _ (by simp), hy]

end FloerAnalysis.HS
