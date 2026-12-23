/-
Equicontinuity of curves over the strip, through branch points and east infinity.
-/
import Canon.Lemmas.Analysis.ShortArcPropagation
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Fill
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Sheets

/-!
# Equicontinuity of curves over the strip

For curves with bounded multiplicities, among the arcs of the strip about a point there is one over
which all sheets are short.  Such an arc, with the edge of the strip it ends on, bounds a part of
the source that is trapped near the ends of the arc, as the region of the basepoint is not covered.
So the surface projection is small on every connected part of the interior over a small disc, up to
the edges and at east infinity alike, with no regard to branching, and bubbles cannot form.

## Main results

* `BorderedFloer.Strips.exists_near_centres`: the sheets over an arc stay near `g` centres.
* `BorderedFloer.Strips.dist_le_of_arc`: what a short arc bounds is small.
* `BorderedFloer.Strips.exists_image_small_of_energy`: small energy, small image.
* `BorderedFloer.Strips.exists_equicontinuity_radius`: equicontinuity.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Real
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {e : H.Surface → G}

/-- The curves of a diagram have empty interior. -/
theorem interior_curves_eq_empty (H : AnalyticBorderedDiagram Z) :
    interior (H.alphaSet ∪ H.betaSet) = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha => ?_
  have himg : IsOpen (chartAt ℂ a '' (interior (H.alphaSet ∪ H.betaSet) ∩ (chartAt ℂ a).source)) :=
    (chartAt ℂ a).isOpen_image_of_subset_source
      (isOpen_interior.inter (chartAt ℂ a).open_source) inter_subset_right
  exact (himg.measure_pos volume ⟨_, a, ⟨ha, mem_chart_source ℂ a⟩, rfl⟩).ne'
    (measure_mono_null (image_mono (inter_subset_inter_left _ interior_subset))
      (CurveArea.isChartNull_curves H a))

/-- Among the radii in `(e^{-l} R, R)` off finitely many there is one over which a density has
length at most `η` on every interval of at most two periods, if its square integral on the part of
the disc of radius `R` in the strip is at most `(l - 1) η² / 8π`. -/
theorem exists_small_radius {η l : ℝ} (hη : 0 < η) (hl : 1 ≤ l) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hρE : ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} ∩ Metric.ball c R, ρ z ^ 2 ≤
      ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π)))
    {F : Set ℝ} (hF : F.Finite) :
    ∃ s ∈ Ioo (Real.exp (-l) * R) R \ F, ∀ a b, -π ≤ a → b ≤ 3 * π → ∫⁻ t in Ioo a b,
      {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}.indicator ρ (circleMap c s t) * ENNReal.ofReal s ≤
        ENNReal.ofReal η := by
  set E : ℝ := (l - 1) * η ^ 2 / (8 * π) with hEdef
  have hE : 0 ≤ E := div_nonneg (mul_nonneg (by linarith) (sq_nonneg η)) (by positivity)
  have hl0 : 0 < l := by linarith
  set S₀ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}
  have hS₀ : MeasurableSet S₀ := (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
  obtain ⟨s, hs, hL⟩ := Analysis.ShortArc.exists_radius_sq_mul_log_le (hρ.indicator hS₀) c
    (r := Real.exp (-l) * R) (R := R) (by positivity)
    (mul_lt_of_lt_one_left hR (Real.exp_lt_one_iff.2 (by linarith))) hF
  refine ⟨s, hs, fun a b ha hb => ?_⟩
  have hlog : Real.log (R / (Real.exp (-l) * R)) = l := by
    rw [div_mul_cancel_right₀ hR.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  have hint : ∫⁻ z in Metric.ball c R, S₀.indicator ρ z ^ 2 ≤ ENNReal.ofReal E := by
    refine le_trans (le_of_eq ?_) hρE
    rw [← setLIntegral_indicator hS₀]
    congr 1 with z
    by_cases hz : z ∈ S₀ <;> simp [hz]
  set L := ∫⁻ t in Ioo (-π) π, S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s
  have hhalf : L ≤ ENNReal.ofReal (η / 2) := by
    by_contra! hlt
    rw [hlog] at hL
    have h1 : ENNReal.ofReal ((η / 2) ^ 2 * l) ≤ ENNReal.ofReal (2 * π * E) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (half_pos hη).le,
        ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left' hlt.le 2) zero_le).trans
        (hL.trans (mul_le_mul_of_nonneg_left hint zero_le))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : (η / 2) ^ 2 * l = 2 * π * E + η ^ 2 / 4 := by
      rw [hEdef]
      field_simp
      ring
    nlinarith [pow_pos hη 2]
  refine (Analysis.ShortArc.setLIntegral_Ioo_le_of_periodic (fun t => ?_) ha hb).trans ?_
  · rw [periodic_circleMap c s t]
  · refine (mul_le_mul_of_nonneg_left hhalf zero_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ η two_ne_zero]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- **The sheets over an arc stay near `g` centres**, at most the length of the arc away. -/
theorem exists_near_centres (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {B : Set ℂ} {ρ : ℂ → ℝ≥0∞}
    (hsheet : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B → ∃ r > 0, ∃ τ : Fin H.genus → ℂ → X,
      (∀ j, ∀ z ∈ Metric.ball w r, τ j z ∈ (𝓡∂ 2).interior X ∧ v (τ j z) = z ∧
        DifferentiableAt ℝ (fun a => e (u (τ j a))) z ∧
        ‖fderiv ℝ (fun a => e (u (τ j a))) z‖ₑ ≤ ρ z) ∧
      ∀ z ∈ Metric.ball w r, ∀ q ∉ Pm ∪ Pp, v q = z → ∃ j, q = τ j z)
    {c : ℂ} {s : ℝ} (hs : 0 ≤ s) {I : Set ℝ} (hI : I.OrdConnected) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ I)
    (hreg : ∀ θ ∈ I, (circleMap c s θ).re ∈ Ioo (0 : ℝ) 1 ∧ circleMap c s θ ∉ B) :
    ∃ a : Fin H.genus → H.Surface, ∀ θ ∈ I, ∀ q ∉ Pm ∪ Pp, v q = circleMap c s θ →
      ∃ j, edist (e (u q)) (e (a j)) ≤ ∫⁻ t in Ioo (min θ θ₀) (max θ θ₀),
        {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}.indicator ρ (circleMap c s t) * ENNReal.ofReal s := by
  set S₀ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}
  obtain ⟨r₀, hr₀, τ₀, -, hfib₀⟩ := hsheet _ (hreg θ₀ hθ₀).1 (hreg θ₀ hθ₀).2
  refine ⟨fun j => u (τ₀ j (circleMap c s θ₀)), fun θ hθ q hqP hq => ?_⟩
  have hloc : ∀ t₀ ∈ I, ∀ᶠ p in 𝓝[I ×ˢ I] (t₀, t₀), p.1 ≤ p.2 →
      (∀ q ∈ {p' | p' ∉ Pm ∪ Pp ∧ v p' = circleMap c s p.1},
        ∃ q' ∈ {p' | p' ∉ Pm ∪ Pp ∧ v p' = circleMap c s p.2}, edist (e (u q)) (e (u q')) ≤
          ∫⁻ t in Ioo p.1 p.2, S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s) ∧
      ∀ q ∈ {p' | p' ∉ Pm ∪ Pp ∧ v p' = circleMap c s p.2},
        ∃ q' ∈ {p' | p' ∉ Pm ∪ Pp ∧ v p' = circleMap c s p.1}, edist (e (u q)) (e (u q')) ≤
          ∫⁻ t in Ioo p.1 p.2, S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s := by
    intro t₀ ht₀
    -- one short piece lies in one disc of sheets
    obtain ⟨r, hr, τ, hτ, hfib⟩ := hsheet _ (hreg t₀ ht₀).1 (hreg t₀ ht₀).2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((continuous_circleMap c s).continuousAt.eventually_mem (Metric.ball_mem_nhds _ hr) :
        ∀ᶠ t in 𝓝 t₀, circleMap c s t ∈ Metric.ball (circleMap c s t₀) r)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Metric.ball_mem_nhds t₀ hδ)
      (Metric.ball_mem_nhds t₀ hδ)), self_mem_nhdsWithin] with p hp hpI hle
    have hseg : Icc p.1 p.2 ⊆ Metric.ball t₀ δ ∩ I := fun t ht =>
      ⟨((convex_ball t₀ δ).ordConnected).out hp.1 hp.2 ht, hI.out hpI.1 hpI.2 ht⟩
    have hmove : ∀ j, edist (e (u (τ j (circleMap c s p.1)))) (e (u (τ j (circleMap c s p.2)))) ≤
        ∫⁻ t in Ioo p.1 p.2, S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s := fun j => by
      rw [edist_comm]
      have hin := fun t (ht : t ∈ Icc p.1 p.2) => hτ j _ (hball t (hseg ht).1)
      refine Analysis.ShortArc.edist_le_lintegral (f := fun t => e (u (τ j (circleMap c s t)))) hle
        (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
      · exact ((hin t ht).2.2.1.continuousAt.comp_of_eq (continuous_circleMap c s).continuousAt
          rfl).continuousWithinAt
      · exact (hin t (Ioo_subset_Icc_self ht)).2.2.1.comp t
          (differentiable_circleMap c s t)
      · obtain ⟨hint, hv, hdiff, hbound⟩ := hin t (Ioo_subset_Icc_self ht)
        have hd : HasDerivAt (fun t => e (u (τ j (circleMap c s t))))
            (fderiv ℝ (fun a => e (u (τ j a))) (circleMap c s t) (circleMap 0 s t * Complex.I)) t :=
          hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap c s t)
        rw [hd.deriv]
        refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
        rw [indicator_of_mem (show circleMap c s t ∈ S₀ from
          (hreg t (hseg (Ioo_subset_Icc_self ht)).2).1)]
        refine mul_le_mul' hbound (le_of_eq ?_)
        rw [← ofReal_norm]
        simp [abs_of_nonneg hs]
    have h1 : p.1 ∈ Icc p.1 p.2 := left_mem_Icc.2 hle
    have h2 : p.2 ∈ Icc p.1 p.2 := right_mem_Icc.2 hle
    have hnP : ∀ j, ∀ t ∈ Icc p.1 p.2, τ j (circleMap c s t) ∈
        {p | p ∉ Pm ∪ Pp ∧ v p = circleMap c s t} := fun j t ht =>
      ⟨fun hp => h.notMem_of_mem_interior (hτ j _ (hball t (hseg ht).1)).1 (.inl hp),
        (hτ j _ (hball t (hseg ht).1)).2.1⟩
    constructor
    · rintro q ⟨hqP, hq⟩
      obtain ⟨j, rfl⟩ := hfib _ (hball _ (hseg h1).1) q hqP hq
      exact ⟨_, hnP j _ h2, hmove j⟩
    · rintro q ⟨hqP, hq⟩
      obtain ⟨j, rfl⟩ := hfib _ (hball _ (hseg h2).1) q hqP hq
      exact ⟨_, hnP j _ h1, by rw [edist_comm]; exact hmove j⟩
  obtain ⟨q', ⟨hq'P, hq'⟩, hd⟩ := Analysis.ShortArc.edist_fibres_le
    (F := fun t => {p | p ∉ Pm ∪ Pp ∧ v p = circleMap c s t}) (f := fun p => e (u p))
    (h := fun t => S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s) hI hloc hθ hθ₀ q ⟨hqP, hq⟩
  obtain ⟨j, hj⟩ := hfib₀ _ (Metric.mem_ball_self hr₀) q' hq'P hq'
  refine ⟨j, ?_⟩
  dsimp only
  rwa [← hj]

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- **What a short arc bounds is small.** Let the edge of the source over the closed disc go into
`A`, and let the sheets over its circle stay near `g` centres, for a radius that fills `A`.  Then
on each preconnected part of the interior over the disc the surface projection is small. -/
theorem dist_le_of_arc {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (he : Continuous e) {A : Set H.Surface} {δ ε : ℝ}
    (hε : 0 ≤ ε)
    (hfill : ∀ (c : Fin H.genus → H.Surface) (K : Set H.Surface), IsClosed K →
      Disjoint K H.baseRegion → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
      (∀ s ∈ K, s ∉ A → (∀ i, δ ≤ dist (e s) (e (c i))) → K ∈ 𝓝 s) →
      ∀ s ∈ K, ∃ i, dist (e s) (e (c i)) ≤ ε)
    {c : ℂ} {s : ℝ}
    (hedge : ∀ q ∈ (𝓡∂ 2).boundary X, q ∉ Pm ∪ Pp → v q ∈ Metric.closedBall c s → u q ∈ A)
    {a : Fin H.genus → H.Surface}
    (harc : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Ioo (0 : ℝ) 1 → dist (v q) c = s →
      ∃ j, dist (e (u q)) (e (a j)) < δ)
    {P : Set X} (hP : IsPreconnected P) (hPi : P ⊆ (𝓡∂ 2).interior X)
    (hPv : MapsTo v P (Metric.ball c s)) {p q : X} (hp : p ∈ P) (hq : q ∈ P) :
    dist (e (u p)) (e (u q)) ≤ 2 * H.genus * ε := by
  have := h.source.1
  have := h.source.2
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) X
  have hPQ : IsClosed (Pm ∪ Pp) := (h.punctures.1.subset subset_union_left).isClosed
  set U := (𝓡∂ 2).interior X ∩ v ⁻¹' Metric.ball c s with hUdef
  have hUo : IsOpen U := by
    refine (h.continuous.2.mono fun r hr => ?_).isOpen_inter_preimage isOpen_interior
      Metric.isOpen_ball
    exact fun hr' => h.notMem_of_mem_interior hr (.inl hr')
  set P₀ := connectedComponentIn U p
  have hP₀o : IsOpen P₀ := hUo.connectedComponentIn
  have hP₀c : IsPreconnected P₀ := isPreconnected_connectedComponentIn
  have hPP₀ : P ⊆ P₀ := hP.subset_connectedComponentIn hp fun r hr => ⟨hPi hr, hPv hr⟩
  have hP₀U : P₀ ⊆ U := connectedComponentIn_subset U p
  have hcases := fun r (hr : r ∈ P₀) => CurveLocalDegree.local_cases hJ h
    (fun hb => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hP₀U hr).1 hb)
  -- locally constant somewhere means constant
  by_cases hex : ∃ r ∈ P₀, ∀ᶠ r' in 𝓝 r, u r' = u r
  · obtain ⟨r₀, hr₀, hev₀⟩ := hex
    set L := {r | ∀ᶠ r' in 𝓝 r, u r' = u r₀}
    have hLo : IsOpen L := isOpen_setOfPred_eventually_nhds
    set L' := {r ∈ P₀ | ¬ ∀ᶠ r' in 𝓝 r, u r' = u r₀}
    have hL'o : IsOpen L' := isOpen_iff_mem_nhds.2 fun r ⟨hr, hrL⟩ => by
      rcases hcases r hr with hconst | ⟨-, -, hreg⟩
      · filter_upwards [hP₀o.mem_nhds hr, hconst.eventually_nhds] with r' hr' hr''
        refine ⟨hr', fun hev => hrL ?_⟩
        have hval : u r = u r₀ := by rw [← hr''.self_of_nhds]; exact hev.self_of_nhds
        exact hconst.mono fun z hz => hz.trans hval
      · filter_upwards [hP₀o.mem_nhds hr, eventually_nhdsWithin_iff.1 hreg] with r' hr' hr''
        refine ⟨hr', fun hev => ?_⟩
        rcases eq_or_ne r' r with rfl | hne
        · exact hrL hev
        have hmap := (hr'' hne).2
        have hmem : ({u r₀} : Set H.Surface) ∈ 𝓝 (u r') := by
          rw [← hmap]
          exact mem_map.2 hev
        rw [hev.self_of_nhds] at hmem
        have hsrc := (chartAt ℂ (u r₀)).image_mem_nhds (mem_chart_source ℂ (u r₀)) hmem
        rw [image_singleton] at hsrc
        exact not_isOpen_singleton _ ((isOpen_iff_mem_nhds.2 fun z hz => by
          rw [mem_singleton_iff] at hz; rw [hz]; exact hsrc) :
            IsOpen ({chartAt ℂ (u r₀) (u r₀)} : Set ℂ))
    have hsub : P₀ ⊆ L := hP₀c.subset_left_of_subset_union hLo hL'o
      (disjoint_left.2 fun r h1 h2 => h2.2 h1) (fun r hr => (em (r ∈ L)).imp id fun h' => ⟨hr, h'⟩)
      ⟨r₀, hr₀, hev₀⟩
    rw [(hsub (hPP₀ hp)).self_of_nhds, (hsub (hPP₀ hq)).self_of_nhds, dist_self]
    positivity
  have hopen : ∀ r ∈ P₀, ∀ N ∈ 𝓝 r, u '' N ∈ 𝓝 (u r) := fun r hr =>
    ((hcases r hr).resolve_left fun hev => hex ⟨r, hr, hev⟩).2.1
  have hclP : IsCompact (closure P₀) := isClosed_closure.isCompact
  set K := u '' closure P₀
  have hKc : IsClosed K := (hclP.image h.continuous.1).isClosed
  have himgo : IsOpen (u '' P₀) := isOpen_iff_mem_nhds.2 fun _ ⟨r, hr, hur⟩ =>
    hur ▸ hopen r hr P₀ (hP₀o.mem_nhds hr)
  have hdense : K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) := by
    refine (image_closure_subset_closure_image h.continuous.1).trans
      (closure_minimal (fun z hz => ?_) isClosed_closure)
    have hd : Dense (H.alphaSet ∪ H.betaSet)ᶜ := interior_eq_empty_iff_dense_compl.1
      (interior_curves_eq_empty H)
    have hmono : u '' P₀ ∩ (H.alphaSet ∪ H.betaSet)ᶜ ⊆ K \ (H.alphaSet ∪ H.betaSet) :=
      fun w hw => ⟨image_mono subset_closure hw.1, hw.2⟩
    exact closure_mono hmono (hd.open_subset_closure_inter himgo hz)
  have hKnhds : ∀ z ∈ K, z ∉ A → (∀ i, δ ≤ dist (e z) (e (a i))) → K ∈ 𝓝 z := by
    rintro _ ⟨r, hr, rfl⟩ hzA hfar
    by_cases hrP : r ∈ P₀
    · exact mem_of_superset (hopen r hrP P₀ (hP₀o.mem_nhds hrP)) (image_mono subset_closure)
    exfalso
    have hfreq : ∃ᶠ r' in 𝓝 r, r' ∈ P₀ := mem_closure_iff_frequently.1 hr
    have hrpunct : r ∉ Pm ∪ Pp := by
      intro hrp
      have hne : ∃ᶠ r' in 𝓝[≠] r, r' ∈ P₀ := frequently_nhdsWithin_iff.2
        (hfreq.mono fun r' hr' => ⟨hr', fun e' => hrP ((show r' = r from e') ▸ hr')⟩)
      have hbd : ∀ r' ∈ P₀, |(v r').im - c.im| < s := fun r' hr' => by
        have h1 := Complex.abs_im_le_norm (v r' - c)
        rw [Complex.sub_im] at h1
        exact h1.trans_lt (mem_ball_iff_norm.1 (hP₀U hr').2)
      rcases hrp with hrm | hrp
      · obtain ⟨r', hr', hlt⟩ := (hne.and_eventually
          ((h.tendsto.1 r hrm).eventually_lt_atBot (c.im - s))).exists
        linarith [(abs_lt.1 (hbd r' hr')).1]
      · obtain ⟨r', hr', hlt⟩ := (hne.and_eventually
          ((h.tendsto.2 r hrp).eventually_gt_atTop (c.im + s))).exists
        linarith [(abs_lt.1 (hbd r' hr')).2]
    have hvc : v r ∈ Metric.closedBall c s :=
      Metric.closure_ball_subset_closedBall (((h.continuous.2.continuousAt
        (hPQ.isOpen_compl.mem_nhds hrpunct)).continuousWithinAt).mem_closure hr
          fun r' hr' => (hP₀U hr').2)
    by_cases hb : r ∈ (𝓡∂ 2).boundary X
    · exact hzA (hedge r hb hrpunct hvc)
    have hri : r ∈ (𝓡∂ 2).interior X := by rwa [← (𝓡∂ 2).compl_boundary]
    rcases (Metric.mem_closedBall.1 hvc).lt_or_eq with hlt | heq
    · have hrU : r ∈ U := ⟨hri, hlt⟩
      obtain ⟨r', hr'C, hr'⟩ := (mem_closure_iff.1 hr) (connectedComponentIn U r)
        hUo.connectedComponentIn (mem_connectedComponentIn hrU)
      refine hrP (show r ∈ connectedComponentIn U p from ?_)
      rw [connectedComponentIn_eq hr', ← connectedComponentIn_eq hr'C]
      exact mem_connectedComponentIn hrU
    · obtain ⟨j, hj⟩ := harc r hrpunct (h.re_mem_Ioo hri) heq
      exact (hfar j).not_gt hj
  have hbase : Disjoint K H.baseRegion :=
    disjoint_left.2 fun _ ⟨r, _, hr⟩ hz => h.avoids r (hr ▸ hz)
  have hnear := hfill a K hKc hbase hdense hKnhds
  exact Analysis.ShortArc.dist_le_of_subset_biUnion
    (hP.image _ (he.comp h.continuous.1).continuousOn) (c := fun i => e (a i)) hε
    (by rintro _ ⟨r, hr, rfl⟩; exact hnear _ ⟨r, subset_closure (hPP₀ hr), rfl⟩)
    ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

/-- **Small energy, small image.**  For every `ε` there is `η` such that for `l ≥ 1`, a curve with
a density whose square integral on the part of the strip at heights within one of that of `z` is at
most `(l - 1) η² / 8π`, and a preconnected part of the interior over the disc about `z` of radius
`e^{-2l} / 8`, the surface image of the part has diameter at most `ε`. -/
theorem exists_image_small_of_energy {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hec : Continuous e) (hinj : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ l : ℝ, 1 ≤ l → ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ), H.IsEmbeddedCurve J x y ρs Pm Pp E u v →
      ∀ (B : Set ℂ) (ρ : ℂ → ℝ≥0∞), B.Finite → Measurable ρ →
      (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B → ∃ r > 0, ∃ τ : Fin H.genus → ℂ → X,
        (∀ j, ∀ z ∈ Metric.ball w r, τ j z ∈ (𝓡∂ 2).interior X ∧ v (τ j z) = z ∧
          DifferentiableAt ℝ (fun a => e (u (τ j a))) z ∧
          ‖fderiv ℝ (fun a => e (u (τ j a))) z‖ₑ ≤ ρ z) ∧
        ∀ z ∈ Metric.ball w r, ∀ q ∉ Pm ∪ Pp, v q = z → ∃ j, q = τ j z) →
      ∀ z : ℂ, ∫⁻ w in {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ {w | |w.im - z.im| < 1}, ρ w ^ 2 ≤
          ENNReal.ofReal ((l - 1) * η ^ 2 / (8 * π)) →
      ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
        MapsTo v P (Metric.ball z (Real.exp (-l) * (Real.exp (-l) * (1 / 4) / 2))) →
        ∀ p ∈ P, ∀ q ∈ P, dist (e (u p)) (e (u q)) ≤ ε := by
  set ε' := ε / (2 * H.genus + 1)
  have hε' : 0 < ε' := by positivity
  have hε'le : 2 * H.genus * ε' ≤ ε := by
    rw [show ε = (2 * H.genus + 1) * ε' from (mul_div_cancel₀ ε (by positivity)).symm]
    exact mul_le_mul_of_nonneg_right (by linarith) hε'.le
  obtain ⟨da, hda, hfa⟩ := exists_fill_radius H (DomainFiniteness.isClosed_alphaSet H)
    (isPreconnected_compl_alphaSet H) subset_union_left hec hinj H.genus hε'
  obtain ⟨db, hdb, hfb⟩ := exists_fill_radius H (DomainFiniteness.isClosed_betaSet H)
    (isPreconnected_compl_betaSet H) subset_union_right hec hinj H.genus hε'
  obtain ⟨d0, hd0, hf0⟩ := exists_fill_radius H (A := ∅) isClosed_empty
    (by rw [compl_empty]; exact isPreconnected_univ) (empty_subset _) hec hinj H.genus hε'
  set η := min da (min db d0) / 2
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun l hl x y ρs X _ _ Pm Pp E u v h B ρ hB hρm hsheet z hwin P hP hPi hPv p hp q
    hq => le_trans ?_ hε'le⟩
  set κ := Real.exp (-l) with hκdef
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set r₀ := κ * (1 / 4)
  set r₁ := r₀ / 2
  have hr₀ : 0 < r₀ := by positivity
  have hr₁ : 0 < r₁ := by positivity
  have hr₀4 : r₀ < 1 / 4 := mul_lt_of_lt_one_left (by norm_num) hκ1
  have hδ : κ * r₁ < r₁ := mul_lt_of_lt_one_left hr₁ hκ1
  have hnhalf : η < da ∧ η < db ∧ η < d0 := by
    have hη2 : η = min da (min db d0) / 2 := rfl
    have : 0 < min da (min db d0) := by positivity
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left da (min db d0), (min_le_right da (min db d0)).trans (min_le_left db d0),
        (min_le_right da (min db d0)).trans (min_le_right db d0)]
  have hvp : |(v p).re - z.re| < κ * r₁ ∧ (v p).re ∈ Ioo (0 : ℝ) 1 :=
    ⟨(Complex.sub_re _ _ ▸ Complex.abs_re_le_norm (v p - z)).trans_lt
      (mem_ball_iff_norm.1 (hPv hp)), h.re_mem_Ioo (hPi hp)⟩
  have hvz := abs_lt.1 hvp.1
  -- one circle, with the interval of parameters of its part in the strip
  have main : ∀ {A : Set H.Surface} {d : ℝ}, η < d →
      (∀ (c : Fin H.genus → H.Surface) (K : Set H.Surface), IsClosed K →
        Disjoint K H.baseRegion → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
        (∀ s ∈ K, s ∉ A → (∀ i, d ≤ dist (e s) (e (c i))) → K ∈ 𝓝 s) →
        ∀ s ∈ K, ∃ i, dist (e s) (e (c i)) ≤ ε') →
      ∀ (c : ℂ) (R : ℝ), 0 < R → R ≤ 1 → c.im = z.im → dist z c + κ * r₁ ≤ κ * R →
      ∀ (I : Set ℝ) (θ₀ : ℝ), I.OrdConnected → θ₀ ∈ I → I ⊆ Icc (-π) (3 * π) →
      (∀ s ∈ Ioo (κ * R) R, (∀ θ ∈ I, (circleMap c s θ).re ∈ Ioo (0 : ℝ) 1) ∧
        ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → dist w c = s → ∃ θ ∈ I, circleMap c s θ = w) →
      (∀ r ∈ (𝓡∂ 2).boundary X, r ∉ Pm ∪ Pp → dist (v r) c < R → u r ∈ A) →
      dist (e (u p)) (e (u q)) ≤ 2 * H.genus * ε' := by
    intro A d hd hfill c R hR hR1 hcz hzc I θ₀ hI hθ₀ hIsub hI' hedge
    have hloc : {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ Metric.ball c R ⊆
        {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ {w | |w.im - z.im| < 1} := fun w hw => ⟨hw.1, by
      show |w.im - z.im| < 1
      have h1 := Complex.abs_im_le_norm (w - c)
      rw [Complex.sub_im, hcz] at h1
      exact h1.trans_lt ((mem_ball_iff_norm.1 hw.2).trans_le hR1)⟩
    obtain ⟨s, ⟨hs, hsF⟩, hlen⟩ := exists_small_radius hη hl hρm hR
      ((lintegral_mono_set hloc).trans hwin) (hB.image fun b => dist b c)
    have hs0 : 0 < s := (mul_pos hκ0 hR).trans hs.1
    obtain ⟨hIre, hIsurj⟩ := hI' s hs
    obtain ⟨a, ha⟩ := exists_near_centres h hsheet hs0.le hI hθ₀ fun θ hθ =>
      ⟨hIre θ hθ, fun hb => hsF ⟨_, hb, show dist (circleMap c s θ) c = s by
        rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs0]⟩⟩
    refine dist_le_of_arc hJ h hec hε'.le hfill
      (fun r hr hrP hrv => hedge r hr hrP ((Metric.mem_closedBall.1 hrv).trans_lt hs.2))
      (a := a) (fun r hrP hre hrd => ?_) hP hPi (fun r hr => ?_) hp hq
    · obtain ⟨θ, hθ, hθr⟩ := hIsurj _ hre hrd
      obtain ⟨j, hj⟩ := ha θ hθ r hrP hθr.symm
      refine ⟨j, lt_of_le_of_lt ?_ hd⟩
      have := hj.trans (hlen _ _ (le_min (hIsub hθ).1 (hIsub hθ₀).1)
        (max_le (hIsub hθ).2 (hIsub hθ₀).2))
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hη.le] at this
    · exact Metric.mem_ball.2 ((dist_triangle _ z _).trans_lt
        (by linarith [Metric.mem_ball.1 (hPv hr), hzc, hs.1]))
  have hre : ∀ (c : ℂ) (s θ : ℝ), (circleMap c s θ).re = c.re + s * Real.cos θ := fun c s θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have harg : ∀ (c w : ℂ) (s : ℝ), dist w c = s → circleMap c s (Complex.arg (w - c)) = w :=
    fun c w s hs => by
      rw [circleMap, ← hs, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hπ := Real.pi_pos
  have hbd := fun r (hr : r ∈ (𝓡∂ 2).boundary X) (hrP : r ∉ Pm ∪ Pp) =>
    (em (r ∈ E)).imp (fun hE => (⟨CurveProjection.re_east h hE, (h.eq_puncture_iff r).2 hE⟩ :
      (v r).re = 1 ∧ u r = H.puncture)) fun hE => h.boundary r ⟨hr, fun h' => h'.elim hrP hE⟩
  have hre_dist : ∀ (w c : ℂ) (R : ℝ), dist w c < R → |w.re - c.re| < R := fun w c R hw =>
    (Complex.sub_re w c ▸ Complex.abs_re_le_norm (w - c)).trans_lt (dist_eq_norm w c ▸ hw)
  rcases le_or_gt z.re r₁ with hz0 | hz0
  · -- the edge at zero
    refine main hnhalf.2.1 hfb (z.im * Complex.I) (1 / 4) (by norm_num) (by norm_num) (by simp) ?_
      (Ioo (-(π / 2)) (π / 2)) 0 ordConnected_Ioo ⟨by linarith, by linarith⟩
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun s hs => ⟨fun θ hθ => ?_, ?_⟩) ?_
    · have h1 : dist z (z.im * Complex.I) = |z.re| := by
        rw [dist_eq_norm, show z - z.im * Complex.I = (z.re : ℂ) by
          apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      have : |z.re| ≤ r₁ := abs_le.2 ⟨by linarith [hvp.2.1, hvz.1, hvz.2], hz0⟩
      linarith [show r₁ + r₁ = κ * (1 / 4) by simp [r₁, r₀]]
    · rw [hre]
      have hc := Real.cos_pos_of_mem_Ioo hθ
      have hs0 : 0 < s := (mul_pos hκ0 (by norm_num : (0:ℝ) < 1/4)).trans hs.1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, zero_mul, sub_zero, zero_add]
      exact ⟨mul_pos hs0 hc, by nlinarith [Real.cos_le_one θ, hs.2]⟩
    · intro w hw hwd
      refine ⟨_, ?_, harg _ w s hwd⟩
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (w - z.im * Complex.I).re by
        simpa using hw.1))
      exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2⟩
    · intro r hr hrP hrd
      have h1 := abs_lt.1 (hre_dist _ _ _ hrd)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, zero_mul, sub_zero] at h1
      rcases hbd r hr hrP with hE | h2 | h2
      · linarith [hE.1]
      · linarith [h2.1]
      · exact h2.2
  rcases lt_or_ge z.re (1 - r₁) with hz1 | hz1
  · -- inside
    refine main hnhalf.2.2 hf0 z r₁ hr₁ (by linarith [show r₁ = r₀ / 2 from rfl]) rfl
      (by simp) (Icc (-π) π) 0 ordConnected_Icc ⟨by linarith, by linarith⟩ (fun t ht =>
        ⟨ht.1, by linarith [ht.2]⟩)
      (fun s hs => ⟨fun θ hθ => ?_, fun w _ hwd => ⟨_, Ioc_subset_Icc_self
        (Complex.arg_mem_Ioc _), harg _ w s hwd⟩⟩) ?_
    · rw [hre]
      have hs0 : 0 < s := (mul_pos hκ0 hr₁).trans hs.1
      constructor <;> nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ, hs.2]
    · intro r hr hrP hrd
      have h1 := abs_lt.1 (hre_dist _ _ _ hrd)
      exfalso
      rcases hbd r hr hrP with hE | h2 | h2
      · linarith [hE.1]
      · linarith [h2.1]
      · linarith [h2.1]
  · -- the edge at one
    refine main hnhalf.1 hfa (1 + z.im * Complex.I) (1 / 4) (by norm_num) (by norm_num) (by simp) ?_
      (Ioo (π / 2) (3 * π / 2)) π ordConnected_Ioo ⟨by linarith, by linarith⟩
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun s hs => ⟨fun θ hθ => ?_, ?_⟩) ?_
    · have h1 : dist z (1 + z.im * Complex.I) = |z.re - 1| := by
        rw [dist_eq_norm, show z - (1 + z.im * Complex.I) = ((z.re - 1 : ℝ) : ℂ) by
          apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      have : |z.re - 1| ≤ r₁ := abs_le.2 ⟨by linarith, by linarith [hvp.2.2, hvz.1, hvz.2]⟩
      linarith [show r₁ + r₁ = κ * (1 / 4) by simp [r₁, r₀]]
    · rw [hre]
      have hc := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2])
      have hs0 : 0 < s := (mul_pos hκ0 (by norm_num : (0:ℝ) < 1/4)).trans hs.1
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      constructor <;> nlinarith [Real.neg_one_le_cos θ, hs.2]
    · intro w hw hwd
      set c : ℂ := 1 + z.im * Complex.I
      have h0 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (c - w).re by
        simpa [c] using hw.2))
      refine ⟨Complex.arg (c - w) + π, ⟨by linarith [(abs_lt.1 h0).1],
        by linarith [(abs_lt.1 h0).2]⟩, ?_⟩
      rw [circleMap, ← hwd, dist_comm, dist_eq_norm, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I, mul_neg_one, mul_neg, Complex.norm_mul_exp_arg_mul_I]
      ring
    · intro r hr hrP hrd
      have h1 := abs_lt.1 (hre_dist _ _ _ hrd)
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero] at h1
      rcases hbd r hr hrP with hE | h2 | h2
      · rw [hE.2]; exact .inl (.inl rfl)
      · exact h2.2
      · linarith [h2.1]

/-- **Equicontinuity.** For an admissible path of structures and a bound on the multiplicities
there is for every `ε` a radius such that every preconnected part of the interior of such a curve
over a disc of this radius has surface image of diameter at most `ε`. -/
theorem exists_equicontinuity_radius
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v → H.IsDomain u n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∀ (z : ℂ) (P : Set X), IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
        MapsTo v P (Metric.ball z δ) → ∀ p ∈ P, ∀ q ∈ P, dist (e (u p)) (e (u q)) ≤ ε := by
  obtain ⟨C, hC⟩ := exists_density hg hJ he
  obtain ⟨η, hη, hsmall⟩ := exists_image_small_of_energy hJ he.continuous hinj hε
  set l : ℝ := 8 * π * (C * M) / η ^ 2 + 1
  have hl : 1 ≤ l := le_add_of_nonneg_left (by positivity)
  refine ⟨Real.exp (-l) * (Real.exp (-l) * (1 / 4) / 2), by positivity,
    fun x y ρs X _ _ Pm Pp E u v n h hn hM z P hP hPi hPv => ?_⟩
  obtain ⟨B, ρ, hB, hρm, hρE, hsheet⟩ := hC x y ρs X _ _ Pm Pp E u v n M h hn hM
  refine hsmall l hl x y ρs X _ _ Pm Pp E u v h B ρ hB hρm hsheet z ?_ P hP hPi hPv
  refine ((lintegral_mono_set inter_subset_left).trans hρE).trans (le_of_eq ?_)
  rw [show (l - 1) * η ^ 2 / (8 * π) = C * M by simp only [l]; field_simp; ring,
    ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]

end BorderedFloer.Strips
