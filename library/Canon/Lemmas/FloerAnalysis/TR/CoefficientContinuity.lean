/-
The coefficients of the equation in a chart depend continuously on the path.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete

/-!
# Convergence of the coefficients of the equation in a chart

When smooth paths of almost complex structures converge with all derivatives, so do, on compact
sets, the coefficients `a`, `b` of the equation read in a chart family.  In a chart along a disc
nothing depends on `t` beyond a time `R`, so the coefficients and their derivatives in the fibre
converge uniformly on the whole strip times a smaller closed ball.

## Main results

* `FloerAnalysis.TR.tendstoUniformlyOn_iteratedFDerivWithin_chartA`,
  `FloerAnalysis.TR.tendstoUniformlyOn_iteratedFDerivWithin_chartB`: on compact sets.
* `FloerAnalysis.TR.IsDiscChart.tendstoUniformlyOn_chartA`,
  `FloerAnalysis.TR.IsDiscChart.tendstoUniformlyOn_chartB`: on the strip times a closed ball,
  with the derivative in the fibre.
* `FloerAnalysis.TR.IsDiscChart.eventually_chart_close`: in the form used for closeness of
  zeros and for openness of regularity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.TR

open GLUB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The points over the closed strip. -/
def overStrip (V : Set ((ℝ × ℝ) × E)) : Set ((ℝ × ℝ) × E) :=
  V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}

/-- Over the closed strip derivatives within an open set are unique. -/
theorem uniqueDiffOn_overStrip {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V) :
    UniqueDiffOn ℝ (overStrip V) := by
  rw [overStrip, inter_comm, show {q : (ℝ × ℝ) × E | q.1.1 ∈ Icc (0 : ℝ) 1} =
    (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ from Set.ext fun q => by simp]
  exact (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ).inter hV

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Near every point of a smooth chart family a chart of the manifold reads it smoothly, with
smooth fibre derivative and inverse. -/
theorem exists_chartNeighbourhood [FiniteDimensional ℝ E] {Φ : (ℝ × ℝ) × E → X}
    {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) {q₀ : (ℝ × ℝ) × E} (hq₀ : q₀ ∈ V) :
    ∃ (U : Set ((ℝ × ℝ) × E)) (x₀ : X), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ V ∧
      MapsTo Φ U (chartAt E x₀).source ∧
      ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ) U ∧
      ContDiffOn ℝ ∞ (fun q => (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ) q).comp
        (inr ℝ (ℝ × ℝ) E)) U ∧
      ContDiffOn ℝ ∞ (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ)) U ∧
      ContDiffOn ℝ ∞ (fun q => ((fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ) q).comp
        (inr ℝ (ℝ × ℝ) E)).inverse) U := by
  set U := V ∩ Φ ⁻¹' (chartAt E (Φ q₀)).source
  have hU : IsOpen U := hΦ.continuousOn.isOpen_inter_preimage hV (chartAt E (Φ q₀)).open_source
  have hg : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, E) (Φ q₀) ∘ Φ) U :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E))).comp (hΦ.mono inter_subset_left) fun q hq => hq.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (extChartAt 𝓘(ℝ, E) (Φ q₀) ∘ Φ)) U :=
    hg.fderiv_of_isOpen hU (by simp)
  have hfib := hd.clm_comp (contDiffOn_const (c := inr ℝ (ℝ × ℝ) E))
  exact ⟨U, Φ q₀, hU, ⟨hq₀, mem_chart_source E _⟩, inter_subset_left, fun q hq => hq.2, hg, hfib,
    hd, fun q hq => ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) q
      (chart_coefficients_eq (J := fun _ _ => (0 : E →L[ℝ] E))
        ((hΦ.contMDiffAt (hV.mem_nhds hq.1)).mdifferentiableAt (by simp)) hq.2
        (hinv q hq.1)).1.contDiffAt_map_inverse (hfib q hq)⟩

/-- Functions of a path that, near every point, differ for two paths by a smooth linear
expression in the difference of their coefficients converge with all derivatives on compact sets
when the paths do. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_local {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] {V : Set ((ℝ × ℝ) × E)}
    (f : PathSpace.Family E X → (ℝ × ℝ) × E → F)
    (hf : ∀ J : PathSpace.Family E X, IsAlmostComplexPath 𝓘(ℝ, E) J →
        ContDiffOn ℝ ∞ (f J) (overStrip V))
    (hloc : ∀ q₀ ∈ overStrip V, ∃ (U : Set ((ℝ × ℝ) × E)) (x₀ : X) (g : (ℝ × ℝ) × E → E)
      (Λ : (ℝ × ℝ) × E → (E →L[ℝ] E) →L[ℝ] F), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ V ∧
      ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ Λ U ∧
      MapsTo g U (extChartAt 𝓘(ℝ, E) x₀).target ∧
      ∀ J J' : PathSpace.Family E X, IsAlmostComplexPath 𝓘(ℝ, E) J →
          IsAlmostComplexPath 𝓘(ℝ, E) J' →
        ∀ q ∈ overStrip U,
          f J q - f J' q = Λ q (coefficients J x₀ (q.1.1, g q) - coefficients J' x₀ (q.1.1, g q)))
    {ι : Type*} {l : Filter ι} {J : ι → PathSpace.Family E X} {J₀ : PathSpace.Family E X}
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, E) (J i)) (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀)
    (ht : Tendsto J l (𝓝 J₀)) {K : Set ((ℝ × ℝ) × E)} (hK : IsCompact K) (hKV : K ⊆ overStrip V)
    (k : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (f (J i)) (overStrip V))
      (iteratedFDerivWithin ℝ k (f J₀) (overStrip V)) l K := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hK.induction_on (p := fun s => TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ k (f (J i)) (overStrip V))
      (iteratedFDerivWithin ℝ k (f J₀) (overStrip V)) l s)
    tendstoUniformlyOn_empty (fun s s' hs h => h.mono hs) (fun s s' h h' u hu =>
        ((h u hu).and (h' u hu)).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q))
    fun q₀ hq₀ => ?_
  obtain ⟨U, x₀, g, Λ, hU, hqU, hUV, hg, hΛ, hgT, hdiff⟩ := hloc q₀ (hKV hq₀)
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hqU)
  set L : Set ((ℝ × ℝ) × E) := closedBall q₀ ε ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} with hL
  have hLc : IsCompact L := (isCompact_closedBall q₀ ε).inter_right
    (isClosed_Icc.preimage continuous_fst.fst)
  have hLU : L ⊆ overStrip U := fun q hq => ⟨hεU hq.1, hq.2⟩
  refine ⟨L, nhdsWithin_mono q₀ hKV ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q₀ hε), self_mem_nhdsWithin]
      with q hq hq' using ⟨hq, hq'.2⟩
  have hu₀ : UniqueDiffOn ℝ (PathSpace.chartDomain E x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hfs : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E => (q.1.1, g q)) (overStrip U) :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (hg.mono inter_subset_left)
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × E => (q.1.1, g q)) (overStrip U)
      (PathSpace.chartDomain E x₀) := fun q hq => ⟨hq.2, hgT hq.1⟩
  obtain ⟨C, hC, hb⟩ := PathSpace.exists_bound_iteratedFDerivWithin_clm_comp
    (uniqueDiffOn_overStrip hU) hu₀ hfs (hΛ.mono inter_subset_left) hmaps hLc hLU k
  have himg := hLc.image_of_continuousOn (hfs.continuousOn.mono hLU)
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
  have hsmall : C * (η / (C + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [(Finset.range (k + 1)).eventually_all.2 fun j _ =>
    PathSpace.tendstoUniformlyOn_deriv_iff.1 (PathSpace.tendsto_nhds_iff.1 ht x₀ j _ himg
      (image_subset_iff.2 fun q hq => hmaps (hLU hq))) (η / (C + 1)) (by positivity)] with i hi q hq
  have hD : ∀ J', IsAlmostComplexPath 𝓘(ℝ, E) J' →
      iteratedFDerivWithin ℝ k (f J') (overStrip U) q =
        iteratedFDerivWithin ℝ k (f J') (overStrip V) q := fun J' _ => by
    rw [show overStrip U = overStrip V ∩ U from Set.ext fun z =>
      ⟨fun h => ⟨⟨hUV h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩,
      iteratedFDerivWithin_inter_open hU (hLU hq).1]
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hsub : overStrip U ⊆ overStrip V := fun z hz => ⟨hUV hz.1, hz.2⟩
  rw [← hD _ hJ₀, ← hD _ (hJ i), dist_eq_norm,
    ← iteratedFDerivWithin_sub_apply (((hf _ hJ₀).mono hsub q (hLU hq)).of_le hk)
      (((hf _ (hJ i)).mono hsub q (hLU hq)).of_le hk) (uniqueDiffOn_overStrip hU) (hLU hq),
    iteratedFDerivWithin_congr (f₁ := f J₀ - f (J i))
      (fun z hz => hdiff J₀ (J i) hJ₀ (hJ i) z hz) (hLU hq) k]
  refine (hb (coefficients J₀ x₀ - coefficients (J i) x₀)
    ((contDiffOn_coefficients hJ₀.2 x₀).sub (contDiffOn_coefficients (hJ i).2 x₀)) q hq
    (η / (C + 1)) fun j hj => ?_).trans_lt hsmall
  have hj' : ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (le_of_eq ?_).trans (hi j (Finset.mem_range.2 (by omega)) _ ⟨q, hq, rfl⟩).le
  exact (congrArg norm (iteratedFDerivWithin_sub_apply
    ((contDiffOn_coefficients hJ₀.2 x₀ _ (hmaps (hLU hq))).of_le hj')
    ((contDiffOn_coefficients (hJ i).2 x₀ _ (hmaps (hLU hq))).of_le hj') hu₀
    (hmaps (hLU hq)))).trans (dist_eq_norm _ _).symm

variable {Φ : (ℝ × ℝ) × E → X} {ι : Type*} {l : Filter ι} {J : ι → PathSpace.Family E X}
  {J₀ : PathSpace.Family E X}

/-- On a compact piece of a chart family the coefficients of `∂ξ/∂t` converge with all
derivatives. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_chartA [FiniteDimensional ℝ E]
    {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, E) (J i)) (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀)
    (ht : Tendsto J l (𝓝 J₀)) {K : Set ((ℝ × ℝ) × E)} (hK : IsCompact K) (hKV : K ⊆ overStrip V)
    (k : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (chartA Φ (J i)) (overStrip V))
      (iteratedFDerivWithin ℝ k (chartA Φ J₀) (overStrip V)) l K := by
  refine tendstoUniformlyOn_iteratedFDerivWithin_of_local (fun J => chartA Φ J)
    (fun J hJ => (contDiffOn_chartA_and_chartB hV hΦ hinv hJ).1) ?_ hJ hJ₀ ht hK hKV k
  intro q₀ hq₀
  obtain ⟨U, x₀, hU, hqU, hUV, hsrc, hg, hfib, -, hi⟩ := exists_chartNeighbourhood hV hΦ hinv hq₀.1
  set g := extChartAt 𝓘(ℝ, E) x₀ ∘ Φ
  refine ⟨U, x₀, g, fun q => (ContinuousLinearMap.compL ℝ E E E
      ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).inverse).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E))),
    hU, hqU, hUV, hg, ?_, fun q hq => ?_, fun J J' _ _ q hq => ?_⟩
  · exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hi).clm_comp
      ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hfib)
  · exact (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact hsrc hq)
  · have hmd := (hΦ.contMDiffAt (hV.mem_nhds (hUV hq.1))).mdifferentiableAt (by simp)
    refine (congrArg₂ (· - ·) (chart_coefficients_eq (J := J) hmd (hsrc hq.1)
      (hinv q (hUV hq.1))).2.1 (chart_coefficients_eq (J := J') hmd (hsrc hq.1)
      (hinv q (hUV hq.1))).2.1).trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [comp_apply, compL_apply, flip_apply, sub_apply, map_sub]
    rfl

/-- On a compact piece of a chart family the terms of order zero converge with all derivatives. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_chartB [FiniteDimensional ℝ E]
    {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, E) (J i)) (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀)
    (ht : Tendsto J l (𝓝 J₀)) {K : Set ((ℝ × ℝ) × E)} (hK : IsCompact K) (hKV : K ⊆ overStrip V)
    (k : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (chartB Φ (J i)) (overStrip V))
      (iteratedFDerivWithin ℝ k (chartB Φ J₀) (overStrip V)) l K := by
  refine tendstoUniformlyOn_iteratedFDerivWithin_of_local (fun J => chartB Φ J)
    (fun J hJ => (contDiffOn_chartA_and_chartB hV hΦ hinv hJ).2) ?_ hJ hJ₀ ht hK hKV k
  intro q₀ hq₀
  obtain ⟨U, x₀, hU, hqU, hUV, hsrc, hg, -, hd, hi⟩ := exists_chartNeighbourhood hV hΦ hinv hq₀.1
  set g := extChartAt 𝓘(ℝ, E) x₀ ∘ Φ
  refine ⟨U, x₀, g, fun q => ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).inverse.comp
      (ContinuousLinearMap.apply ℝ E (fderiv ℝ g q ((0, 1), 0))),
    hU, hqU, hUV, hg, ?_, fun q hq => ?_, fun J J' _ _ q hq => ?_⟩
  · exact hi.clm_comp ((ContinuousLinearMap.apply ℝ E :
      E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E).contDiff.comp_contDiffOn
      (hd.clm_apply (contDiffOn_const (c := (((0 : ℝ), (1 : ℝ)), (0 : E))))))
  · exact (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact hsrc hq)
  · have hmd := (hΦ.contMDiffAt (hV.mem_nhds (hUV hq.1))).mdifferentiableAt (by simp)
    refine (congrArg₂ (· - ·) (chart_coefficients_eq (J := J) hmd (hsrc hq.1)
      (hinv q (hUV hq.1))).2.2 (chart_coefficients_eq (J := J') hmd (hsrc hq.1)
      (hinv q (hUV hq.1))).2.2).trans ?_
    simp only [comp_apply, apply_apply, map_add, map_sub]
    abel

section DiscChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The bound `R + 1` on the time, extended by translation to the strip. -/
def clampTime (R : ℝ) (q : (ℝ × ℝ) × (Fin d → ℂ)) : (ℝ × ℝ) × (Fin d → ℂ) :=
  ((q.1.1, max (-(R + 1)) (min (R + 1) q.1.2)), q.2)

/-- The compact piece of the strip times a closed ball that carries everything. -/
theorem clampTime_mem (hR : 0 ≤ R) {r : ℝ} {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ strip ×ˢ closedBall 0 r) :
    clampTime R q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall 0 r :=
  ⟨⟨hq.1.1, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, hq.2⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a point over the strip the chart family does not see a translation that brings the time
into `[-(R + 1), R + 1]`. -/
theorem IsDiscChart.eventuallyEq_translate (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) :
    ∃ τ : ℝ, ((q.1 + (0, τ), q.2) : (ℝ × ℝ) × (Fin d → ℂ)) = clampTime R q ∧
      (q.1 + (0, τ), q.2) ∈ V ∧ Φ =ᶠ[𝓝 q] fun q => Φ (q.1 + (0, τ), q.2) := by
  have hR := h.time_nonneg
  have key : ∀ (z : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ),
      ((z.1 + (0, t), z.2) : (ℝ × ℝ) × (Fin d → ℂ)) = ((z.1.1, z.1.2 + t), z.2) :=
    fun z t => Prod.ext (Prod.ext (by simp) (by simp)) rfl
  have hVn : ∀ᶠ z in 𝓝 q, z ∈ V := h.isOpen_source.mem_nhds hq
  have hc : ContinuousAt (fun z : (ℝ × ℝ) × (Fin d → ℂ) => z.1.2) q :=
    continuous_fst.snd.continuousAt
  refine ⟨max (-(R + 1)) (min (R + 1) q.1.2) - q.1.2, by rw [key, clampTime, add_sub_cancel], ?_⟩
  rcases lt_or_ge (R + 1) q.1.2 with ht | ht
  · rw [min_eq_left ht.le, max_eq_right (by linarith), key]
    refine ⟨(h.static_pos q _ hq (by linarith) (by linarith)).1, ?_⟩
    filter_upwards [hVn, continuousAt_const.eventually_lt hc (show R < q.1.2 by linarith),
      continuousAt_const.eventually_lt (hc.add_const ((R + 1) - q.1.2))
        (show R < q.1.2 + ((R + 1) - q.1.2) by linarith)] with z hz h1 h2
    exact (h.static_pos z _ hz h1 h2).2.trans (congrArg Φ (key z _).symm)
  rcases lt_or_ge q.1.2 (-(R + 1)) with ht' | ht'
  · rw [min_eq_right ht, max_eq_left ht'.le, key]
    refine ⟨(h.static_neg q _ hq (by linarith) (by linarith)).1, ?_⟩
    filter_upwards [hVn, hc.eventually_lt continuousAt_const (show q.1.2 < -R by linarith),
      (hc.add_const (-(R + 1) - q.1.2)).eventually_lt continuousAt_const
        (show q.1.2 + (-(R + 1) - q.1.2) < -R by linarith)] with z hz h1 h2
    exact (h.static_neg z _ hz h1 h2).2.trans (congrArg Φ (key z _).symm)
  · rw [min_eq_right ht, max_eq_right ht', sub_self, key, add_zero]
    exact ⟨hq, Eventually.of_forall fun z =>
      congrArg Φ (((key z 0).trans (by rw [add_zero])).symm)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The coefficients of a path are those at the clamped time. -/
theorem IsDiscChart.chartA_clampTime (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : PathSpace.Family (Fin d → ℂ) X) {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) :
    chartA Φ J q = chartA Φ J (clampTime R q) := by
  obtain ⟨τ, hτ, hmem, he⟩ := h.eventuallyEq_translate hq
  exact (chartA_congr_translate ((h.contMDiffOn.contMDiffAt
    (h.isOpen_source.mem_nhds hmem)).mdifferentiableAt (by simp)) he).trans
    (congrArg (chartA Φ J) hτ)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The terms of order zero of a path are those at the clamped time. -/
theorem IsDiscChart.chartB_clampTime (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : PathSpace.Family (Fin d → ℂ) X) {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) :
    chartB Φ J q = chartB Φ J (clampTime R q) := by
  obtain ⟨τ, hτ, hmem, he⟩ := h.eventuallyEq_translate hq
  exact (chartB_congr_translate ((h.contMDiffOn.contMDiffAt
    (h.isOpen_source.mem_nhds hmem)).mdifferentiableAt (by simp)) he).trans
    (congrArg (chartB Φ J) hτ)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Families of smooth functions over the strip that do not change at the clamped time converge
uniformly on the strip times a smaller ball, with the derivative in the fibre, when they
converge with the first derivative on compact sets. -/
theorem IsDiscChart.tendstoUniformlyOn_of_clampTime {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ι : Type*} {l : Filter ι}
    {f : ι → (ℝ × ℝ) × (Fin d → ℂ) → F} {f₀ : (ℝ × ℝ) × (Fin d → ℂ) → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (overStrip V)) (hf₀ : ContDiffOn ℝ ∞ f₀ (overStrip V))
    (hfc : ∀ i, ∀ q ∈ V, f i q = f i (clampTime R q)) (hf₀c : ∀ q ∈ V, f₀ q = f₀ (clampTime R q))
    (hconv : ∀ (K : Set ((ℝ × ℝ) × (Fin d → ℂ))), IsCompact K → K ⊆ overStrip V → ∀ k : ℕ,
      TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (f i) (overStrip V))
        (iteratedFDerivWithin ℝ k f₀ (overStrip V)) l K)
    {r : ℝ} (hr : r < ρ) :
    TendstoUniformlyOn f f₀ l (strip ×ˢ closedBall 0 r) ∧
      TendstoUniformlyOn (fun i q => fderiv ℝ (fun v => f i (q.1, v)) q.2)
        (fun q => fderiv ℝ (fun v => f₀ (q.1, v)) q.2) l (strip ×ˢ closedBall 0 r) := by
  have hball : ∀ q ∈ (strip ×ˢ closedBall (0 : Fin d → ℂ) r : Set ((ℝ × ℝ) × (Fin d → ℂ))),
      q ∈ V := fun q hq =>
    h.subset_source ⟨hq.1, closedBall_subset_ball hr hq.2⟩
  set K : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall 0 r with hK
  have hKs : K ⊆ overStrip V := fun q hq => ⟨hball q ⟨⟨hq.1.1, trivial⟩, hq.2⟩, hq.1.1⟩
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hpartial : ∀ g : (ℝ × ℝ) × (Fin d → ℂ) → F, ContDiffOn ℝ ∞ g (overStrip V) →
      (∀ q ∈ V, g q = g (clampTime R q)) →
      ∀ q ∈ (strip ×ˢ closedBall 0 r : Set ((ℝ × ℝ) × (Fin d → ℂ))),
        fderiv ℝ (fun v => g (q.1, v)) q.2 =
          ((continuousMultilinearCurryFin1 ℝ ((ℝ × ℝ) × (Fin d → ℂ)) F)
            (iteratedFDerivWithin ℝ 1 g (overStrip V) (clampTime R q))).comp
              (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
    intro g hg hgc q hq
    have hc := hKs (clampTime_mem h.time_nonneg hq)
    have he : (fun v => g (q.1, v)) =ᶠ[𝓝 q.2] fun v => g ((clampTime R q).1, v) :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (h.isOpen_source.mem_nhds (hball q hq))).mono fun v hv => hgc _ hv
    rw [he.fderiv_eq]
    have hd := ((hg.differentiableOn (by simp)) _ hc).hasFDerivWithinAt.comp q.2
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (clampTime R q).1 q.2).hasFDerivWithinAt
        (s := {v | ((clampTime R q).1, v) ∈ V})) fun v hv => ⟨hv, hc.2⟩
    refine ((hd.hasFDerivAt ((h.isOpen_source.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hc.1)).fderiv).trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [comp_apply, continuousMultilinearCurryFin1_apply,
      iteratedFDerivWithin_one_apply ((uniqueDiffOn_overStrip h.isOpen_source) _ hc), Fin.snoc]
    rfl
  constructor
  · have h0 := (continuousMultilinearCurryFin0 ℝ ((ℝ × ℝ) × (Fin d → ℂ))
      F).toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
      (hconv K hKc hKs 0)
    have key : ∀ g : (ℝ × ℝ) × (Fin d → ℂ) → F, (∀ q ∈ V, g q = g (clampTime R q)) →
        EqOn g (fun q => continuousMultilinearCurryFin0 ℝ ((ℝ × ℝ) × (Fin d → ℂ)) F
          (iteratedFDerivWithin ℝ 0 g (overStrip V) (clampTime R q)))
          (strip ×ˢ closedBall 0 r) := fun g hgc q hq => by
      rw [hgc q (hball q hq)]
      simp
    exact (((h0.comp (clampTime R)).mono fun q hq => clampTime_mem h.time_nonneg hq).congr
      (Eventually.of_forall fun i => (key (f i) (hfc i)).symm)).congr_right
        (key f₀ hf₀c).symm
  · have h1 := ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((ℝ × ℝ) × (Fin d → ℂ)) F).flip
        (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).comp (continuousMultilinearCurryFin1 ℝ
          ((ℝ × ℝ) × (Fin d → ℂ)) F).toContinuousLinearEquiv.toContinuousLinearMap
      |>.uniformContinuous.comp_tendstoUniformlyOn (hconv K hKc hKs 1)
    exact (((h1.comp (clampTime R)).mono fun q hq => clampTime_mem h.time_nonneg hq).congr
      (Eventually.of_forall fun i q hq => (hpartial (f i) (hf i) (hfc i) q hq).symm)).congr_right
        fun q hq => (hpartial f₀ hf₀ hf₀c q hq).symm

variable {ι : Type*} {l : Filter ι} {J : ι → PathSpace.Family (Fin d → ℂ) X}
  {J₀ : PathSpace.Family (Fin d → ℂ) X}

/-- **Continuity of the coefficient of `∂ξ/∂t`.**  It and its derivative in the fibre converge
uniformly on the strip times a smaller closed ball. -/
theorem IsDiscChart.tendstoUniformlyOn_chartA (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀)) {r : ℝ} (hr : r < ρ) :
    TendstoUniformlyOn (fun i => chartA Φ (J i)) (chartA Φ J₀) l (strip ×ˢ closedBall 0 r) ∧
      TendstoUniformlyOn (fun i q => fderiv ℝ (fun v => chartA Φ (J i) (q.1, v)) q.2)
        (fun q => fderiv ℝ (fun v => chartA Φ J₀ (q.1, v)) q.2) l (strip ×ˢ closedBall 0 r) :=
  h.tendstoUniformlyOn_of_clampTime
    (fun i => (contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible (hJ i)).1)
    (contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ₀).1
    (fun i _ hq => h.chartA_clampTime (J i) hq) (fun _ hq => h.chartA_clampTime J₀ hq)
    (fun _ hK hKV k => tendstoUniformlyOn_iteratedFDerivWithin_chartA h.isOpen_source
      h.contMDiffOn h.isInvertible hJ hJ₀ ht hK hKV k) hr

/-- **Continuity of the term of order zero.**  It and its derivative in the fibre converge
uniformly on the strip times a smaller closed ball. -/
theorem IsDiscChart.tendstoUniformlyOn_chartB (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀)) {r : ℝ} (hr : r < ρ) :
    TendstoUniformlyOn (fun i => chartB Φ (J i)) (chartB Φ J₀) l (strip ×ˢ closedBall 0 r) ∧
      TendstoUniformlyOn (fun i q => fderiv ℝ (fun v => chartB Φ (J i) (q.1, v)) q.2)
        (fun q => fderiv ℝ (fun v => chartB Φ J₀ (q.1, v)) q.2) l (strip ×ˢ closedBall 0 r) :=
  h.tendstoUniformlyOn_of_clampTime
    (fun i => (contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible (hJ i)).2)
    (contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ₀).2
    (fun i _ hq => h.chartB_clampTime (J i) hq) (fun _ hq => h.chartB_clampTime J₀ hq)
    (fun _ hK hKV k => tendstoUniformlyOn_iteratedFDerivWithin_chartB h.isOpen_source
      h.contMDiffOn h.isInvertible hJ hJ₀ ht hK hKV k) hr

/-- **Continuity of the equation in the path.**  At paths near `J₀` the coefficients of the
equation, that of order zero with its derivative in the value, are uniformly close to those at
`J₀`; the hypothesis of `tendsto_section_of_stripMap_eq_zero`. -/
theorem IsDiscChart.eventually_chart_close {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : P) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀)) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖chartLead Φ (fun _ : P => J i) p (c, v) - chartLead Φ (fun _ => J₀) p (c, v)‖ ≤ ε ∧
        ‖chartZero Φ (fun _ : P => J i) p (c, 0) - chartZero Φ (fun _ => J₀) p (c, 0)‖ ≤ ε ∧
        ‖fderiv ℝ (fun v => chartZero Φ (fun _ : P => J i) p (c, v)) v -
          fderiv ℝ (fun v => chartZero Φ (fun _ => J₀) p (c, v)) v‖ ≤ ε := by
  obtain ⟨ha, -⟩ := h.tendstoUniformlyOn_chartA hJ hJ₀ ht hr
  obtain ⟨hb, hb'⟩ := h.tendstoUniformlyOn_chartB hJ hJ₀ ht hr
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 ha ε hε, Metric.tendstoUniformlyOn_iff.1 hb ε hε,
    Metric.tendstoUniformlyOn_iff.1 hb' ε hε] with i h₁ h₂ h₃ p hp v hv
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_sub_rev, ← dist_eq_norm]
  exacts [(h₁ (p, v) ⟨hp, hv⟩).le, (h₂ (p, 0) ⟨hp, mem_closedBall_self hr₀⟩).le,
    (h₃ (p, v) ⟨hp, hv⟩).le]

end DiscChart

end FloerAnalysis.TR
