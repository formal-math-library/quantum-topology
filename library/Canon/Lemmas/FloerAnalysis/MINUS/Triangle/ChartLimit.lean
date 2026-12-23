/-
Limits of solutions on a part of the strip, ends of such solutions, and limits of their translates.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.StripChain
import Canon.Lemmas.FloerAnalysis.TRI.SolutionLimit

/-!
# Limits of solutions in the chart of an end

Solutions of bounded Dirichlet integral on an open part `D` of the strip, of structures that
converge there, have a subsequence that converges off finitely many points of concentration to a
solution on all of `D`.  Where `D` contains an end of the strip, a solution of finite energy has a
common point of the two boundary sets as its limit there, and translates of solutions that follow
one path in bands, by times deep in them, subconverge off finitely many points to a solution of
that path.

## Main results

* `FloerAnalysis.IsStripTarget.exists_subseq_removed_on`: the subsequence on a part of the strip.
* `FloerAnalysis.IsStripTarget.exists_end_of_finite`: the end of one solution of finite energy.
* `FloerAnalysis.IsStripTarget.exists_subseq_translate_limit`: the translates in bands.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Where the derivatives converge uniformly near a point to continuous ones, small squares about
the point carry little of the Dirichlet integral. -/
theorem exists_eventually_squareIntegral_le {f : ℕ → ℝ × ℝ → W} {g : ℝ × ℝ → W}
    {s : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ s) (hs : s ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] z)
    (hder : TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ univ)) atTop s)
    (hg : ContinuousWithinAt (fun y => ‖fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ univ) y‖) s z)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ᶠ n in atTop, squareIntegral (f n) z r ≤ ENNReal.ofReal η := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set M := ‖fderivWithin ℝ g S z‖ + 2 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨t, ht, hev⟩ := hder {p | dist p.1 p.2 < 1} (dist_mem_uniformity one_pos) z hz
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsWithin_iff.1 (nhdsWithin_le_of_mem hs
    (inter_mem ht (hg.eventually_lt_const (lt_add_one ‖fderivWithin ℝ g S z‖))))
  set r := min (ε / 2) (min 1 (η / (4 * M ^ 2))) with hr
  have hr0 : 0 < r := lt_min (half_pos hε) (lt_min one_pos (by positivity))
  refine ⟨r, hr0, hev.mono fun n hn => ?_⟩
  have hbd : ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z r,
      ENNReal.ofReal (‖fderiv ℝ (f n) y‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := fun y hy => by
    obtain ⟨hyt, hyg⟩ := hsub ⟨mem_ball.2 ((mem_closedBall.1 hy.2).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))), Ioo_subset_Icc_self hy.1.1, mem_univ _⟩
    have h1 : dist (fderivWithin ℝ g S y) (fderivWithin ℝ (f n) S y) < 1 := hn y hyt
    rw [← fderivWithin_of_mem_nhds (f := f n) (Icc_prod_univ_mem_nhds hy.1)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have h2 : ‖fderivWithin ℝ g S y‖ < ‖fderivWithin ℝ g S z‖ + 1 := hyg
    rw [dist_comm, dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (fderivWithin ℝ (f n) S y) (fderivWithin ℝ g S y)]
  calc squareIntegral (f n) z r
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r, ENNReal.ofReal (M ^ 2) :=
        setLIntegral_mono' ((measurableSet_Ioo.prod MeasurableSet.univ).inter
          measurableSet_closedBall) hbd
    _ ≤ ENNReal.ofReal (M ^ 2) * volume (closedBall z r) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono inter_subset_right) _
    _ ≤ ENNReal.ofReal η := by
        rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_closedBall, Real.volume_closedBall,
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (sq_nonneg M)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : r ≤ η / (4 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {F : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

namespace IsStripTarget

/-- **Limits on a part of the strip with the singularities removed.**  Let solutions for members
of a family, converging on an open part `D` of the strip to a member, live on domains that contain,
eventually, a square about each point of `D`.  With bounded Dirichlet integral they have a
subsequence that converges off finitely many points of concentration to a solution of that member
on all of `D`; near the other points no amount concentrates. -/
theorem exists_subseq_removed_on (T : IsStripTarget (E := E) T₀ T₁ e) {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hinf : (D ∩ Icc (0 : ℝ) 1 ×ˢ univ).Infinite) (hF : IsStructureFamily T₀ T₁ F)
    {m : ℕ → ι} {m' : ι}
    (hlim : ∀ (x : X), ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (m p.1)) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) (F m') (z, y))))
    {v : ℕ → ℝ × ℝ → X} {D' : ℕ → Set (ℝ × ℝ)}
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (m n)) (D' n) (v n))
    (hexh : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D' n)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) :
    ∃ (q : ℝ) (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), 0 < q ∧ StrictMono ψ ∧
      B.Finite ∧ B ⊆ D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∧ IsStripSolution T₀ T₁ (F m') D w ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ v (ψ n)) (e ∘ w) atTop
        ((D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B) ∧
      TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ v (ψ n)) (Icc (0 : ℝ) 1 ×ˢ univ))
        (fderivWithin ℝ (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        ((D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B) ∧
      (∀ z ∈ B, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (e ∘ v (ψ n)) z r) ∧
      (∀ z ∈ (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B, ∀ η > 0, ∃ r > 0,
        ∀ᶠ n in atTop, squareIntegral (e ∘ v (ψ n)) z r ≤ ENNReal.ofReal η) ∧
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨z₀, hz₀⟩ := hinf.nonempty
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on T hF
  -- the structures, made constant outside `D`
  let G : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    fun i z => if z ∈ D then F i z else F i z₀
  have hGsol : ∀ n, IsStripSolution T₀ T₁ (G (m n)) (D' n ∩ D) (v n) := fun n =>
    ⟨(hv n).isOpen.inter hD, (hv n).contMDiffOn.mono fun z hz => ⟨hz.1.1, hz.2⟩, fun z hz => by
      simp only [G, if_pos hz.1.2]
      exact (hv n).equation z ⟨hz.1.1, hz.2⟩, fun t ht => (hv n).edge_zero t ht.1,
      fun t ht => (hv n).edge_one t ht.1⟩
  have hGlim : ∀ (x : X), ∀ z ∈ S, ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (G (m p.1)) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) (G m') (z, y))) := fun x z hz y hy => by
    by_cases hzD : z ∈ D
    · have h := hlim x z ⟨hzD, hz⟩ y hy
      simp only [chartCoeff, G, if_pos hzD] at h ⊢
      exact h
    · have h := hlim x z₀ hz₀ y hy
      simp only [chartCoeff, G, if_neg hzD] at h ⊢
      exact h
  obtain ⟨ψ, B, w, hψ, hBf, hBS, hw, hval, hder, hconc, hwA⟩ := T.exists_subseq_punctured_on
    (J := fun n => G (m n)) (J' := G m') hGlim hGsol hD hinf
    (fun z hz => by
      obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz.1)
      obtain ⟨r', hr', hev⟩ := hexh z hz
      exact ⟨min r r', lt_min hr hr', hev.mono fun n hn => subset_inter
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hn)
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hrD)⟩) hq hA
    fun k r hr => (hbd k r hr).imp fun C hC n z hz =>
      hC (m n) (D' n) (v n) (hv n) z (hz.trans inter_subset_left)
  have hw' : IsStripSolution T₀ T₁ (F m') (D \ B) w :=
    ⟨hw.isOpen, hw.contMDiffOn, fun z hz => by
      have h := hw.equation z hz
      simp only [G, if_pos hz.1.1] at h
      exact h, hw.edge_zero, hw.edge_one⟩
  obtain ⟨w', hw'', hww⟩ := exists_solution_eqOn_sdiff hD (fun D' z u hD' _ hz hu hu' => by
    obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds (show z ∈ D from
      ‹D' ⊆ D› hz.1))
    exact hu.exists_isStripSolution_update T hF hD' hz isCompact_univ (fun _ _ => mem_univ _) hr
      ((lintegral_mono_set (inter_subset_inter_right _ hrD)).trans_lt hu'.lt_top).ne)
    hBf hBS hw' (hwA.trans_lt ENNReal.ofReal_lt_top).ne
  set s := (D ∩ S) \ B with hs
  have hBo : IsOpen (D \ B) := hD.sdiff hBf.isClosed
  have hev : ∀ z ∈ D \ B, e ∘ w =ᶠ[𝓝 z] e ∘ w' := fun z hz =>
    eventually_of_mem (hBo.mem_nhds hz) fun p hp => congrArg e (hww hp)
  have hmem : ∀ {z}, z ∈ s → z ∈ D \ B := fun h => ⟨h.1.1, h.2⟩
  have hval' : TendstoLocallyUniformlyOn (fun n => e ∘ v (ψ n)) (e ∘ w') atTop s :=
    hval.congr_right fun z hz => (hev z (hmem hz)).eq_of_nhds
  have hder' : TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ v (ψ n)) S)
      (fderivWithin ℝ (e ∘ w') S) atTop s :=
    hder.congr_right fun z hz => ((hev z (hmem hz)).filter_mono nhdsWithin_le_nhds).fderivWithin_eq
      (hev z (hmem hz)).eq_of_nhds
  refine ⟨q, ψ, B ∩ D, w', hq, hψ, hBf.inter_of_left _, fun z hz => ⟨hz.2, hBS hz.1⟩, hw'',
    ?_, ?_, fun z hz => hconc z hz.1, fun z hz η hη => ?_, le_of_eq_of_le ?_ hwA⟩
  · exact hval'.mono fun z hz => ⟨hz.1, fun h => hz.2 ⟨h, hz.1.1⟩⟩
  · exact hder'.mono fun z hz => ⟨hz.1, fun h => hz.2 ⟨h, hz.1.1⟩⟩
  · have hzs : z ∈ s := ⟨hz.1, fun h => hz.2 ⟨h, hz.1.1⟩⟩
    refine exists_eventually_squareIntegral_le hzs ?_ hder' ?_ hη
    · refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hBo.mem_nhds (hmem hzs)))
        self_mem_nhdsWithin) fun p hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩
    · exact ((continuousOn_norm_fderivWithin_inter uniqueDiffOn_Icc_prod_univ hD
        ((hw''.contDiffOn_embedding T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))) z
          ⟨hz.1.2, hz.1.1⟩).mono fun p hp => ⟨hp.1.2, hp.1.1⟩
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        hD.measurableSet), compl_mem_ae_iff.2 ((Measure.restrict_apply_le _ B).trans_eq
        (hBf.measure_zero (volume.prod volume)) |>.antisymm bot_le)] with z hz hzB
    rw [(hev z ⟨hz.2, hzB⟩).fderiv_eq]

omit [FiniteDimensional ℝ W] in
/-- **The end of a solution of finite energy.**  Where the domain contains an end of the strip, a
solution for a member of a family with finite Dirichlet integral there converges at that end to a
common point of the two boundary sets. -/
theorem exists_end_of_finite (T : IsStripTarget (E := E) T₀ T₁ e) (hF : IsStructureFamily T₀ T₁ F)
    {i : ι} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (hv : IsStripSolution T₀ T₁ (F i) D v) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ D)
    (hfin : dirichletIntegral (e ∘ v) (halfLine σ R) ≠ ⊤) :
    ∃ p ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (v z)) (e p) < ε := by
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on T hF
  choose C hC using fun k (r : {r : ℝ // 0 < r}) => hbd k r.1 r.2
  obtain ⟨R₁, hR₁, htail⟩ := exists_dirichletIntegral_tail_lt hfin (ENNReal.ofReal_pos.2 hq)
  set D' := D ∩ {z : ℝ × ℝ | R₁ < σ * z.2}
  have hD' : IsOpen D' :=
    hv.isOpen.inter (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hv' : IsStripSolution T₀ T₁ (F i) D' v :=
    ⟨hD', hv.contMDiffOn.mono fun z hz => ⟨hz.1.1, hz.2⟩,
      fun z hz => hv.equation z ⟨hz.1.1, hz.2⟩, fun t ht => hv.edge_zero t ht.1,
      fun t ht => hv.edge_one t ht.1⟩
  refine exists_end_of_solution T hD' hv'
    (C := fun r k => if hr : 0 < r then C k ⟨r, hr⟩ else 0) (fun r hr k z hz hball => ?_) hσ
    (R := R₁ + 2) (fun z hz hle y hy => ⟨hwin z hz (by linarith) hy, ?_⟩)
    (ne_top_of_le_ne_top htail.ne_top (lintegral_mono_set (prod_mono subset_rfl
      fun t (ht : R₁ + 2 ≤ σ * t) => show R₁ ≤ σ * t by linarith)))
  · rw [dif_pos hr]
    refine hC k ⟨r, hr⟩ i D' v hv' z hball (lt_of_le_of_lt ?_ htail) z
      ⟨hz, mem_closedBall_self (by linarith)⟩
    exact lintegral_mono_set fun p hp =>
      ⟨hp.1.1, show R₁ ≤ σ * p.2 from le_of_lt (hball hp.2).2⟩
  · have h : |y.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hy)
    rw [abs_le] at h
    show R₁ < σ * y.2
    rcases hσ with rfl | rfl <;> linarith

/-- **Translates in bands.**  Let solutions follow one path in bands `L n ≤ t ≤ U n` of the strip
and have bounded Dirichlet integral.  Their translates by times whose distances to the two ends of
the bands tend to infinity have a subsequence with a punctured limit that solves the equation of
the path on the whole strip. -/
theorem exists_subseq_translate_limit (T : IsStripTarget (E := E) T₀ T₁ e)
    {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1) {D : ℕ → Set (ℝ × ℝ)}
    {L U : ℕ → ℝ}
    (hwin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc (L n) (U n) →
      closedBall z 1 ⊆ D n)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D n) (v n))
    (hJ : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc (L n) (U n) → J n z = P z.1)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) {q : ℝ} (hq : 0 < q)
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ (_ : Unit) D v,
      IsStripSolution T₀ T₁ (fun z : ℝ × ℝ => P z.1) D v →
      ∀ z, closedBall z r ⊆ D → squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {τ : ℕ → ℝ} (hτL : Tendsto (fun n => τ n - L n) atTop atTop)
    (hτU : Tendsto (fun n => U n - τ n) atTop atTop) :
    ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧
      IsStripSolution T₀ T₁ (fun z => P z.1) univ w ∧
      dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A ∧
      IsPuncturedLimit (fun k z => e (v (ψ k) (z.1, z.2 + τ (ψ k)))) q B (e ∘ w) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set u : ℕ → ℝ × ℝ → X := fun n z => v n (z.1, z.2 + τ n) with hu
  set D' : ℕ → Set (ℝ × ℝ) := fun n =>
    (fun z => z + ((0 : ℝ), τ n)) ⁻¹' D n ∩
      ({z | L n < z.2 + τ n} ∩ {z | z.2 + τ n < U n}) with hD'
  have hsol : ∀ n, IsStripSolution T₀ T₁ (fun z => P z.1) (D' n) (u n) := fun n => by
    have h := (hv n).translate_preimage (τ n)
    have hfun : (fun z => v n (z + ((0 : ℝ), τ n))) = u n :=
      funext fun z => congrArg (v n) (Prod.ext (by simp) rfl)
    rw [hfun] at h
    refine ⟨h.isOpen.inter ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt (by fun_prop) continuous_const)),
      h.contMDiffOn.mono fun z hz => ⟨hz.1.1, hz.2⟩, fun z hz => ?_,
      fun t ht => h.edge_zero t ht.1, fun t ht => h.edge_one t ht.1⟩
    have heq := h.equation z ⟨hz.1.1, hz.2⟩
    have hlo : L n < z.2 + τ n := hz.1.2.1
    have hhi : z.2 + τ n < U n := hz.1.2.2
    rw [hJ n (z + (0, τ n)) ⟨by simpa using Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
      (by simpa using And.intro hlo.le hhi.le)] at heq
    simpa using heq
  have hAu : ∀ n, dirichletIntegral (e ∘ u n) univ ≤ ENNReal.ofReal A := fun n =>
    (dirichletIntegral_shift (e ∘ v n) (τ n) univ).trans_le
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA n))
  have hlimP : ∀ (x : X), ∀ z ∈ S, ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y))) := fun x z hz y hy =>
    have hc := (hP.continuousOn_chartCoeff () (IsManifold.chart_mem_maximalAtlas x)).comp
      (f := fun y : E => (z, y)) (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hz, hy⟩
    ((hc.continuousAt ((chartAt E x).open_target.mem_nhds hy)).tendsto).comp tendsto_snd
  obtain ⟨ψ, B, w, hψ, hBf, hBS, hw, hval, hder, hconc, hwA⟩ := T.exists_subseq_punctured_on
    (J := fun _ z => P z.1) (J' := fun z => P z.1) hlimP hsol isOpen_univ
    (by rw [univ_inter]; exact Infinite.prod_right infinite_univ ⟨0, by simp⟩)
    (fun z hz => ⟨1, one_pos, by
      filter_upwards [hτL.eventually_ge_atTop (2 - z.2), hτU.eventually_ge_atTop (2 + z.2)]
        with n hn hn' y hy
      have h : |y.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hy)
      rw [abs_le] at h
      refine ⟨hwin n (z + (0, τ n)) ⟨by simpa using hz.2.1, mem_univ _⟩ ?_ ?_, ?_, ?_⟩
      · constructor <;> simp only [Prod.snd_add] <;> linarith
      · simpa [mem_closedBall, dist_add_right] using hy
      · show L n < y.2 + τ n
        linarith
      · show y.2 + τ n < U n
        linarith⟩) hq hAu
    fun k r hr => (hbd k r hr).imp fun C hC n z hz => hC () (D' n) (u n) (hsol n) z hz
  rw [inter_univ] at hwA
  rw [univ_inter] at hval hder
  rw [← compl_eq_univ_sdiff] at hw
  obtain ⟨w', hw', hww⟩ := exists_solution_eqOn_compl
    (fun D z u hD hz hu hE => hu.exists_isStripSolution_update (i := ()) T hP hD hz isCompact_univ
      (fun _ _ => mem_univ _) one_pos hE) hBf hBS hw
    (hwA.trans_lt ENNReal.ofReal_lt_top).ne
  have hl : IsPuncturedLimit (fun n => e ∘ u (ψ n)) q B (e ∘ w') :=
    IsPuncturedLimit.congr_off ⟨hBf, hBS, hval, hder, hconc⟩ fun z hz => congrArg e (hww hz.2)
  exact ⟨ψ, B, w', hψ, hw', (hl.dirichletIntegral_le_liminf MeasurableSet.univ).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hAu (ψ n))), hl⟩

end IsStripTarget

end FloerAnalysis
