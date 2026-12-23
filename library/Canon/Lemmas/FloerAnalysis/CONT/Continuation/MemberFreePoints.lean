/-
Points where a disc of a joining family moves.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FloerAnalysis.TR.Perturbation

/-!
# Points where a disc of a joining family moves

A smooth solution on the open strip of the equation of a family of paths that depends on the
time, constant on an open set, is constant: in a chart it then satisfies a linear equation of
Cauchy-Riemann type exactly, and unique continuation applies.  So a non-constant disc of a
joining family has in every non-empty open subset of the strip an open set of points at which
its derivative in the time does not vanish.

## Main results

* `FloerAnalysis.Continuation.chart_equation`: the equation in a chart of the manifold.
* `FloerAnalysis.Continuation.eqOn_of_eventually_eq`: unique continuation.
* `FloerAnalysis.Continuation.exists_isOpen_flatDeriv_ne_zero`: the moving points.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (EndomorphismPath)
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.GLUB (flatPath flatDeriv)

noncomputable section

namespace FloerAnalysis.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ} {f : ℝ × ℝ → X}

/-- The derivative in a chart is the image of the derivative. -/
theorem fderiv_chart_eq_flatDeriv {p : ℝ × ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p)
    {x₀ : X} (hx : f p ∈ (chartAt E x₀).source) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p v =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p))
        (flatDeriv f p v) := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) p
    (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hx) hf
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- A solution of the equation of the paths satisfies in a chart the equation of their
coefficients. -/
theorem chart_equation {p : ℝ × ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p)
    (heq : flatDeriv f p (1, 0) + flatPath (K p.2) p.1 (f p) (flatDeriv f p (0, 1)) = 0)
    {x₀ : X} (hx : f p ∈ (chartAt E x₀).source) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (1, 0) +
      coefficients (K p.2) x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (f p))
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (0, 1)) = 0 := by
  set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p)
  have hco : coefficients (K p.2) x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (f p))
      (L (flatDeriv f p (0, 1))) =
        L (flatPath (K p.2) p.1 (f p) (flatDeriv f p (0, 1))) := by
    have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (f p)) = f p :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (f p)))
        (K p.2 p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (f p)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
            (extChartAt 𝓘(ℝ, E) x₀ (f p)) (L (flatDeriv f p (0, 1))))) = _
    rw [hs]
    exact congrArg (fun w => L (flatPath (K p.2) p.1 (f p) w))
      (ContinuousLinearMap.ext_iff.1 (mfderiv_extChartAt_symm_comp hx) _)
  rw [fderiv_chart_eq_flatDeriv hf hx, fderiv_chart_eq_flatDeriv hf hx, hco]
  exact (map_add L _ _).symm.trans ((congrArg L heq).trans (map_zero L))

variable [FiniteDimensional ℝ E] [T2Space X]

/-- A solution of the equation of a joining family that is constant near a point of the open
strip is constant. -/
theorem eqOn_of_eventually_eq (h : IsPathJoining K J₀ J₁ T)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f openStrip)
    (heq : ∀ p ∈ openStrip,
      flatDeriv f p (1, 0) + flatPath (K p.2) p.1 (f p) (flatDeriv f p (0, 1)) = 0)
    {a : X} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ openStrip) (h0 : f =ᶠ[𝓝 z₀] fun _ => a) :
    EqOn f (fun _ => a) openStrip := by
  set Z : Set (ℝ × ℝ) := {q | f =ᶠ[𝓝 q] fun _ => a} with hZ
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun q hq => eventually_eventually_nhds.2 hq
  suffices hall : openStrip ⊆ Z from fun q hq => (hall hq).eq_of_nhds
  refine isPreconnected_openStrip.subset_of_closure_inter_subset hZo ⟨z₀, hz₀, h0⟩ ?_
  rintro z ⟨hzc, hz⟩
  have hc : ContinuousAt f z := (hsm.contMDiffAt (isOpen_openStrip.mem_nhds hz)).continuousAt
  have hza : f z = a := by
    by_contra hne
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 hzc _ (hc.eventually_ne hne)
    exact hq (show f =ᶠ[𝓝 q] fun _ => a from hq').eq_of_nhds
  set c := extChartAt 𝓘(ℝ, E) a with hcdef
  have hsrc : f z ∈ c.source := by
    rw [hza]
    exact mem_extChartAt_source a
  have hev₀ : ∀ᶠ q in 𝓝 z, q ∈ openStrip ∧ f q ∈ c.source :=
    (isOpen_openStrip.eventually_mem hz).and
      (hc.eventually ((isOpen_extChartAt_source a).eventually_mem hsrc))
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hev₀
  have hd : ∀ q ∈ N, ContDiffAt ℝ ∞ (fun q => c (f q)) q := fun q hq =>
    ((contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (hN q hq).2)).comp q
      (hsm.contMDiffAt (isOpen_openStrip.mem_nhds (hN q hq).1))).contDiffAt
  have hev := eventually_zero_of_dbar_le_prod (z := z) (C := 0)
    (J := fun q => coefficients (K q.2) a (q.1, c (f q))) (w := fun q => c (f q) - c a)
    ?_ ?_ ?_ ?_ ?_
  · refine (hev.and (hNo.eventually_mem hzN)).mono fun q hq => ?_
    exact c.injOn (hN q hq.2).2 (mem_extChartAt_source a) (sub_eq_zero.1 hq.1)
  · filter_upwards [hNo.eventually_mem hzN] with q hq
    have hU : IsOpen ((univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ c.target)) :=
      isOpen_univ.prod (isOpen_Ioo.prod (isOpen_extChartAt_target a))
    have hmem : (q.2, (q.1, c (f q))) ∈ (univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ c.target) :=
      ⟨mem_univ _, (hN q hq).1.1, c.map_source (hN q hq).2⟩
    exact ((((h.contDiffOn a).mono (prod_mono Subset.rfl
      (prod_mono Ioo_subset_Icc_self Subset.rfl))).contDiffAt (hU.mem_nhds hmem)).comp q
        (contDiffAt_snd.prodMk (contDiffAt_fst.prodMk (hd q hq)))).of_le
          (WithTop.coe_le_coe.2 le_top)
  · filter_upwards [hNo.eventually_mem hzN] with q hq v
    exact TorusChart.coefficients_sq ((h.isPath q.2).1 q.1 (Ioo_subset_Icc_self (hN q hq).1.1))
      (c.map_source (hN q hq).2) v
  · exact mem_of_superset (hNo.mem_nhds hzN) fun q hq =>
      ((hd q hq).sub contDiffAt_const).of_le (WithTop.coe_le_coe.2 le_top)
  · filter_upwards [hNo.eventually_mem hzN] with q hq
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f q :=
      (hsm.contMDiffAt (isOpen_openStrip.mem_nhds (hN q hq).1)).mdifferentiableAt (by simp)
    rw [fderiv_sub_const, chart_equation hmd (heq q (hN q hq).1)
      (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (hN q hq).2)]
    simp
  · refine closure_mono ?_ (hNo.inter_closure ⟨hzN, hzc⟩)
    refine interior_maximal (fun q hq => ?_) (hNo.inter hZo)
    show c (f q) - c a = 0
    rw [(show f =ᶠ[𝓝 q] fun _ => a from hq.2).eq_of_nhds, sub_self]

/-- A non-constant solution on the strip of the equation of a joining family has in every
non-empty open subset an open set of points where its derivative in the time is not zero. -/
theorem exists_isOpen_flatDeriv_ne_zero (h : IsPathJoining K J₀ J₁ T)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f openStrip)
    (heq : ∀ p ∈ openStrip,
      flatDeriv f p (1, 0) + flatPath (K p.2) p.1 (f p) (flatDeriv f p (0, 1)) = 0)
    (hne : ∀ a, ∃ p ∈ openStrip, f p ≠ a) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hSs : S ⊆ openStrip) (hS0 : S.Nonempty) :
    ∃ U ⊆ S, IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, flatDeriv (E := E) f p (0, 1) ≠ 0 := by
  have hmd : ∀ p ∈ openStrip, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p := fun p hp =>
    (hsm.contMDiffAt (isOpen_openStrip.mem_nhds hp)).mdifferentiableAt (by simp)
  have hsrc : ∀ {z : ℝ × ℝ}, z ∈ openStrip → ∀ᶠ q in 𝓝 z, q ∈ S → q ∈ openStrip ∧
      f q ∈ (chartAt E (f z)).source ∧
      ContDiffAt ℝ 1 (fun q => extChartAt 𝓘(ℝ, E) (f z) (f q)) q := fun {z} hz => by
    have hc : ContinuousAt f z := (hsm.contMDiffAt (isOpen_openStrip.mem_nhds hz)).continuousAt
    filter_upwards [hc.preimage_mem_nhds ((chartAt E (f z)).open_source.mem_nhds
      (mem_chart_source E (f z)))] with q hq hqS
    exact ⟨hSs hqS, hq, (((contMDiffAt_extChartAt' hq).comp q
      (hsm.contMDiffAt (isOpen_openStrip.mem_nhds (hSs hqS)))).contDiffAt).of_le
        (WithTop.coe_le_coe.2 le_top)⟩
  obtain ⟨z, hzS, hz⟩ : ∃ z ∈ S, flatDeriv (E := E) f z (0, 1) ≠ 0 := by
    by_contra! hall
    obtain ⟨z, hzS⟩ := hS0
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hsrc (hSs hzS)).and (hS.eventually_mem hzS))
    set c := extChartAt 𝓘(ℝ, E) (f z) with hc
    have hd0 : ∀ q ∈ ball z r, fderiv ℝ (fun q => c (f q)) q = 0 := fun q hq => by
      obtain ⟨hq', hqS⟩ := hball q hq
      have h1 : flatDeriv (E := E) f q (1, 0) = 0 := by
        simpa [hall q hqS] using heq q (hSs hqS)
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : flatDeriv (E := E) f q v = 0 := by
        rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add,
          map_smul, map_smul, h1, hall q hqS, smul_zero, smul_zero, add_zero]
      rw [fderiv_chart_eq_flatDeriv (hmd q (hSs hqS)) (hq' hqS).2.1, hv]
      exact map_zero _
    obtain ⟨p, hp, hpz⟩ := hne (f z)
    refine hpz (eqOn_of_eventually_eq h hsm heq (hSs hzS) ?_ hp)
    filter_upwards [ball_mem_nhds z hr] with q hq
    refine c.injOn ?_ (mem_extChartAt_source _) ((convex_ball z r).is_const_of_fderivWithin_eq_zero
      (fun q hq => ((hball q hq).1 (hball q hq).2).2.2.differentiableAt one_ne_zero
        |>.differentiableWithinAt) (fun q hq => ?_) hq (mem_ball_self hr))
    · rw [hc, extChartAt_source]
      exact ((hball q hq).1 (hball q hq).2).2.1
    · rw [fderivWithin_of_isOpen isOpen_ball hq]
      exact hd0 q hq
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1
    ((hsrc (hSs hzS)).and (hS.eventually_mem hzS))
  have hcd : ContinuousOn (fun q => fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) (f z) (f q)) q (0, 1))
      N := fun q hq => ((((hN q hq).1 (hN q hq).2).2.2.fderiv_right (m := 0) le_rfl).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
  refine ⟨N ∩ (fun q => fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) (f z) (f q)) q (0, 1)) ⁻¹' {0}ᶜ,
    fun q hq => (hN q hq.1).2, hcd.isOpen_inter_preimage hNo isOpen_compl_singleton, ⟨z, hzN, ?_⟩,
    fun q hq h0 => hq.2 ?_⟩
  · simp only [mem_preimage, mem_compl_iff, mem_singleton_iff,
      fderiv_chart_eq_flatDeriv (hmd z (hSs hzS)) (mem_chart_source E (f z))]
    exact fun h0 => hz ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E))
      (mem_extChartAt_source (f z))).injective (h0.trans (map_zero _).symm))
  · simp only [mem_singleton_iff,
      fderiv_chart_eq_flatDeriv (hmd q (hSs (hN q hq.1).2)) ((hN q hq.1).1 (hN q hq.1).2).2.1, h0]
    exact map_zero _

end FloerAnalysis.Continuation
