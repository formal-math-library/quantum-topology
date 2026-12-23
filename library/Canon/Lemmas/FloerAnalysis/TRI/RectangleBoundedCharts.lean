/-
The charts of a sequence of holomorphic rectangles of converging height are bounded.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BoundedPiece
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquares
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.VertexChartEnergy

/-!
# The charts of a sequence of rectangles

For heights that converge to a positive number, holomorphic rectangles of a family over rectangles
that have bounded energy and little of it on small squares satisfy the hypotheses of compactness
in the chart of the strip below, between and above the middle vertices and in the exact chart at
each middle vertex: bounded pieces, and bounded ends that carry the paths of the four vertices.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_isBoundedEnd_rectangles`: the charts, when small squares
  carry little energy.
* `FloerAnalysis.MultiAnalyticData.hasSmallRectangleSquares_of_converging`: they do without
  winding about the basepoints.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)

include hJ in
/-- The coefficients of a family over rectangles are continuous along converging parameters. -/
theorem tendsto_chartCoeff_rectangle (x : SymmetricProductSpace D.Surface D.d) {par : ℕ → ℝ × ℂ}
    {par₀ : ℝ × ℂ} (hpar : ∀ n, par n ∈ rectangleDomain) (hpar₀ : par₀ ∈ rectangleDomain)
    (hlim : Tendsto par atTop (𝓝 par₀)) {z : ℝ × ℝ} {f : ℕ → ℝ × ℝ → ℝ × ℂ} {f₀ : ℝ × ℝ → ℝ × ℂ}
    (hf : ∀ n, f n z = par n) (hf₀ : f₀ z = par₀) {y : Fin D.d → ℂ}
    (hy : y ∈ (chartAt (Fin D.d → ℂ) x).target) :
    Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
        chartCoeff (chartAt (Fin D.d → ℂ) x) (fun q => J (f p.1 q)) (z, p.2))
      (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (fun q => J (f₀ q)) (z, y))) := by
  have hsm : ∀ x₀, ContDiffOn ℝ ∞ (fun a : (ℝ × ℂ) × (Fin D.d → ℂ) =>
      PathCoefficients.coefficients (fun _ => J a.1) x₀ (0, a.2))
      (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target) := fun x₀ => by
    simpa using contDiffOn_coefficients_family hJ.smooth x₀
  have e : ∀ (g : ℝ × ℝ → ℝ × ℂ) (y : Fin D.d → ℂ),
      chartCoeff (chartAt (Fin D.d → ℂ) x) (fun q => J (g q)) (z, y) =
        chartCoeff (chartAt (Fin D.d → ℂ) x) (fun _ => J (g z)) ((0, 0), y) := fun g y => by
    rw [chartCoeff_chartAt_parameter J g, chartCoeff_chartAt_parameter J (fun _ => g z)]
  simp only [e, hf, hf₀]
  refine ((continuousOn_chartCoeff_parameter hsm (IsManifold.chart_mem_maximalAtlas x))
    (par₀, y) ⟨hpar₀, hy⟩).tendsto.comp
    (f := fun p : ℕ × (Fin D.d → ℂ) => (par p.1, p.2)) ?_
  refine tendsto_nhdsWithin_iff.2 ⟨(hlim.comp tendsto_fst).prodMk_nhds tendsto_snd, ?_⟩
  exact (tendsto_snd.eventually ((chartAt (Fin D.d → ℂ) x).open_target.eventually_mem hy)).mono
    fun p hp => ⟨hpar _, hp⟩

variable {i j k l : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) (hik : i ≠ k)
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) (h n) (fun z => J (h n, z))
    (diskExtension (u n)))
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
  (hsq : HasSmallRectangleSquares e h (fun n => δ (h n)) u)

include hJ hij hjk hkl hil hik hP hh hh₀ hpos hu hsq he hA in
/-- **The charts of a sequence of rectangles of converging height are bounded.** -/
theorem exists_isBoundedEnd_rectangles :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ τ τ' T A' : ℝ, 0 ≤ τ ∧
      (∀ r ∈ insert h₀ (range h),
        |δ r| + 2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * τ) ∧ r ≤ τ') ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e
        lowerDomain (-1) T A'
        (fun n p => J (h n, discChart 1 (p.1 + p.2 * I)))
        (fun p => J (h₀, discChart 1 (p.1 + p.2 * I))) (P 0)
        (fun n => cornerForm 1 (diskExtension (u n))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve k)) (torus (range ∘ D.curve j)) e
        (endDomain τ) (-1) T A'
        (fun n p => J (h n, vertexChart 0 0 (p.1 + p.2 * I)))
        (fun p => J (h₀, vertexChart 0 0 (p.1 + p.2 * I))) (P 1)
        (fun n => vertexForm 0 0 (diskExtension (u n))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve k)) e
        (endDomain τ) (-1) T A'
        (fun n p => J (h n, vertexChart (h n) (δ (h n)) (p.1 + p.2 * I)))
        (fun p => J (h₀, vertexChart h₀ (δ h₀) (p.1 + p.2 * I))) (P 2)
        (fun n => vertexForm (h n) (δ (h n)) (diskExtension (u n))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e
        (aboveDomain τ') 1 T A'
        (fun n p => J (h n, discChart 1 (p.1 + p.2 * I)))
        (fun p => J (h₀, discChart 1 (p.1 + p.2 * I))) (P 3)
        (fun n => cornerForm 1 (diskExtension (u n))) ∧
      (∀ b, 0 < b → b < h₀ → ∃ M, IsBoundedPiece (E := Fin D.d → ℂ)
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve i)) e (middleDomain b)
        (fun n p => J (h (n + M), discChart 1 (p.1 + p.2 * I)))
        (fun p => J (h₀, discChart 1 (p.1 + p.2 * I)))
        fun n => cornerForm 1 (diskExtension (u (n + M)))) ∧
      ∀ b, h₀ < b → ∃ M, IsBoundedPiece (E := Fin D.d → ℂ)
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e (aboveDomain b)
        (fun n p => J (h (n + M), discChart 1 (p.1 + p.2 * I)))
        (fun p => J (h₀, discChart 1 (p.1 + p.2 * I)))
        fun n => cornerForm 1 (diskExtension (u (n + M))) := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  -- one compact interval of heights
  obtain ⟨a, ha, b₁, hab, hIcc⟩ : ∃ a, 0 < a ∧ ∃ b₁, a < b₁ ∧ insert h₀ (range h) ⊆ Icc a b₁ := by
    have hK := hh.isCompact_insert_range
    obtain ⟨a, ha, hamin⟩ := hK.exists_isLeast (insert_nonempty _ _)
    obtain ⟨b₁, -, hbmax⟩ := hK.exists_isGreatest (insert_nonempty _ _)
    have ha0 : 0 < a := by
      rcases ha with rfl | ⟨n, rfl⟩
      exacts [hh₀, hpos n]
    exact ⟨a, ha0, max b₁ a + 1, by linarith [le_max_right b₁ a],
      fun x hx => ⟨hamin hx, by linarith [hbmax hx, le_max_left b₁ a]⟩⟩
  have hh₀I := hIcc (mem_insert h₀ _)
  have hhI : ∀ n, h n ∈ Icc a b₁ := fun n => hIcc (mem_insert_of_mem _ (mem_range_self n))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b₁)).exists_bound_of_continuousOn
    (hJ.shift_smooth.continuousOn.mono fun x hx => ha.trans_le hx.1)
  obtain ⟨τ, hτ0, hτ⟩ := exists_vertexTime ha (max M 0)
  have hτ₁ : ∀ x ∈ Icc a b₁, |δ x| + 2 / (1 - Real.exp (-(π * x))) ≤ Real.exp (π * τ) :=
    fun x hx => hτ x hx.1 _ ((Real.norm_eq_abs _).symm.trans_le
      ((hM x hx).trans (le_max_left _ _)))
  have hτ₂ : ∀ x ∈ Icc a b₁,
      |(fun _ : ℝ => (0 : ℝ)) x| + 2 / (1 - Real.exp (-(π * x))) ≤ Real.exp (π * τ) :=
    fun x hx => hτ x hx.1 0 ((abs_zero (α := ℝ)).trans_le (le_max_right _ _))
  obtain ⟨C₁, hC₁⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  obtain ⟨C₂, hC₂⟩ := exists_forall_dirichletIntegral_vertexForm_le G (he i j hij).contMDiff
  obtain ⟨A₁, hA₁, hpath⟩ := hJ.exists_path_time (b := b₁) ha
  set T := max A₁ (max (τ + 2) (b₁ + 2)) with hT
  have hT' : A₁ ≤ T ∧ τ + 2 ≤ T ∧ b₁ + 2 ≤ T ∧ 2 ≤ T := by
    have := le_max_left A₁ (max (τ + 2) (b₁ + 2))
    have := le_max_right A₁ (max (τ + 2) (b₁ + 2))
    have := le_max_left (τ + 2) (b₁ + 2)
    have := le_max_right (τ + 2) (b₁ + 2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  set A' : ℝ := (((C₁ + C₂) * A : ℝ≥0) : ℝ)
  have hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (u n)) (ball 0 1) :=
    fun n => (hu n).smooth.mono fun z hz =>
      ⟨ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  have hen₁ : ∀ n,
      dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A' := by
    intro n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_add]
    refine ((le_of_eq ?_).trans (hC₁ 1 (u n) (hsm n))).trans ?_
    · rw [Circle.coe_one]
    · gcongr
      · exact le_self_add
      · exact hA n
  have hen₂ : ∀ c e' n,
      dirichletIntegral (e ∘ vertexForm c e' (diskExtension (u n))) univ ≤ ENNReal.ofReal A' := by
    intro c e' n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_add]
    refine (hC₂ c e' (u n) (hsm n)).trans ?_
    gcongr
    · exact le_add_self
    · exact hA n
  -- small squares
  have hsmall : ∀ {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {V : ℕ → Set (ℝ × ℝ)},
      HasSmallSquares e V v → ∀ {U : Set (ℝ × ℝ)} (M : ℕ), (∀ n, U ⊆ V (n + M)) →
      HasSmallSquares e (fun _ => U) fun n => v (n + M) :=
    fun hv U M hsub => (hv.comp (· + M)).mono hsub
  have hco : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
  -- converging coefficients in a chart
  have hcoe : ∀ {U : Set (ℝ × ℝ)} {cf df : ℝ → ℝ} (M : ℕ),
      ContinuousAt cf h₀ → ContinuousAt df h₀ →
      (∀ x ∈ insert h₀ (range fun n => h (n + M)), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ U →
        (x, vertexChart (cf x) (df x) (z.1 + z.2 * I)) ∈ rectangleDomain) →
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ U →
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
          Tendsto (fun p : ℕ × (Fin D.d → ℂ) => chartCoeff (chartAt (Fin D.d → ℂ) x)
              (fun q => J (h (p.1 + M), vertexChart (cf (h (p.1 + M))) (df (h (p.1 + M)))
                (q.1 + q.2 * I))) (z, p.2))
            (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x)
              (fun q => J (h₀, vertexChart (cf h₀) (df h₀) (q.1 + q.2 * I))) (z, y))) := by
    intro U cf df M hcf hdf hmem x z hz hzU y hy
    have hlim : Tendsto (fun n => h (n + M)) atTop (𝓝 h₀) :=
      hh.comp (tendsto_add_atTop_nat M)
    refine Δ.tendsto_chartCoeff_rectangle hJ x
      (par := fun n => (h (n + M), vertexChart (cf (h (n + M))) (df (h (n + M))) (z.1 + z.2 * I)))
      (par₀ := (h₀, vertexChart (cf h₀) (df h₀) (z.1 + z.2 * I)))
      (f := fun n q => (h (n + M), vertexChart (cf (h (n + M))) (df (h (n + M))) (q.1 + q.2 * I)))
      (f₀ := fun q => (h₀, vertexChart (cf h₀) (df h₀) (q.1 + q.2 * I)))
      (fun n => hmem _ (mem_insert_of_mem _ (mem_range_self n)) z hz hzU)
      (hmem _ (mem_insert _ _) z hz hzU) (hlim.prodMk_nhds ?_) (fun _ => rfl) rfl hy
    have hg : ContinuousWithinAt
        (fun a : (ℝ × ℝ) × ℝ × ℝ => vertexChart a.1.1 a.1.2 (a.2.1 + a.2.2 * I))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ((cf h₀, df h₀), z) :=
      contDiffOn_vertexChart.continuousOn _ ⟨mem_univ _, hz⟩
    exact hg.tendsto.comp (f := fun n => ((cf (h (n + M)), df (h (n + M))), z))
      (tendsto_nhdsWithin_iff.2 ⟨((hcf.tendsto.comp hlim).prodMk_nhds
        (hdf.tendsto.comp hlim)).prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n => ⟨mem_univ _, hz⟩⟩)
  have hcoe' : ∀ {U : Set (ℝ × ℝ)} (M : ℕ),
      (∀ x ∈ insert h₀ (range fun n => h (n + M)), ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ U →
        t ≠ 0 ∧ t ≠ x) →
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ U →
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
          Tendsto (fun p : ℕ × (Fin D.d → ℂ) => chartCoeff (chartAt (Fin D.d → ℂ) x)
              (fun q => J (h (p.1 + M), discChart 1 (q.1 + q.2 * I))) (z, p.2))
            (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x)
              (fun q => J (h₀, discChart 1 (q.1 + q.2 * I))) (z, y))) := by
    intro U M hmem x z hz hzU y hy
    have hin : ∀ x ∈ insert h₀ (range fun n => h (n + M)),
        (x, discChart 1 (z.1 + z.2 * I)) ∈ rectangleDomain := fun x hx => by
      refine discChart_mem_rectangleDomain ?_ hz fun h0 => hmem x hx z.2 (by rw [← h0]; exact hzU)
      rcases hx with rfl | ⟨n, rfl⟩
      exacts [hh₀, hpos _]
    exact Δ.tendsto_chartCoeff_rectangle hJ x
      (par := fun n => (h (n + M), discChart 1 (z.1 + z.2 * I)))
      (f := fun n q => (h (n + M), discChart 1 (q.1 + q.2 * I)))
      (f₀ := fun q => (h₀, discChart 1 (q.1 + q.2 * I)))
      (fun n => hin _ (mem_insert_of_mem _ (mem_range_self n))) (hin _ (mem_insert _ _))
      ((hh.comp (tendsto_add_atTop_nat M)).prodMk_nhds tendsto_const_nhds) (fun _ => rfl) rfl hy
  -- pieces in the chart of the strip
  have hpiece : ∀ {c₀ c₁ : Fin N}, c₀ ≠ c₁ → ∀ {U : Set (ℝ × ℝ)} (M : ℕ), IsOpen U →
      (∀ n, U ⊆ rectangleTimes (h (n + M))) →
      (∀ n, IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
        (fun p => J (h (n + M), discChart 1 (p.1 + p.2 * I))) U
        (cornerForm 1 (diskExtension (u (n + M))))) →
      IsLocalStructureFamily (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) U
        (fun n (p : ℝ × ℝ) => J (h (n + M), discChart 1 (p.1 + p.2 * I))) →
      (∀ x ∈ insert h₀ (range fun n => h (n + M)), ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ U →
        t ≠ 0 ∧ t ≠ x) →
      IsBoundedPiece (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) e
        U (fun n p => J (h (n + M), discChart 1 (p.1 + p.2 * I)))
        (fun p => J (h₀, discChart 1 (p.1 + p.2 * I)))
        fun n => cornerForm 1 (diskExtension (u (n + M))) :=
    fun hne _ M hUo hsub hs hfam hmem => ⟨he _ _ hne, hUo, hs, hfam,
      hsmall hsq.strip M hsub,
      hcoe' M hmem⟩
  -- paths
  obtain ⟨hsq₀, hc₀, hk₀⟩ := Δ.path_facts (hP 0) hij
  obtain ⟨hsq₁, hc₁, hk₁⟩ := Δ.path_facts (hP 1) hjk
  obtain ⟨hsq₂, hc₂, hk₂⟩ := Δ.path_facts (hP 2) hkl
  obtain ⟨hsq₃, hc₃, hk₃⟩ := Δ.path_facts (hP 3) hil
  have hwin : ∀ {z w : ℝ × ℝ}, w ∈ closedBall z 1 → z.2 - 1 ≤ w.2 ∧ w.2 ≤ z.2 + 1 := fun hw => by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hw
    obtain ⟨h1, h2⟩ := abs_le.1 ((Real.dist_eq _ _).symm.trans_le hw.2)
    exact ⟨by linarith, by linarith⟩
  refine ⟨τ, b₁, T, A', hτ0, fun r hr => ⟨hτ₁ r (hIcc hr), (hIcc hr).2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hpiece (U := lowerDomain) hij 0 isOpen_lowerDomain
      (fun n => (subset_rectangleTimes (b := 0) (hpos _).le).1)
      (fun n => (hu n).isStripSolution_lower)
      (Δ.isLocalStructureFamily_rectangle_lower hJ hab hhI ha j i) ?_, Or.inr rfl, ?_, hen₁,
      ⟨fun _ => P 0, fun n z hz ht => ((hpath _ (hhI n) z hz).1 (by linarith [hT'.1])).1, hc₀⟩,
      hsq₀, hc₀, hk₀⟩
    · intro x hx t ht
      have ht' : t < 0 := ht.resolve_left (lt_irrefl _)
      have hx' : 0 < x := by
        rcases hx with rfl | ⟨n, rfl⟩
        exacts [hh₀, hpos _]
      exact ⟨ht'.ne, (ht'.trans hx').ne⟩
    · exact fun z hz ht w hw => Or.inr (by linarith [(hwin hw).2, hT'.2.2.2])
  · refine ⟨⟨he _ _ hjk, isOpen_endDomain τ,
      fun n => (hu n).isStripSolution_vertex_first (hpos n) (hτ₂ _ (hhI n)),
      Δ.isLocalStructureFamily_rectangle_vertex hJ hab hhI ha
        (cf := fun _ => 0) (df := fun _ => 0) (Or.inl ⟨rfl, rfl⟩) hτ₂ k j, ?_, ?_⟩,
      Or.inr rfl, fun z hz ht w hw => show w.2 < -τ by linarith [(hwin hw).2, hT'.2.1],
      hen₂ 0 0,
      ⟨fun _ => P 1, fun n z hz ht => ((hpath _ (hhI n) z hz).1 (by linarith [hT'.1])).2.1, hc₁⟩,
      hsq₁, hc₁, hk₁⟩
    · exact hsmall hsq.first 0 fun n => endDomain_subset_vertexTimes (hτ₂ _ (hhI n))
    · exact hcoe (U := endDomain τ) (cf := fun _ => 0) (df := fun _ => 0) 0 continuousAt_const
        continuousAt_const fun x hx z hz hzU => vertexChart_mem_rectangleDomain
          (ha.trans_le (hIcc hx).1) (Or.inl rfl) (hτ₂ x (hIcc hx)) hz hzU
  · refine ⟨⟨he _ _ hkl, isOpen_endDomain τ,
      fun n => (hu n).isStripSolution_vertex_second (hpos n) (hτ₁ _ (hhI n)),
      Δ.isLocalStructureFamily_rectangle_vertex hJ hab hhI ha
        (cf := id) (df := δ) (Or.inr ⟨rfl, rfl⟩) hτ₁ l k, ?_, ?_⟩,
      Or.inr rfl, fun z hz ht w hw => show w.2 < -τ by linarith [(hwin hw).2, hT'.2.1],
      fun n => hen₂ _ _ n,
      ⟨fun _ => P 2, fun n z hz ht => ((hpath _ (hhI n) z hz).1 (by linarith [hT'.1])).2.2, hc₂⟩,
      hsq₂, hc₂, hk₂⟩
    · exact hsmall hsq.second 0 fun n => endDomain_subset_vertexTimes (hτ₁ _ (hhI n))
    · exact hcoe (U := endDomain τ) (cf := id) (df := δ) 0 continuousAt_id
        (hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀))
        fun x hx z hz hzU => vertexChart_mem_rectangleDomain
          (ha.trans_le (hIcc hx).1) (Or.inr rfl) (hτ₁ x (hIcc hx)) hz hzU
  · refine ⟨hpiece (U := aboveDomain b₁) hil 0 (isOpen_aboveDomain b₁)
      (fun n => (subset_rectangleTimes (hpos _).le).2.2 (hhI _).2)
      (fun n => (hu n).isStripSolution_above (hhI n).2)
      (Δ.isLocalStructureFamily_rectangle_above hJ hab hhI ha le_rfl l i) ?_, Or.inl rfl, ?_, hen₁,
      ⟨fun _ => P 3, fun n z hz ht => (hpath _ (hhI n) z hz).2 (by linarith [hT'.1]), hc₃⟩,
      hsq₃, hc₃, hk₃⟩
    · intro x hx t ht
      have ht' : b₁ < t := ht.resolve_left (lt_irrefl _)
      have hx' := hIcc hx
      exact ⟨(ha.trans_le (hx'.1.trans hx'.2) |>.trans ht').ne', (hx'.2.trans_lt ht').ne'⟩
    · exact fun z hz ht w hw => Or.inr (by linarith [(hwin hw).1, hT'.2.2.1])
  · intro b hb hb'
    obtain ⟨M, hM'⟩ := eventually_atTop.1 (hh.eventually (eventually_ge_nhds hb'))
    have hb₁ : b < b₁ + 1 := by linarith [hh₀I.2]
    refine ⟨M, hpiece (U := middleDomain b) hik M (isOpen_middleDomain b)
      (fun n => (subset_rectangleTimes (hpos _).le).2.1 (hM' _ (Nat.le_add_left M n)))
      (fun n => (hu _).isStripSolution_middle (hM' _ (Nat.le_add_left M n)))
      (Δ.isLocalStructureFamily_rectangle_middle hJ hb₁
        (fun n => ⟨hM' _ (Nat.le_add_left M n), by linarith [(hhI (n + M)).2]⟩) hb le_rfl k i) ?_⟩
    intro x hx t ht
    obtain ⟨ht0, ht1⟩ := ht.resolve_left (lt_irrefl _)
    have hx' : b ≤ x := by
      rcases hx with rfl | ⟨n, rfl⟩
      exacts [hb'.le, hM' _ (Nat.le_add_left M n)]
    exact ⟨ht0.ne', (ht1.trans_le hx').ne⟩
  · intro b hb
    obtain ⟨M, hM'⟩ := eventually_atTop.1 (hh.eventually (eventually_le_nhds hb))
    have hab' : a / 2 < b := by linarith [hh₀I.1]
    refine ⟨M, hpiece (U := aboveDomain b) hil M (isOpen_aboveDomain b)
      (fun n => (subset_rectangleTimes (hpos _).le).2.2 (hM' _ (Nat.le_add_left M n)))
      (fun n => (hu _).isStripSolution_above (hM' _ (Nat.le_add_left M n)))
      (Δ.isLocalStructureFamily_rectangle_above hJ hab'
        (fun n => ⟨by linarith [(hhI (n + M)).1], hM' _ (Nat.le_add_left M n)⟩) (half_pos ha)
        le_rfl l i) ?_⟩
    intro x hx t ht
    have ht' : b < t := ht.resolve_left (lt_irrefl _)
    have hx' : 0 < x ∧ x ≤ b := by
      rcases hx with rfl | ⟨n, rfl⟩
      exacts [⟨hh₀, hb.le⟩, ⟨hpos _, hM' _ (Nat.le_add_left M n)⟩]
    exact ⟨((hx'.1.trans_le hx'.2).trans ht').ne', (hx'.2.trans_lt ht').ne'⟩

omit hsq in
include G hJ hij hjk hkl hil hik hP hh hh₀ hpos hu he in
/-- Rectangles of converging height that do not wind about the basepoints carry little energy on
small squares of the three charts. -/
theorem hasSmallRectangleSquares_of_converging
    (hw : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension (u n)) 0) :
    HasSmallRectangleSquares e h (fun n => δ (h n)) u := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨a, ha, b, hI⟩ : ∃ a, 0 < a ∧ ∃ b, ∀ n, h n ∈ Icc a b := by
    have hK := hh.isCompact_insert_range
    obtain ⟨a, ha, hamin⟩ := hK.exists_isLeast (insert_nonempty _ _)
    obtain ⟨b, -, hbmax⟩ := hK.exists_isGreatest (insert_nonempty _ _)
    refine ⟨a, ?_, b, fun n => ⟨hamin (mem_insert_of_mem _ (mem_range_self n)),
      hbmax (mem_insert_of_mem _ (mem_range_self n))⟩⟩
    rcases ha with rfl | ⟨n, rfl⟩
    exacts [hh₀, hpos n]
  obtain ⟨C, hC, htame⟩ := hJ.exists_isTamedField (G := G) hg hP hV hdiag (b := b) ha
  have hball : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (h n, z) ∈ rectangleDomain := fun n z hz =>
    ⟨hpos n, ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  exact Δ.hasSmallRectangleSquares_of_winding G hu hw hC.le (fun n z hz =>
    ⟨htame _ (hI n) z (hball n z hz),
      (hJ.nearlySymmetric _ (hball n z hz)).2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
    he hij hjk hkl hil hik hpos _

end MultiAnalyticData

end FloerAnalysis
