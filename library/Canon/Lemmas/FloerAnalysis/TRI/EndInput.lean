/-
The analytic input of breaking at a vertex of a polygon.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LimitEnds
import Canon.Lemmas.FloerAnalysis.CPT.Rigidity
import Canon.Lemmas.FloerAnalysis.TRI.CornerBreaking
import Canon.Lemmas.FloerAnalysis.TRI.EndTranslates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEquicontinuity

/-!
# Breaking at a vertex, from the analysis of strips

Near a vertex a polygon is a solution of the equation of the strip for a path of structures, on
an end `σ t ≥ b₀` of the strip.  With bounded derivatives, bounded Dirichlet integral and tamed
corners at the common points of the two boundary sets it satisfies the hypotheses of
`CornerBreaking.Input`: translates subconverge to bounded strips, these have ends at common
points, are constant when they stay near one, and otherwise take a quantum of the energy.

## Main definitions

* `FloerAnalysis.IsEndLine`: the paths of arcs of bounded strips.
* `FloerAnalysis.endEnergy`: the Dirichlet integral beyond a time of an end.

## Main results

* `FloerAnalysis.CornerBreaking.Input.mono`: smaller constants are constants.
* `FloerAnalysis.exists_endLine_constants`, `FloerAnalysis.exists_translatesTo_endLine`,
  `FloerAnalysis.exists_drop_endLine`: the constants, the translates and the lost quantum.
* `FloerAnalysis.exists_corner_input`: the input.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- The analytic input holds with smaller constants. -/
theorem CornerBreaking.Input.mono {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop} {G : Set P}
    {ε κ ε' κ' : ℝ} {γ : ℕ → ℝ → P} {b : ℕ → ℝ} {E : ℕ → ℝ → ℝ}
    (hI : CornerBreaking.Input Line G ε κ γ b E) (hε' : 0 < ε') (hε : ε' ≤ ε) (hκ' : 0 < κ')
    (hκ : κ' ≤ κ) : CornerBreaking.Input Line G ε' κ' γ b E where
  pos_radius := hε'
  pos_quantum := hκ'
  continuousOn := hI.continuousOn
  nonneg := hI.nonneg
  antitone := hI.antitone
  exists_translatesTo := hI.exists_translatesTo
  exists_tendsto_atBot := hI.exists_tendsto_atBot
  exists_tendsto_atTop := hI.exists_tendsto_atTop
  eq_of_forall_dist_le v hv g hg h := hI.eq_of_forall_dist_le v hv g hg fun t => (h t).trans hε
  separated g hg g' hg' h := hI.separated g hg g' hg' (h.trans hε)
  exists_drop φ hφ τ v hv hne hτ hlim :=
    (hI.exists_drop φ hφ τ v hv hne hτ hlim).imp fun _ h => h.mono fun _ h => hκ.trans h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W}

/-- The paths of arcs, read in the direction `σ`, of the bounded strips of the path `P`. -/
def IsEndLine (T₀ T₁ : Set X) (e : X → W)
    (P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (A : ℝ) (C : ℕ → ℝ)
    (σ : ℝ) (γ : ℝ → C(Icc (0 : ℝ) 1, X)) : Prop :=
  ∃ w : ℝ × ℝ → X, IsBoundedStrip T₀ T₁ e P A C w ∧ ∀ t s, γ t s = w ((s : ℝ), σ * t)

/-- The Dirichlet integral of `f` beyond the time `t` of the end in the direction `σ`. -/
def endEnergy (σ : ℝ) (f : ℝ × ℝ → W) (t : ℝ) : ℝ :=
  (dirichletIntegral f {x | t ≤ σ * x}).toReal

omit [FiniteDimensional ℝ W] in
/-- The energy lost across a window bounds the energy inside it. -/
theorem le_endEnergy_sub {f : ℝ × ℝ → W} (hfin : dirichletIntegral f univ ≠ ⊤) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {τ L κ : ℝ} (hL : 0 ≤ L)
    (h : ENNReal.ofReal κ ≤ dirichletIntegral f (Ioo (σ * τ - L) (σ * τ + L))) :
    κ ≤ endEnergy σ f (τ - L) - endEnergy σ f (τ + L) := by
  have hmono : ∀ B : Set ℝ, dirichletIntegral f B ≠ ⊤ := fun B =>
    ((lintegral_mono_set (prod_mono subset_rfl (subset_univ B))).trans_lt hfin.lt_top).ne
  have hm : MeasurableSet {x : ℝ | τ + L ≤ σ * x} :=
    (isClosed_le continuous_const (continuous_const.mul continuous_id)).measurableSet
  have hd : Disjoint (Ioo (σ * τ - L) (σ * τ + L)) {x | τ + L ≤ σ * x} := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [mem_ofPred_eq] at hx'
    rcases hσ with rfl | rfl <;> simp only [mem_Ioo] at hx <;> linarith [hx.1, hx.2]
  have hsub : Ioo (σ * τ - L) (σ * τ + L) ∪ {x | τ + L ≤ σ * x} ⊆ {x | τ - L ≤ σ * x} := by
    rintro x (hx | hx) <;> simp only [mem_ofPred_eq, mem_Ioo] at hx ⊢
    · rcases hσ with rfl | rfl <;> linarith [hx.1, hx.2]
    · linarith
  have hadd : dirichletIntegral f (Ioo (σ * τ - L) (σ * τ + L)) +
      dirichletIntegral f {x | τ + L ≤ σ * x} ≤ dirichletIntegral f {x | τ - L ≤ σ * x} := by
    simp only [dirichletIntegral]
    rw [← lintegral_union (measurableSet_Ioo.prod hm) (disjoint_prod.2 (Or.inr hd)), ← prod_union]
    exact lintegral_mono_set (prod_mono subset_rfl hsub)
  have h1 := ENNReal.toReal_mono (hmono _) hadd
  rw [ENNReal.toReal_add (hmono _) (hmono _)] at h1
  have h2 := (ENNReal.le_ofReal_iff_toReal_le (hmono (Ioo (σ * τ - L) (σ * τ + L)))
    (ENNReal.toReal_nonneg)).2 le_rfl
  have h3 : κ ≤ (dirichletIntegral f (Ioo (σ * τ - L) (σ * τ + L))).toReal := by
    rcases le_total κ 0 with hκ | hκ
    · exact hκ.trans ENNReal.toReal_nonneg
    · exact (ENNReal.ofReal_le_iff_le_toReal (hmono _)).1 h
  simp only [endEnergy]
  linarith

omit [FiniteDimensional ℝ E] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [FiniteDimensional ℝ W] [NormedSpace ℝ W] in
/-- A uniform end of a strip is a limit of its path of arcs. -/
theorem tendsto_endLine {w : ℝ × ℝ → X} {σ : ℝ} {γ : ℝ → C(Icc (0 : ℝ) 1, X)}
    (hγ : ∀ t s, γ t s = w ((s : ℝ), σ * t)) {x : X} {l : Filter ℝ} {U : ℝ → Set ℝ}
    (hU : ∀ R, ∀ᶠ t in l, σ * t ∈ U R)
    (hδ : ∀ ε > 0, ∃ δ > 0, ∀ y, dist (e y) (e x) < δ → dist y x < ε)
    (h : ∀ δ > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ U R, dist (e (w z)) (e x) < δ) :
    Tendsto γ l (𝓝 (ContinuousMap.const _ x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ'⟩ := hδ (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := h δ hδ0
  filter_upwards [hU R] with t ht
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun s => ?_) (half_lt_self hε)
  rw [hγ, ContinuousMap.const_apply]
  exact (hδ' _ (hR _ ⟨s.2, ht⟩)).le

/-- **The constants of breaking.**  For a path with tamed corners, bounded strips read in the
direction `σ` have their ends at the common points of the two sets, are constant when they stay
near one, and otherwise have more energy than a quantum. -/
theorem exists_endLine_constants (T : IsStripTarget (E := E) T₀ T₁ e)
    {P' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP' : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P' z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))))
    (hsq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      P' z.1 x (P' z.1 x v) = -v)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) (z : ℝ × ℝ) => P' z.1) x)
    (C : ℕ → ℝ) (A : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧
      (∀ γ, IsEndLine T₀ T₁ e P' A C σ γ →
        ∃ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁), Tendsto γ atBot (𝓝 g)) ∧
      (∀ γ, IsEndLine T₀ T₁ e P' A C σ γ →
        ∃ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁), Tendsto γ atTop (𝓝 g)) ∧
      (∀ γ, IsEndLine T₀ T₁ e P' A C σ γ → ∀ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁),
        (∀ t, dist (γ t) g ≤ ε) → ∀ t, γ t = g) ∧
      (∀ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁),
        ∀ g' ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁), dist g g' ≤ ε → g = g') ∧
      ∀ (γ : ℝ → C(Icc (0 : ℝ) 1, X)) (w : ℝ × ℝ → X), IsBoundedStrip T₀ T₁ e P' A C w →
        (∀ t s, γ t s = w ((s : ℝ), σ * t)) → (∃ s t, γ s ≠ γ t) →
          ENNReal.ofReal κ < dirichletIntegral (e ∘ w) univ := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hec : Continuous e := T.isClosedEmbedding.continuous
  have hinj : Function.Injective e := T.isClosedEmbedding.injective
  have hdown : ∀ ε > 0, ∃ δ > 0, ∀ x y, dist (e x) (e y) < δ → dist x y < ε :=
    fun ε hε => exists_dist_lt_of_dist_image_lt hec hinj hε
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hQeq : e '' T₀ ∩ e '' T₁ = e '' (T₀ ∩ T₁) := (image_inter hinj).symm
  -- the radius of rigidity
  choose! r hr hrig using fun x hx => (hcorner x hx).exists_rigid_radius T (fun _ => hsq)
  obtain ⟨ρ₁, hρ₁, -, hsep⟩ := exists_separation (T.finite_inter.image e) one_pos
  obtain ⟨ρ, hρ, hρ₁', hρr⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ∀ x ∈ T₀ ∩ T₁, ρ ≤ r x := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ T₀ ∩ T₁, ρ ≤ r x :=
      T.finite_inter.eventually_all.2 fun x hx =>
        nhdsWithin_le_nhds (eventually_le_nhds (hr x hx))
    obtain ⟨ρ, h1, h2, h3⟩ := (h.and ((eventually_le_nhds hρ₁).filter_mono nhdsWithin_le_nhds
      |>.and self_mem_nhdsWithin)).exists
    exact ⟨ρ, h3, h2, h1⟩
  have hsep' : ∀ q ∈ e '' (T₀ ∩ T₁), ∀ q' ∈ e '' (T₀ ∩ T₁), dist q q' ≤ 2 * ρ → q = q' :=
    fun q hq q' hq' h => hsep q hq q' hq' (h.trans (by linarith))
  obtain ⟨ε, hε, hεe⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hec) ρ hρ
  have hup : ∀ x y, dist x y ≤ ε / 2 → dist (e x) (e y) ≤ ρ := fun x y h =>
    (hεe (lt_of_le_of_lt h (half_lt_self hε))).le
  -- the ends of bounded strips
  have hends : ∀ w, IsBoundedStrip T₀ T₁ e P' A C w → ∃ x ∈ T₀ ∩ T₁, ∃ x' ∈ T₀ ∩ T₁,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (w z)) (e x) < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (w z)) (e x') < ε := by
    intro w hw
    obtain ⟨q, hq, q', hq', h1, h2⟩ := exists_ends_of_dirichletIntegral_ne_top
      (T.isClosed_zero.isCompact.image hec) (T.isClosed_one.isCompact.image hec)
      (hQeq ▸ T.finite_inter.image e)
      ((hw.contDiffOn T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top)) (C := C 2)
      (fun z hz => hw.deriv_le 2 z hz)
      (fun t => mem_image_of_mem e (hw.solution.edge_zero t trivial))
      (fun t => mem_image_of_mem e (hw.solution.edge_one t trivial))
      (hw.dirichlet_le.trans_lt ENNReal.ofReal_lt_top).ne
    rw [hQeq] at hq hq'
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨x', hx', rfl⟩ := hq'
    exact ⟨x, hx, x', hx', h1, h2⟩
  -- strips near a corner are constant
  have htrap : ∀ w, IsBoundedStrip T₀ T₁ e P' A C w → ∀ x ∈ T₀ ∩ T₁,
      (∀ z ∈ S, dist (e (w z)) (e x) ≤ ρ) → ∀ z ∈ S, w z = x := by
    intro w hw x hx hnear
    obtain ⟨y, hy, y', hy', h1, h2⟩ := hends w hw
    have hyx : e y = e x := by
      refine hsep' _ (mem_image_of_mem e hy) _ (mem_image_of_mem e hx) ?_
      obtain ⟨R, hR⟩ := h1 ρ hρ
      have := dist_triangle_left (e y) (e x) (e (w (0, -R)))
      linarith [(hR ((0 : ℝ), -R) ⟨by simp, le_refl (-R)⟩),
        hnear ((0 : ℝ), -R) ⟨by simp, mem_univ _⟩]
    have hyx' : e y' = e x := by
      refine hsep' _ (mem_image_of_mem e hy') _ (mem_image_of_mem e hx) ?_
      obtain ⟨R, hR⟩ := h2 ρ hρ
      have := dist_triangle_left (e y') (e x) (e (w (0, R)))
      linarith [(hR ((0 : ℝ), R) ⟨by simp, le_refl R⟩), hnear ((0 : ℝ), R) ⟨by simp, mem_univ _⟩]
    refine hrig x hx () w hw.solution ⟨C 1, fun z hz => hw.norm_fderivWithin_le hz⟩
      (fun z hz => (hnear z hz).trans (hρr x hx)) fun δ hδ => ?_
    obtain ⟨R₁, hR₁⟩ := h1 δ hδ
    obtain ⟨R₂, hR₂⟩ := h2 δ hδ
    refine ⟨max (max R₁ R₂) 0, fun z hz hzR => ?_⟩
    rcases le_total 0 z.2 with h | h
    · rw [abs_of_nonneg h] at hzR
      rw [← hyx']
      exact hR₂ z ⟨hz.1, (le_max_right _ _).trans ((le_max_left _ _).trans hzR)⟩
    · rw [abs_of_nonpos h] at hzR
      rw [← hyx]
      exact hR₁ z ⟨hz.1, show z.2 ≤ -R₁ by
        linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]⟩
  -- the quantum
  obtain ⟨κ, hκ, hquantum⟩ := exists_dirichletIntegral_quantum
    (N := {f | ∃ w, IsBoundedStrip T₀ T₁ e P' A C w ∧ f = e ∘ w}) (Q := e '' (T₀ ∩ T₁)) (A := A)
    hρ hsep'
    (by
      rintro f ⟨w, hw, rfl⟩
      exact (hw.contDiffOn T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))
    (by
      intro f τ hf _
      choose w hw hwf using hf
      obtain ⟨ψ, w', hψ, hw', hval, hder⟩ :=
        IsBoundedStrip.exists_subseq T (J := fun _ => P') hP' hw τ
      refine ⟨ψ, _, ⟨w', hw', rfl⟩, hψ, fun R ε hε => ?_, fun z hz => ?_⟩
      · simpa [hwf] using hval R ε hε
      · simpa [hwf] using hder z hz)
    (by
      rintro f ⟨w, hw, rfl⟩ -
      obtain ⟨x, hx, x', hx', h1, h2⟩ := hends w hw
      exact ⟨_, mem_image_of_mem e hx, _, mem_image_of_mem e hx', h1, h2⟩)
    (by
      rintro f ⟨w, hw, rfl⟩ - _ ⟨x, hx, rfl⟩ hnear z hz
      exact congrArg e (htrap w hw x hx hnear z hz))
  -- lines have their ends at common points
  have hlines : ∀ γ', IsEndLine T₀ T₁ e P' A C σ γ' →
      (∃ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁), Tendsto γ' atBot (𝓝 g)) ∧
        ∃ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' (T₀ ∩ T₁), Tendsto γ' atTop (𝓝 g) := by
    rintro γ' ⟨w, hw, hline⟩
    obtain ⟨x, hx, x', hx', h1, h2⟩ := hends w hw
    have hd : ∀ a : X, ∀ ε > 0, ∃ δ > 0, ∀ y, dist (e y) (e a) < δ → dist y a < ε := fun a ε hε =>
      (hdown ε hε).imp fun δ hδ => ⟨hδ.1, fun y => hδ.2 y a⟩
    rcases hσ with rfl | rfl
    · exact ⟨⟨_, mem_image_of_mem _ hx, tendsto_endLine hline
          (fun R => (eventually_le_atBot (-R)).mono fun t ht => by simpa using ht) (hd x) h1⟩,
        ⟨_, mem_image_of_mem _ hx', tendsto_endLine hline
          (fun R => (eventually_ge_atTop R).mono fun t ht => by simpa using ht) (hd x') h2⟩⟩
    · exact ⟨⟨_, mem_image_of_mem _ hx', tendsto_endLine hline
          (fun R => (eventually_le_atBot (-R)).mono fun t ht => by simp; linarith) (hd x') h2⟩,
        ⟨_, mem_image_of_mem _ hx, tendsto_endLine hline
          (fun R => (eventually_ge_atTop R).mono fun t ht => by simp; linarith) (hd x) h1⟩⟩
  refine ⟨ε / 2, κ, half_pos hε, hκ, fun γ' hγ' => (hlines γ' hγ').1,
    fun γ' hγ' => (hlines γ' hγ').2, ?_, ?_, fun v' w hw hline hne => ?_⟩
  · rintro v' ⟨w, hw, hline⟩ _ ⟨a, ha, rfl⟩ hnear t
    refine ContinuousMap.ext fun s => ?_
    rw [hline, ContinuousMap.const_apply]
    refine htrap w hw a ha (fun z hz => hup _ _ ?_) _ ⟨s.2, mem_univ _⟩
    have h := (ContinuousMap.dist_apply_le_dist (⟨z.1, hz.1⟩ : Icc (0 : ℝ) 1)).trans
      (hnear (σ * z.2))
    rwa [hline, ContinuousMap.const_apply, ← mul_assoc, hσσ, one_mul] at h
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
    have h' := (ContinuousMap.dist_apply_le_dist (⟨0, by simp⟩ : Icc (0 : ℝ) 1)).trans h
    simp only [ContinuousMap.const_apply] at h'
    rw [hinj (hsep' _ (mem_image_of_mem e ha) _ (mem_image_of_mem e ha')
      ((hup _ _ h').trans (by linarith)))]
  · obtain ⟨x, hx, -, -, h1, -⟩ := hends w hw
    have hne' : ∃ z ∈ S, e (w z) ≠ e x := by
      by_contra hall
      push Not at hall
      obtain ⟨t, t', htt⟩ := hne
      refine htt (ContinuousMap.ext fun s => hinj ?_)
      rw [hline, hline, hall _ ⟨s.2, mem_univ _⟩, hall _ ⟨s.2, mem_univ _⟩]
    exact hquantum (e ∘ w) ⟨w, hw, rfl⟩ hw.dirichlet_le (e x) (mem_image_of_mem e hx) hne' h1

/-- **Translates deep in an end subconverge**, as paths of arcs. -/
theorem exists_translatesTo_endLine (T : IsStripTarget (E := E) T₀ T₁ e)
    {P : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {P' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))))
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D n) (v n))
    {C : ℕ → ℝ} (hC : ∀ k n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z 1 ⊆ D n →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℕ → ℝ}
    (hwin : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      |z.2 - σ * τ n| ≤ R → closedBall z 1 ⊆ D n ∧ J n z = P n z.1)
    {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} (hγ : ∀ n t s, γ n t s = v n ((s : ℝ), σ * t))
    : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, IsEndLine T₀ T₁ e P' A C σ w ∧
      CornerBreaking.TranslatesTo (fun n => γ (ψ n)) (fun n => τ (ψ n)) w := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hdown : ∀ ε > 0, ∃ δ > 0, ∀ x y, dist (e x) (e y) < δ → dist x y < ε :=
    fun ε hε => exists_dist_lt_of_dist_image_lt T.isClosedEmbedding.continuous
      T.isClosedEmbedding.injective hε
  obtain ⟨ψ, w, hψ, hw, hval, -⟩ :=
    exists_subseq_end_translates T hP hv hC hA (fun n => σ * τ n) hwin
  have hwc : ContinuousOn w S := by
    have := hw.solution.contMDiffOn.continuousOn
    rwa [univ_inter] at this
  let line : ℝ → C(Icc (0 : ℝ) 1, X) := fun t =>
    ⟨fun s => w ((s : ℝ), σ * t), hwc.comp_continuous (by fun_prop) fun s => ⟨s.2, mem_univ _⟩⟩
  refine ⟨ψ, hψ, line, ⟨w, hw, fun t s => rfl⟩, fun L δ hδ => ?_⟩
  obtain ⟨η, hη, hηδ⟩ := hdown δ hδ
  filter_upwards [hval L η hη] with n hn t ht
  refine (ContinuousMap.dist_le hδ.le).2 fun s => (hηδ _ _ ?_).le
  have h := hn ((s : ℝ), σ * t) ⟨s.2, by rcases hσ with rfl | rfl <;> constructor <;>
    linarith [ht.1, ht.2]⟩
  rw [hγ]
  show dist (e (v (ψ n) ((s : ℝ), σ * (τ (ψ n) + t)))) (e (w ((s : ℝ), σ * t))) < η
  rwa [mul_add, add_comm (σ * τ (ψ n))]

omit [CompactSpace X] in
/-- **A quantum is lost** where translates converge to a strip with more energy. -/
theorem exists_drop_endLine (T : IsStripTarget (E := E) T₀ T₁ e)
    {P : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {P' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))))
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D n) (v n))
    {C : ℕ → ℝ} (hC : ∀ k n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z 1 ⊆ D n →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℕ → ℝ}
    (hwin : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      |z.2 - σ * τ n| ≤ R → closedBall z 1 ⊆ D n ∧ J n z = P n z.1)
    {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} (hγ : ∀ n t s, γ n t s = v n ((s : ℝ), σ * t))
    {w : ℝ × ℝ → X} {γ' : ℝ → C(Icc (0 : ℝ) 1, X)} (hline : ∀ t s, γ' t s = w ((s : ℝ), σ * t))
    (hlim : CornerBreaking.TranslatesTo γ τ γ') {κ : ℝ}
    (hq : ENNReal.ofReal κ < dirichletIntegral (e ∘ w) univ) :
    ∃ L, ∀ᶠ n in atTop,
      κ ≤ endEnergy σ (e ∘ v n) (τ n - L) - endEnergy σ (e ∘ v n) (τ n + L) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hec : Continuous e := T.isClosedEmbedding.continuous
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [dirichletIntegral_univ_eq_iSup] at hq
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 hq
  set L : ℝ := k + 1
  have hk' : ENNReal.ofReal κ < dirichletIntegral (e ∘ w) (Ioo (-L) L) :=
    hk.trans_le (lintegral_mono_set (prod_mono subset_rfl
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  refine ⟨L, ?_⟩
  by_contra hcon
  obtain ⟨χ, hχ, hsmall⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨ψ, w', hψ, hw', hval, hder⟩ := exists_subseq_end_translates T
    (J := fun n => J (χ n)) (P := fun n => P (χ n))
    (fun x z hz y hy => (hP x z hz y hy).comp
      ((hχ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
    (fun n => hv (χ n)) (fun k n => hC k (χ n)) (fun n => hA (χ n))
    (fun n => σ * τ (χ n)) fun R => hχ.tendsto_atTop.eventually (hwin R)
  have heq : EqOn (e ∘ w') (e ∘ w) S := by
    intro z hz
    have ha : Tendsto (fun n => e (v (χ (ψ n)) (z.1, z.2 + σ * τ (χ (ψ n))))) atTop
        (𝓝 (e (w' z))) := Metric.tendsto_nhds.2 fun δ hδ =>
      (hval |z.2| δ hδ).mono fun n hn => hn z ⟨hz.1, neg_abs_le _, le_abs_self _⟩
    refine tendsto_nhds_unique ha ?_
    have hb := (hec.tendsto _).comp (((continuous_eval_const (⟨z.1, hz.1⟩ : Icc (0 : ℝ) 1)).tendsto
      _).comp ((hlim.tendsto (σ * z.2)).comp (hχ.comp hψ).tendsto_atTop))
    rw [hline, ← mul_assoc, hσσ, one_mul] at hb
    refine hb.congr fun n => ?_
    simp only [Function.comp_apply, hγ, mul_add, ← mul_assoc, hσσ, one_mul,
      add_comm (σ * τ (χ (ψ n)))]
  have hder' : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
      (fun n => fderiv ℝ (fun z => e (v (χ (ψ n)) (z.1, z.2 + σ * τ (χ (ψ n))))) z) atTop
      (𝓝 (fderiv ℝ (e ∘ w) z)) := fun z hz => by
    have : e ∘ w' =ᶠ[𝓝 z] e ∘ w := heq.eventuallyEq_of_mem (Icc_prod_univ_mem_nhds hz)
    rw [← this.fderiv_eq]
    exact hder z hz
  refine hk'.not_ge ((dirichletIntegral_le_liminf hder' measurableSet_Ioo).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => le_of_lt ?_)))
  rw [show (fun z : ℝ × ℝ => e (v (χ (ψ n)) (z.1, z.2 + σ * τ (χ (ψ n))))) =
    fun z => (e ∘ v (χ (ψ n))) (z.1, z.2 + σ * τ (χ (ψ n))) from rfl,
    dirichletIntegral_shift, image_add_const_Ioo]
  by_contra hge
  refine hsmall (ψ n) (le_endEnergy_sub ((hA _).trans_lt ENNReal.ofReal_lt_top).ne hσ
    (by positivity) ?_)
  rw [sub_eq_add_neg, add_comm _ (-L), add_comm _ L]
  exact not_lt.1 hge

/-- **The input of breaking at a vertex.**  Solutions on an open set `D` which on the end
`σ t ≥ b₀` solve the equations of paths converging to `P'`, with bounded derivatives and energy,
satisfy the hypotheses of breaking when the common points of the two sets are tamed corners. -/
theorem exists_corner_input (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {P : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {P' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))))
    (hP' : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P' z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))))
    (hsq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      P' z.1 x (P' z.1 x v) = -v)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) (z : ℝ × ℝ) => P' z.1) x)
    {D : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) D (v n))
    {C : ℕ → ℝ} (hC : ∀ k n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z 1 ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {b₀ : ℝ}
    (hwin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), b₀ ≤ σ * z.2 →
      closedBall z 1 ⊆ D ∧ J n z = P n z.1)
    {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} (hγ : ∀ n t s, γ n t s = v n ((s : ℝ), σ * t))
    (hγc : ∀ n, Continuous (γ n)) :
    ∃ ε κ : ℝ, CornerBreaking.Input (IsEndLine T₀ T₁ e P' A C σ)
      (ContinuousMap.const _ '' (T₀ ∩ T₁)) ε κ γ (fun _ => b₀)
      fun n => endEnergy σ (e ∘ v n) := by
  obtain ⟨ε, κ, hε, hκ, hbot, htop, heq, hsep, hquantum⟩ :=
    exists_endLine_constants T hP' hsq hcorner C A hσ
  have hwin' : ∀ φ : ℕ → ℕ, ∀ τ : ℕ → ℝ, Tendsto (fun n => τ n - b₀) atTop atTop → ∀ R : ℝ,
      ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        |z.2 - σ * τ n| ≤ R → closedBall z 1 ⊆ D ∧ J (φ n) z = P (φ n) z.1 := fun φ τ hτ R => by
    filter_upwards [hτ.eventually_ge_atTop R] with n hn z hz hzR
    refine hwin _ z hz ?_
    rw [abs_le] at hzR
    rcases hσ with rfl | rfl <;> linarith [hzR.1, hzR.2]
  have hPφ : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P (φ p.1) z.1) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))) :=
    fun φ hφ x z hz y hy =>
      (hP x z hz y hy).comp ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  refine ⟨ε, κ, hε, hκ, fun n => (hγc n).continuousOn, fun n t _ => ENNReal.toReal_nonneg,
    fun n t _ t' _ h => ?_, fun φ hφ τ hτ => ?_, hbot, htop, heq, hsep,
    fun φ hφ τ v' hv' hne hτ hlim => ?_⟩
  · exact ENNReal.toReal_mono
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans_lt
        ((hA n).trans_lt ENNReal.ofReal_lt_top)).ne
      (lintegral_mono_set (prod_mono subset_rfl fun x hx => h.trans hx))
  · exact exists_translatesTo_endLine T (J := fun n => J (φ n)) (P := fun n => P (φ n))
      (D := fun _ => D) (v := fun n => v (φ n)) (γ := fun n => γ (φ n)) (hPφ φ hφ)
      (fun n => hv (φ n))
      (fun k n => hC k (φ n)) (fun n => hA (φ n)) hσ (hwin' φ τ hτ) fun n => hγ (φ n)
  · obtain ⟨w, hw, hline⟩ := hv'
    exact exists_drop_endLine T (J := fun n => J (φ n)) (P := fun n => P (φ n))
      (D := fun _ => D) (v := fun n => v (φ n)) (γ := fun n => γ (φ n)) (hPφ φ hφ)
      (fun n => hv (φ n))
      (fun k n => hC k (φ n)) (fun n => hA (φ n)) hσ (hwin' φ τ hτ) (fun n => hγ (φ n)) hline hlim
      (hquantum v' w hw hline hne)

end FloerAnalysis
