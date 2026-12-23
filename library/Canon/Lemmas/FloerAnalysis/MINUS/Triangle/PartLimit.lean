/-
Limits with points of concentration on a part of the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChartLimit

/-!
# Limits on a part of the strip

On an open part of the strip a limit with points of concentration is one of values and first
derivatives off finitely many points, at which squares keep a fixed amount of the Dirichlet
integral and off which small squares keep none.  Limits of one sequence that are continuous agree.

## Main definitions

* `FloerAnalysis.IsPartLimit`: the limit on a part of the strip.

## Main results

* `FloerAnalysis.IsStripTarget.exists_subseq_isPartLimit`: solutions have such limits.
* `FloerAnalysis.eqOn_of_tendsto_off_finite`: two limits agree.
* `FloerAnalysis.IsPartLimit.mem_of_eventually`: where energy stays there is concentration.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The maps `f n` converge on the part `O` of the strip to `g` with first derivatives off the
finite set `B`; at its points squares keep the amount `q` of the Dirichlet integral and off it
small squares keep none. -/
structure IsPartLimit (f : ℕ → ℝ × ℝ → W) (O : Set (ℝ × ℝ)) (q : ℝ) (B : Set (ℝ × ℝ))
    (g : ℝ × ℝ → W) : Prop where
  /-- There are finitely many points of concentration. -/
  finite : B.Finite
  /-- They lie in the part. -/
  subset : B ⊆ O ∩ Icc (0 : ℝ) 1 ×ˢ univ
  /-- Off them the maps converge. -/
  tendsto : TendstoLocallyUniformlyOn f g atTop ((O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)
  /-- Off them the derivatives converge. -/
  tendsto_fderiv : TendstoLocallyUniformlyOn
    (fun n => fderivWithin ℝ (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ univ)) atTop ((O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)
  /-- The Dirichlet integral concentrates at them. -/
  concentrates : ∀ z ∈ B, ∀ r > 0,
    ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (f n) z r
  /-- Elsewhere it does not. -/
  quiet : ∀ z ∈ (O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B, ∀ η > 0, ∃ r > 0,
    ∀ᶠ n in atTop, squareIntegral (f n) z r ≤ ENNReal.ofReal η

variable {f : ℕ → ℝ × ℝ → W} {O : Set (ℝ × ℝ)} {q : ℝ} {B : Set (ℝ × ℝ)} {g : ℝ × ℝ → W}

/-- The limit passes to subsequences and to smaller amounts. -/
theorem IsPartLimit.comp_subseq (h : IsPartLimit f O q B g) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {q' : ℝ} (hq : q' ≤ q) : IsPartLimit (fun n => f (φ n)) O q' B g where
  finite := h.finite
  subset := h.subset
  tendsto U hU z hz := (h.tendsto U hU z hz).imp fun _ ht =>
    ⟨ht.1, hφ.tendsto_atTop.eventually ht.2⟩
  tendsto_fderiv U hU z hz := (h.tendsto_fderiv U hU z hz).imp fun _ ht =>
    ⟨ht.1, hφ.tendsto_atTop.eventually ht.2⟩
  concentrates z hz r hr := (hφ.tendsto_atTop.eventually (h.concentrates z hz r hr)).mono
    fun _ hn => (ENNReal.ofReal_le_ofReal hq).trans hn
  quiet z hz η hη := (h.quiet z hz η hη).imp fun _ hr =>
    ⟨hr.1, hφ.tendsto_atTop.eventually hr.2⟩

/-- The limit may be changed to one that agrees with it on the part. -/
theorem IsPartLimit.congr_right (h : IsPartLimit f O q B g) {g' : ℝ × ℝ → W}
    (heq : EqOn g' g (O ∩ Icc (0 : ℝ) 1 ×ˢ univ)) (hO : IsOpen O) : IsPartLimit f O q B g' where
  finite := h.finite
  subset := h.subset
  tendsto := h.tendsto.congr_right fun z hz => (heq hz.1).symm
  tendsto_fderiv := h.tendsto_fderiv.congr_right fun z hz => by
    refine (Filter.EventuallyEq.fderivWithin_eq ?_ (heq hz.1)).symm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz.1.1)]
      with p hp hpO using heq ⟨hpO, hp⟩
  concentrates := h.concentrates
  quiet := h.quiet

/-- A point of the part at which every square eventually carries more than a fixed amount is one
of concentration. -/
theorem IsPartLimit.mem_of_eventually (h : IsPartLimit f O q B g) {z : ℝ × ℝ}
    (hz : z ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ univ) {η : ℝ} (hη : 0 < η)
    (hbig : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η < squareIntegral (f n) z r) : z ∈ B := by
  by_contra hzB
  obtain ⟨r, hr, hsmall⟩ := h.quiet z ⟨hz, hzB⟩ η hη
  obtain ⟨n, hn, hn'⟩ := (hsmall.and (hbig r hr)).exists
  exact hn'.not_ge hn

omit [NormedSpace ℝ W] in
/-- Two continuous maps on a part of the strip to which one sequence converges off finitely many
points agree there. -/
theorem eqOn_of_tendsto_off_finite {g' : ℝ × ℝ → W} (hO : IsOpen O)
    (hg : ContinuousOn g (O ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hg' : ContinuousOn g' (O ∩ Icc (0 : ℝ) 1 ×ˢ univ)) {F : Set (ℝ × ℝ)} (hF : F.Finite)
    (h : ∀ z ∈ (O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ F, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (h' : ∀ z ∈ (O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ F, Tendsto (fun n => f n z) atTop (𝓝 (g' z))) :
    EqOn g g' (O ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hΩ
  have hΩS : Ω ⊆ Icc (0 : ℝ) 1 ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl
  refine EqOn.of_subset_closure (s := (O ∩ Ω) \ F) (fun z hz => tendsto_nhds_unique
    (h z ⟨⟨hz.1.1, hΩS hz.1.2⟩, hz.2⟩) (h' z ⟨⟨hz.1.1, hΩS hz.1.2⟩, hz.2⟩)) hg hg'
    (sdiff_subset.trans (inter_subset_inter_right _ hΩS)) fun z hz => ?_
  have hcl : z ∈ closure (O ∩ Ω) := hO.inter_closure ⟨hz.1, by
    rw [hΩ, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact hz.2⟩
  refine closure_minimal ?_ isClosed_closure hcl
  have hd : Dense (Fᶜ : Set (ℝ × ℝ)) := by
    rw [compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite hF
  rw [sdiff_eq]
  exact hd.open_subset_closure_inter (hO.inter (isOpen_Ioo.prod isOpen_univ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W}

/-- **Solutions have such limits.**  Solutions for one structure of a family, with bounded
Dirichlet integral, on domains that eventually contain a square about each point of an open part
of the strip have a subsequence with a limit there, a solution of finite Dirichlet integral. -/
theorem IsStripTarget.exists_subseq_isPartLimit (T : IsStripTarget (E := E) T₀ T₁ e)
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hinf : (D ∩ Icc (0 : ℝ) 1 ×ˢ univ).Infinite)
    {F : Unit → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hF : IsStructureFamily T₀ T₁ F) {v : ℕ → ℝ × ℝ → X} {D' : ℕ → Set (ℝ × ℝ)}
    (hv : ∀ n, IsStripSolution T₀ T₁ (F ()) (D' n) (v n))
    (hexh : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D' n)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) :
    ∃ (q : ℝ) (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), 0 < q ∧ StrictMono ψ ∧
      IsStripSolution T₀ T₁ (F ()) D w ∧
      IsPartLimit (fun n => e ∘ v (ψ n)) D q B (e ∘ w) ∧
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  obtain ⟨q, ψ, B, w, hq, hψ, hBf, hBS, hw, hval, hder, hconc, hquiet, hwA⟩ :=
    T.exists_subseq_removed_on hD hinf hF (m := fun _ => ()) (m' := ())
      (fun x z hz y hy => by
        have hc := (hF.continuousOn_chartCoeff () (IsManifold.chart_mem_maximalAtlas x)).comp
          (f := fun y : E => (z, y)) (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => ⟨hz.2, hy⟩
        exact ((hc.continuousAt ((chartAt E x).open_target.mem_nhds hy)).tendsto).comp tendsto_snd)
      hv hexh hA
  exact ⟨q, ψ, B, w, hq, hψ, hw, ⟨hBf, hBS, hval, hder, hconc, hquiet⟩, hwA⟩

end FloerAnalysis
