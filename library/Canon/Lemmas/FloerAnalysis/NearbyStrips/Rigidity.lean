/-
Rigidity of a holomorphic disc among the holomorphic maps of narrower strips.
-/
import Canon.Lemmas.FloerAnalysis.NearbyStrips.EdgeMass
import Canon.Lemmas.FloerAnalysis.NearbyStrips.EndMass
import Canon.Lemmas.FloerAnalysis.NearbyStrips.KernelLimit
import Canon.Lemmas.FloerAnalysis.NearbyStrips.StripSize

/-!
# Rigidity of a disc

A holomorphic map of a slightly narrower strip near a holomorphic disc can differ from it by
elements of the kernel of the linearised equation. If this is excluded, the difference is controlled
by its imaginary part on the edges.

## Main results

* `FloerAnalysis.NearbyStrips.exists_gap_le`: the difference is not concentrated at the edges, and
  it is not far away.
* `FloerAnalysis.NearbyStrips.exists_integral_gap_le`: rigidity.
-/

open Filter FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ENNReal Manifold Uniformity

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- An integral of a limit is the limit of the integrals. -/
private theorem setIntegral_eq_zero_of_tendstoUniformlyOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ψ : ℝ × ℝ → F →L[ℝ] ℝ}
    (hψ : Continuous ψ) {x : ℕ → ℝ × ℝ → F} {η : ℝ × ℝ → F} (hη : ContinuousOn η K)
    (hx : ∀ᶠ n in atTop, ContinuousOn (x n) K) (hlim : TendstoUniformlyOn x η atTop K) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n, (∫ q in K, ψ q (x n q)) ^ 2 ≤ ε n) :
    ∫ q in K, ψ q (η q) = 0 := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hη
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have h1 : ∀ᶠ n in atTop, ∀ q ∈ K, ‖x n q‖ ≤ B + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim 1 one_pos] with n hn q hq
    have h2 := hn q hq
    rw [dist_comm, dist_eq_norm] at h2
    linarith [norm_le_norm_add_norm_sub' (x n q) (η q), hB q hq]
  have h3 : Tendsto (fun n => ∫ q in K, ψ q (x n q)) atTop (𝓝 (∫ q in K, ψ q (η q))) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨M * (B + 1), ?_⟩ ?_
    · filter_upwards [hx] with n hn
      exact (hψ.continuousOn.clm_apply hn).aestronglyMeasurable hK.measurableSet
    · filter_upwards [h1] with n hn
      filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
      exact (ψ q).le_of_opNorm_le_of_le (hM q hq) (hn q hq)
    · filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
      exact ((ψ q).continuous.tendsto _).comp (hlim.tendsto_at hq)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((le_of_tendsto_of_tendsto' (h3.pow 2) hε h).antisymm
    (sq_nonneg _))

/-- The size of an integral over a symmetric interval. -/
private theorem abs_integral_eq {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (T : ℝ) :
    |∫ t in (-T)..T, f t| = ∫ t in Icc (-|T|) |T|, f t := by
  have h1 : 0 ≤ ∫ t in Icc (-|T|) |T|, f t := integral_nonneg hf
  rcases le_total 0 T with h | h
  · rw [abs_of_nonneg h] at h1 ⊢
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      abs_of_nonneg h1]
  · rw [abs_of_nonpos h, neg_neg] at h1 ⊢
    rw [intervalIntegral.integral_of_ge (by linarith), ← integral_Icc_eq_integral_Ioc, abs_neg,
      abs_of_nonneg h1]

/-- The size of the imaginary part is not negative. -/
private theorem edgeGap_nonneg {d : ℕ} {X : Type*} (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (ξ : ℝ × ℝ → Fin d → ℂ) (U : ℂ → X) (μ t : ℝ) : 0 ≤ edgeGap Ψ ξ U μ t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : StripSections g p} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
  (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
  (hξ : IsSectionOf Φ ρ ξ u) (hab : Crosses a b)

include hp hp' ha hb hu h hΦ hhol hξ

include hab in
/-- **Most of the difference is in a compact part** of the strip, if the imaginary part on the edges
is small. Lines near the edges have bounded mean squares. -/
theorem exists_gap_le : ∃ K A r₀ ε : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ 0 < ε ∧
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ μ ∈ Ioc 0 ε, ∀ γ ∈ Ioc 0 ε,
      ∀ U : ℂ → SymmetricProductSpace S g,
      IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
      let D (ζ : ℂ) : ℝ := (‖gap Ψ (CR.rep ξ) U ζ‖ / Real.cosh (γ * ζ.im)) ^ 2
      let E (t : ℝ) : ℝ := edgeGap Ψ (CR.rep ξ) U μ t / Real.cosh (γ * t) ^ 2
      let N := ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, D ζ
      ContinuousOn (gap Ψ (CR.rep ξ) U) {ζ | ζ.re ∈ Icc μ (1 - μ)} ∧
      IntegrableOn D {ζ | ζ.re ∈ Icc μ (1 - μ)} ∧ Integrable E ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ r ∈ Icc μ r₀,
        Integrable (fun t => D ⟨1 / 2 + σ * (1 / 2 - r), t⟩) ∧
        ∫ t, D ⟨1 / 2 + σ * (1 / 2 - r), t⟩ ≤ K * ((∫ t, E t) + N)) ∧
      (∫ t, E t ≤ ε * N →
        N ≤ 2 * ∫ ζ in Icc r₀ (1 - r₀) ×ℂ Icc (-A) A, ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2) := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C₂, ℓ₂, hℓ₂, O₂, hO₂, hedge⟩ := exists_edge_le hp hp' h hΦ hhol hξ
  obtain ⟨C₃, T₀, ℓ₃, hℓ₃, O₃, hO₃, hend⟩ :=
    exists_end_le ha hb hu h hhol hξ hab
  obtain ⟨O₁, hO₁, htube⟩ := exists_norm_inverse_sub_le h hu hξ one_pos
  obtain ⟨K, A, r₀, ε₀, hK, hr₀, hr₀ℓ, hε₀, key⟩ := exists_size (F := Fin g → ℂ) (T₀ := T₀)
    (C := max |C₂| |C₃|) (ℓ := min ℓ₂ (1 / 2)) ((abs_nonneg _).trans (le_max_left _ _))
      (by positivity) (min_le_right _ _)
  refine ⟨K, A, r₀, min ε₀ (min (r₀ / 2) ℓ₃), hK, hr₀, lt_min hε₀ (lt_min (half_pos hr₀) hℓ₃),
    O₁ ∩ O₂ ∩ O₃, inter_mem (inter_mem hO₁ hO₂) hO₃, fun μ hμ γ hγ U hU => ?_⟩
  intro D E N
  have hU' {O' : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)}
      (h : O₁ ∩ O₂ ∩ O₃ ⊆ O') : IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) O' μ U :=
    ⟨hU.contMDiffAt, fun ζ hζ => h (hU.mem ζ hζ)⟩
  obtain ⟨hμε, hμr, hμℓ⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).1 hμ.2
  have hμ2 : μ ≤ 1 - μ := by linarith [min_le_right ℓ₂ (1 / 2)]
  have hcont : ContinuousOn (gap Ψ (CR.rep ξ) U) {ζ | ζ.re ∈ Icc μ (1 - μ)} :=
    (hU' fun q hq => hq.1.1).continuousOn_gap h ξ (fun q hq z hz => (htube q hq z hz).1) hμ.1.le
  have hle1 (ζ : ℂ) (hζ : ζ.re ∈ Icc μ (1 - μ)) : ‖gap Ψ (CR.rep ξ) U ζ‖ ≤ 1 :=
    (htube _ ⟨⟨hμ.1.le.trans hζ.1, hζ.2.trans (sub_le_self 1 hμ.1.le)⟩, mem_univ _⟩ _
      (hU.mem ζ hζ).1.1).2.le
  have hline {s : ℝ} (hs : s ∈ Icc μ (1 - μ)) :
      Continuous fun t : ℝ => gap Ψ (CR.rep ξ) U ⟨s, t⟩ :=
    hcont.comp_continuous (Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun t : ℝ => (s, t))) fun t => hs
  have hEc : Continuous (edgeGap Ψ (CR.rep ξ) U μ) :=
    (((TorusChart.coordIm g).continuous.comp (hline ⟨le_rfl, hμ2⟩)).norm.pow 2).add
      (((TorusChart.coordIm g).continuous.comp (hline ⟨hμ2, le_rfl⟩)).norm.pow 2)
  have hE0 := edgeGap_nonneg Ψ (CR.rep ξ) U μ
  have hE : Integrable E := by
    have h1 {s : ℝ} (hs : s ∈ Icc μ (1 - μ)) (t : ℝ) :
        ‖TorusChart.coordIm g (gap Ψ (CR.rep ξ) U ⟨s, t⟩)‖ ≤ ‖TorusChart.coordIm g‖ :=
      (TorusChart.coordIm g).le_of_opNorm_le_of_le le_rfl (hle1 ⟨s, t⟩ hs) |>.trans_eq (mul_one _)
    simp only [E, div_eq_mul_inv]
    refine (integrable_inv_cosh_sq hγ.1.ne').bdd_mul (c := 2 * ‖TorusChart.coordIm g‖ ^ 2)
      hEc.aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hE0 t), two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 ⟨le_rfl, hμ2⟩ t) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h1 ⟨hμ2, le_rfl⟩ t) 2)
  have hmax {C x : ℝ} (hC : |C| ≤ max |C₂| |C₃|) (hx : 0 ≤ x) : C * x ≤ max |C₂| |C₃| * x :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) hx
  have h1 := key μ ⟨hμ.1, by linarith⟩ γ ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩ _ _ hcont hle1 hEc
    hE0 hE
    (fun σ hσ T r₁ hr₁ r hr => (hedge μ hμ.1 U (hU' fun q hq => hq.1.2) σ hσ T r₁
      ⟨hr₁.1, hr₁.2.trans (min_le_left _ _)⟩ r hr).trans (hmax (le_max_left _ _) ?_))
    (fun L hL T hT s hs => (hend μ ⟨hμ.1, hμℓ⟩ U (hU' fun q hq => hq.2) L hL T hT s hs).trans
      (hmax (le_max_right _ _) ?_))
  · refine ⟨hcont, integrableOn_div_cosh_sq hγ.1.ne' hcont hle1, hE,
      fun σ hσ r hr => h1.1 σ hσ r ⟨hr.1, hr.2.trans hr₀ℓ⟩, fun he => h1.2 (he.trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (integral_nonneg fun _ => sq_nonneg _)
  · exact add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ =>
      add_nonneg (sq_nonneg _) (hE0 t)) (intervalIntegral.integral_nonneg hr₁.1.le fun r _ =>
        intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _)
  · exact add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ => hE0 t)
      (mul_nonneg (inv_nonneg.2 (by linarith)) (intervalIntegral.integral_nonneg hμ2 fun s _ =>
        intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _))

variable (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
  (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y)

include hsm hends hab

/-- **Rigidity of a disc**: a holomorphic map of a slightly narrower strip near a disc that does not
move along the kernel of the linearised equation, as seen by the clocks `ψ i`, differs from the disc
by at most a constant times its imaginary part on the edges, in the mean with a weight that decays
slowly. -/
theorem exists_integral_gap_le {m : ℕ}
    {ψ : Fin m → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} (hψ : ∀ i, Continuous (ψ i))
    (hψc : ∀ i, HasCompactSupport (ψ i)) (hψs : ∀ i, tsupport (ψ i) ⊆ Transverse.openStrip)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ q in strip, ψ i q (CR.rep η q) = 0) → η = 0) :
    ∃ C : ℝ, ∃ ε > 0, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ μ ∈ Ioc 0 ε,
      ∀ γ ∈ Ioc 0 ε, ∀ U : ℂ → SymmetricProductSpace S g,
      IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
      let D (ζ : ℂ) : ℝ := (‖gap Ψ (CR.rep ξ) U ζ‖ / Real.cosh (γ * ζ.im)) ^ 2
      let E (t : ℝ) : ℝ := edgeGap Ψ (CR.rep ξ) U μ t / Real.cosh (γ * t) ^ 2
      IntegrableOn D {ζ | ζ.re ∈ Icc μ (1 - μ)} ∧ Integrable E ∧
        ((∀ i, (∫ q in tsupport (ψ i), ψ i q (gap Ψ (CR.rep ξ) U ⟨q.1, q.2⟩)) ^ 2 ≤
            ε * ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, D ζ) →
          ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, D ζ ≤ C * ∫ t, E t) := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨O, hO⟩ : ∃ O : ℕ → Set (SymmetricProductSpace S g × SymmetricProductSpace S g),
      (𝓝ˢ (diagonal (SymmetricProductSpace S g))).HasAntitoneBasis O := by
    have : SecondCountableTopology (SymmetricProductSpace S g) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin g → ℂ) _
    let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S g)
    rw [nhdsSet_diagonal_eq_uniformity]
    exact (𝓤 _).exists_antitone_basis
  obtain ⟨K, A, r₀, ε₀, hK, hr₀, hε₀, O₀, hO₀, key⟩ :=
    exists_gap_le hp hp' ha hb hu h hΦ hhol hξ hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n ≤ min ε₀ 1) ∧
      Tendsto ε atTop (𝓝 0) := by
    have h0 : 0 < min ε₀ 1 := by positivity
    refine ⟨fun n => min (min ε₀ 1) (1 / (n + 1)), fun n => lt_min h0 (by positivity),
      fun n => min_le_left _ _, ?_⟩
    have h1 := (tendsto_const_nhds (x := min ε₀ 1)).min tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [min_eq_right h0.le] at h1
  -- the sequence
  have step (n : ℕ) : ∃ (μ : ℝ) (U : ℂ → SymmetricProductSpace S g) (N : ℝ), 0 < N ∧
      (0 < μ ∧ μ ≤ ε n ∧ IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) (O n ∩ O₀) μ U) ∧
      ContinuousOn (gap Ψ (CR.rep ξ) U) {ζ | ζ.re ∈ Icc μ (1 - μ)} ∧
      (∀ i, (∫ q in tsupport (ψ i), ψ i q (gap Ψ (CR.rep ξ) U ⟨q.1, q.2⟩)) ^ 2 ≤ ε n * N ^ 2) ∧
      (∀ T, ∫ ζ in Icc μ (1 - μ) ×ℂ Icc (-T) T, ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2 ≤
        Real.cosh (ε n * T) ^ 2 * N ^ 2) ∧
      (∀ T, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ r ∈ Icc μ r₀,
        ∫ t in Icc (-T) T, ‖gap Ψ (CR.rep ξ) U ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ ^ 2 ≤
          Real.cosh (ε n * T) ^ 2 * (K * (2 * N ^ 2))) ∧
      (∀ T, ∫ t in Icc (-T) T, edgeGap Ψ (CR.rep ξ) U μ t ≤
        Real.cosh (ε n * T) ^ 2 * (ε n * N ^ 2)) ∧
      N ^ 2 ≤ 2 * ∫ ζ in Icc r₀ (1 - r₀) ×ℂ Icc (-A) A, ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2 := by
    obtain ⟨μ, hμ, γ, hγ, U, hU, h1⟩ := hcon (ε n)⁻¹ (ε n) (hε n) (O n ∩ O₀)
      (inter_mem (hO.1.mem_of_mem trivial) hO₀)
    obtain ⟨k1, k2, k3, k4, k5⟩ := key μ
      ⟨hμ.1, hμ.2.trans ((hε1 n).trans (min_le_left _ _))⟩ γ
        ⟨hγ.1, hγ.2.trans ((hε1 n).trans (min_le_left _ _))⟩ U
          ⟨hU.contMDiffAt, fun ζ hζ => (hU.mem ζ hζ).2⟩
    obtain ⟨h2, h3⟩ := Classical.not_imp.1 fun h2 => h1 ⟨k2, k3, h2⟩
    have hE0 := edgeGap_nonneg Ψ (CR.rep ξ) U μ
    have hE1 (t : ℝ) : 0 ≤ edgeGap Ψ (CR.rep ξ) U μ t / Real.cosh (γ * t) ^ 2 :=
      div_nonneg (hE0 t) (sq_nonneg _)
    have hcosh {T t : ℝ} (ht : t ∈ Icc (-T) T) {x : ℝ} (hx : 0 ≤ x) :
        x ≤ Real.cosh (ε n * T) ^ 2 * (x / Real.cosh (γ * t) ^ 2) := by
      have h4 := Real.cosh_pos (γ * t)
      rw [mul_div_left_comm]
      refine le_mul_of_one_le_right hx ((one_le_div (by positivity)).2
        (pow_le_pow_left₀ h4.le (Real.cosh_le_cosh.2 ?_) 2))
      rw [abs_mul, abs_mul, abs_of_pos hγ.1, abs_of_pos (hε n)]
      exact mul_le_mul hγ.2 ((abs_le.2 ht).trans (le_abs_self T)) (abs_nonneg _) (hε n).le
    obtain ⟨N, hN⟩ : ∃ N, ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)},
      (‖gap Ψ (CR.rep ξ) U ζ‖ / Real.cosh (γ * ζ.im)) ^ 2 = N := ⟨_, rfl⟩
    rw [hN] at h2 h3 k5
    simp only [hN] at k4
    rw [not_le, inv_mul_lt_iff₀ (hε n)] at h3
    have hN0 : 0 < N := pos_of_mul_pos_right ((integral_nonneg hE1).trans_lt h3) (hε n).le
    have hεN : ε n * N ≤ N := mul_le_of_le_one_left hN0.le ((hε1 n).trans (min_le_right _ _))
    refine ⟨μ, U, √N, Real.sqrt_pos.2 hN0, ⟨hμ.1, hμ.2, hU⟩, k1, ?_⟩
    rw [Real.sq_sqrt hN0.le]
    refine ⟨h2, fun T => ?_, fun T σ hσ r hr => ?_, fun T => ?_, k5 (h3.le.trans ?_)⟩
    · rw [← hN]
      refine setIntegral_le_mul (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
        (fun ζ hζ => hζ.1) (sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) k2
          fun ζ hζ => ?_
      rw [div_pow]
      exact hcosh hζ.2 (sq_nonneg _)
    · obtain ⟨k6, k7⟩ := k4 σ hσ r hr
      refine (setIntegral_le_mul measurableSet_Icc (subset_univ _) (sq_nonneg _)
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) k6.integrableOn fun t ht => ?_).trans
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      · rw [div_pow]
        exact hcosh ht (sq_nonneg _)
      · rw [Measure.restrict_univ]
        exact k7.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    · refine (setIntegral_le_mul measurableSet_Icc (subset_univ _) (sq_nonneg _) hE0 hE1
        k3.integrableOn fun t ht => hcosh ht (hE0 t)).trans
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [Measure.restrict_univ]
      exact h3.le
    · exact mul_le_mul_of_nonneg_right ((hε1 n).trans (min_le_left _ _)) hN0.le
  choose μ U N hN h1 hcont h2 h3 h4 h5 h6 using step
  have hcosh (T : ℝ) : ∀ᶠ n in atTop, Real.cosh (ε n * T) ^ 2 ≤ 2 := by
    have k1 : Tendsto (fun n => Real.cosh (ε n * T) ^ 2) atTop (𝓝 1) := by
      have k2 := ((Real.continuous_cosh.tendsto _).comp (hε2.mul_const T)).pow 2
      rwa [zero_mul, Real.cosh_zero, one_pow] at k2
    exact (k1.eventually_lt_const one_lt_two).mono fun n => le_of_lt
  have hmul {n : ℕ} {x y z : ℝ} (hx : x ≤ 2) (hy : 0 ≤ y) (hyz : 2 * y ≤ z) :
      x * (y * N n ^ 2) ≤ z * N n ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hx hy).trans hyz) (sq_nonneg _)
  have hU : IsApproaching Ψ (CR.rep ξ) (fun ζ => stripForm u (ζ.re, ζ.im)) (max 2 (2 * (K * 2)))
      r₀ μ N U := by
    refine ⟨hr₀, fun n => (h1 n).1, hN, squeeze_zero (fun n => (h1 n).1.le)
      (fun n => (h1 n).2.1) hε2, fun O' hO' => ?_, fun T => ?_, fun T => ?_, fun T => ?_⟩
    · filter_upwards [hO.eventually_subset hO'] with n hn
      exact ⟨(h1 n).2.2.contMDiffAt, fun ζ hζ => hn ((h1 n).2.2.mem ζ hζ).1⟩
    · filter_upwards [hcosh T] with n hn
      have k1 := h3 n T
      rw [← one_mul (N n ^ 2)] at k1
      exact k1.trans (hmul hn zero_le_one ((mul_one _).trans_le (le_max_left _ _)))
    · filter_upwards [hcosh |T|] with n hn σ hσ r hr
      have k1 := h4 n |T| σ hσ r hr
      rw [← mul_assoc K] at k1
      refine (le_abs_self _).trans ((abs_integral_eq (fun _ => sq_nonneg _) T).trans_le
        (k1.trans (hmul hn (by positivity) (le_max_right _ _))))
    · refine squeeze_zero_norm' ?_ ((hε2.const_mul 2).trans_eq (by rw [mul_zero]))
      filter_upwards [hcosh |T|] with n hn
      rw [norm_div, Real.norm_of_nonneg (sq_nonneg (N n)), div_le_iff₀ (pow_pos (hN n) 2),
        Real.norm_eq_abs, abs_integral_eq (edgeGap_nonneg _ _ _ _)]
      exact (h5 n |T|).trans (hmul hn (hε n).le le_rfl)
  obtain ⟨φ, hφ, η, hη, hlim⟩ :=
    hU.exists_linearisation_eq_zero hp hp' h hΦ hhol hsm hends hξ
  have hη0 : η = 0 := by
    refine hker η hη fun i => ?_
    have hsub : tsupport (ψ i) ⊆ strip :=
      (hψs i).trans fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, mem_univ _⟩
    have hstrip : MeasurableSet strip := measurableSet_Icc.prod .univ
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hstrip hsub fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport hq.2, zero_apply]]
    obtain ⟨δ, hδ, hδψ⟩ := (hψc i).isCompact.exists_forall_le'
      (f := fun q : ℝ × ℝ => min q.1 (1 - q.1)) (by fun_prop) (a := 0)
        fun q hq => lt_min (hψs i hq).1.1 (sub_pos.2 (hψs i hq).1.2)
    refine setIntegral_eq_zero_of_tendstoUniformlyOn (hψc i).isCompact (hψ i)
      ((CR.continuousOn_rep η).mono hsub) ?_ (hlim _ (hψc i).isCompact (hψs i))
      (hε2.comp hφ.tendsto_atTop) fun n => ?_
    · filter_upwards [hφ.tendsto_atTop.eventually (hU.tendsto.eventually_le_const hδ)] with n hn
      have k1 : ContinuousOn (fun q : ℝ × ℝ => gap Ψ (CR.rep ξ) (U (φ n)) ⟨q.1, q.2⟩)
          (tsupport (ψ i)) :=
        (hcont (φ n)).comp Complex.equivRealProdCLM.symm.continuous.continuousOn fun q hq => by
          have k1 := le_min_iff.1 (hδψ q hq)
          exact ⟨hn.trans k1.1, (by linarith : q.1 ≤ 1 - μ (φ n))⟩
      exact k1.const_smul (N (φ n))⁻¹
    · have k1 := pow_pos (hN (φ n)) 2
      simp only [map_smul, smul_eq_mul, integral_const_mul, mul_pow, inv_pow, Function.comp_apply]
      rw [inv_mul_le_iff₀ k1, mul_comm]
      exact h2 (φ n) i
  -- but it is not zero
  set Q := Icc r₀ (1 - r₀) ×ℂ Icc (-A) A
  have hQ : volume Q < ⊤ := (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, 2 * (δ ^ 2 * volume.real Q) < 1 := by
    have k1 : Tendsto (fun δ : ℝ => 2 * (δ ^ 2 * volume.real Q)) (𝓝 0) (𝓝 0) := by
      have k2 : Continuous fun δ : ℝ => 2 * (δ ^ 2 * volume.real Q) := by fun_prop
      simpa using k2.tendsto 0
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (k1.eventually_lt_const one_pos))).exists
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (hlim (Icc r₀ (1 - r₀) ×ˢ Icc (-A) A)
    (isCompact_Icc.prod isCompact_Icc) (prod_mono
      (fun s hs => ⟨hr₀.trans_le hs.1, by linarith [hs.2]⟩) (subset_univ _))) δ hδ0).exists
  have k1 (ζ : ℂ) (hζ : ζ ∈ Q) : ‖‖gap Ψ (CR.rep ξ) (U (φ n)) ζ‖ ^ 2‖ ≤ (N (φ n) * δ) ^ 2 := by
    have k2 := hn (ζ.re, ζ.im) hζ
    rw [hη0, map_zero, Pi.zero_apply, dist_zero_left, norm_smul, norm_inv,
      Real.norm_of_nonneg (hN _).le, inv_mul_lt_iff₀ (hN _)] at k2
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) k2.le 2
  have k2 := (h6 (φ n)).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (norm_setIntegral_le_of_norm_le_const hQ k1)) zero_le_two)
  have k3 := mul_lt_mul_of_pos_left hδ (pow_pos (hN (φ n)) 2)
  linarith

end FloerAnalysis.NearbyStrips
