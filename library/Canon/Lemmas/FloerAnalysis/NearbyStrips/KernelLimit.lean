/-
The limits of the differences of holomorphic maps are in the kernel of the linearised equation.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.WeakKernel
import Canon.Lemmas.FloerAnalysis.NearbyStrips.EdgeLimit
import Canon.Lemmas.FloerAnalysis.NearbyStrips.InnerLimit
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointLimit

/-!
# The limit is in the kernel

Let holomorphic maps of slightly narrower strips tend to a holomorphic disc. A limit of their
differences from it, divided by their size, is square-integrable, a solution of the linearised
equation inside the strip, and real on the edges in the weak sense. So it is in the kernel of the
linearised equation.

## Main result

* `FloerAnalysis.NearbyStrips.IsApproaching.exists_linearisation_eq_zero`
-/

open Complex FloerAnalysis.GenericCurves FloerAnalysis.TR Filter HeegaardFloer MeasureTheory Metric
open Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R C ℓ : ℝ} {μ N : ℕ → ℝ} {U : ℕ → ℂ → X}

/-- A subsequence approaches, too. -/
theorem IsApproaching.comp {q : ℂ → X} {ξ : ℝ × ℝ → Fin d → ℂ}
    (hU : IsApproaching Ψ ξ q C ℓ μ N U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsApproaching Ψ ξ q C ℓ (μ ∘ φ) (N ∘ φ) (U ∘ φ) where
  pos := hU.pos
  width_pos _ := hU.width_pos _
  size_pos _ := hU.size_pos _
  tendsto := hU.tendsto.comp hφ
  isNearbyStrip O hO := hφ.eventually (hU.isNearbyStrip O hO)
  integral_le T := hφ.eventually (hU.integral_le T)
  integral_line_le T := hφ.eventually (hU.integral_line_le T)
  tendsto_edge T := (hU.tendsto_edge T).comp hφ

variable [T2Space X]

/-- The limit of the differences is square-integrable. -/
theorem IsApproaching.memLp_two (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hU : IsApproaching Ψ (CR.rep ξ) (fun ζ => stripForm u (ζ.re, ζ.im)) C ℓ μ N U)
    {η : ℝ × ℝ → Fin d → ℂ} (hη : ContinuousOn η Transverse.openStrip)
    (hlim : ∀ K, IsCompact K → K ⊆ Transverse.openStrip →
      TendstoUniformlyOn (fun n q => (N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨q.1, q.2⟩) η atTop K) :
    MemLp η 2 (volume.restrict strip) := by
  have h1 {a T : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) :
      ∫ q in Icc a (1 - a) ×ˢ Icc (-T) T, ‖η q‖ ^ 2 ≤ C := by
    set K : Set (ℝ × ℝ) := Icc a (1 - a) ×ˢ Icc (-T) T
    have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKs : K ⊆ Transverse.openStrip :=
      prod_mono (Icc_subset_Ioo ha.1 (by linarith [ha.1])) (subset_univ _)
    set f : ℕ → ℝ × ℝ → Fin d → ℂ := fun n q => (N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨q.1, q.2⟩ with hf
    have h2 : ∀ᶠ n in atTop, ContinuousOn (f n) K ∧ ∫ q in K, ‖f n q‖ ^ 2 ≤ C := by
      filter_upwards [hU.integral_le T, hU.tendsto.eventually (gt_mem_nhds ha.1),
        hU.eventually_continuousOn h hξ T] with n h2 h3 h4
      have h5 : Icc a (1 - a) ⊆ Icc (μ n) (1 - μ n) := Icc_subset_Icc h3.le (by linarith)
      have h6 : MapsTo (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) K
          (Icc (μ n) (1 - μ n) ×ℂ Icc (-T) T) := fun q hq => ⟨h5 hq.1, hq.2⟩
      refine ⟨(h4.comp equivRealProdCLM.symm.continuous.continuousOn h6).const_smul (N n)⁻¹, ?_⟩
      have h7 : ∫ q in K, ‖gap Ψ (CR.rep ξ) (U n) ⟨q.1, q.2⟩‖ ^ 2 =
          ∫ ζ in Icc a (1 - a) ×ℂ Icc (-T) T, ‖gap Ψ (CR.rep ξ) (U n) ζ‖ ^ 2 :=
        volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
          measurableEquivRealProd.symm.measurableEmbedding
            (fun ζ => ‖gap Ψ (CR.rep ξ) (U n) ζ‖ ^ 2) (Icc a (1 - a) ×ℂ Icc (-T) T)
      simp_rw [hf, norm_smul, mul_pow]
      rw [integral_const_mul, h7, norm_inv, inv_pow, Real.norm_of_nonneg (hU.size_pos n).le,
        inv_mul_le_iff₀ (pow_pos (hU.size_pos n) 2), mul_comm]
      refine (setIntegral_mono_set ((h4.norm.pow 2).integrableOn_compact
        (isCompact_Icc.reProdIm isCompact_Icc)) (.of_forall fun ζ => sq_nonneg _)
          (reProdIm_subset_iff.2 (prod_mono h5 Subset.rfl)).eventuallyLE).trans h2
    obtain ⟨b, hb⟩ := hKc.exists_bound_of_continuousOn (hη.mono hKs)
    have h3 : Tendsto (fun n => ∫ q in K, ‖f n q‖ ^ 2) atTop (𝓝 (∫ q in K, ‖η q‖ ^ 2)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (b + 1) ^ 2)
        (h2.mono fun n hn => (hn.1.norm.pow 2).aestronglyMeasurable hKc.measurableSet) ?_ ?_ ?_
      · filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim K hKc hKs) 1 one_pos] with n hn
        filter_upwards [ae_restrict_mem hKc.measurableSet] with q hq
        have h4 := hn q hq
        rw [dist_comm, dist_eq_norm] at h4
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by linarith [norm_le_norm_sub_add (f n q) (η q), hb q hq]) 2
      · exact integrableOn_const hKc.measure_ne_top
      · filter_upwards [ae_restrict_mem hKc.measurableSet] with q hq
        exact ((hlim K hKc hKs).tendsto_at hq).norm.pow 2
    exact le_of_tendsto h3 (h2.mono fun n hn => hn.2)
  have hres : volume.restrict Transverse.openStrip = volume.restrict strip := restrict_openStrip
  rw [← hres, memLp_two_iff_integrable_sq_norm
    (hη.aestronglyMeasurable Transverse.isOpen_openStrip.measurableSet)]
  set a : ℕ → ℝ := fun k => 1 / (k + 3)
  have ha1 (k : ℕ) : a k ∈ Ioo 0 (1 / 2) :=
    ⟨by positivity, one_div_lt_one_div_of_lt two_pos (by linarith [k.cast_nonneg (α := ℝ)])⟩
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hK (k : ℕ) : IsCompact (Icc (a k) (1 - a k) ×ˢ Icc (-(k : ℝ)) k) :=
    isCompact_Icc.prod isCompact_Icc
  have hKs (k : ℕ) : Icc (a k) (1 - a k) ×ˢ Icc (-(k : ℝ)) k ⊆ Transverse.openStrip :=
    prod_mono (Icc_subset_Ioo (ha1 k).1 (by linarith [(ha1 k).1])) (subset_univ _)
  refine AECover.integrable_of_integral_norm_bounded (l := atTop)
    (φ := fun k : ℕ => Icc (a k) (1 - a k) ×ˢ Icc (-(k : ℝ)) k) ⟨?_, fun k => (hK k).measurableSet⟩
      C (fun k => ?_) (.of_forall fun k => ?_)
  · filter_upwards [ae_restrict_mem Transverse.isOpen_openStrip.measurableSet] with q hq
    filter_upwards [ha0.eventually (gt_mem_nhds hq.1.1), ha0.eventually
      (gt_mem_nhds (sub_pos.2 hq.1.2)), tendsto_natCast_atTop_atTop.eventually_ge_atTop |q.2|]
      with k h2 h3 h4
    exact ⟨⟨h2.le, by linarith⟩, abs_le.1 h4⟩
  · rw [IntegrableOn, Measure.restrict_restrict_of_subset (hKs k)]
    exact ((hη.mono (hKs k)).norm.pow 2).integrableOn_compact (hK k)
  · rw [Measure.restrict_restrict_of_subset (hKs k)]
    simpa using h1 (ha1 k)

variable [CompactSpace X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The limit is in the kernel** of the linearised equation. -/
theorem IsApproaching.exists_linearisation_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hU : IsApproaching Ψ (CR.rep ξ) (fun ζ => stripForm u (ζ.re, ζ.im)) C ℓ μ N U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ η : StripSections d p, linearisation Φ (complexStructurePath _) ξ η = 0 ∧
        ∀ K, IsCompact K → K ⊆ Transverse.openStrip → TendstoUniformlyOn
          (fun n q => (N (φ n))⁻¹ • gap Ψ (CR.rep ξ) (U (φ n)) ⟨q.1, q.2⟩) (CR.rep η) atTop K := by
  obtain ⟨φ, hφ, η, hη, h0, hlim⟩ := hU.exists_tendsto h hξ hhol
  have hU' := hU.comp hφ.tendsto_atTop
  have hJ := isAlmostComplexPath_complexStructurePath (d := d) (X := X)
  have hη2 := hU'.memLp_two h hξ hη.continuousOn hlim
  obtain ⟨A, B, -, -, -, -, -, hD⟩ :=
    exists_linearisation_eq_linOperator hp hp' hJ h hΦ hsm hends hξ
  obtain ⟨η', hη', he⟩ := GenericCurves.exists_linearisation_eq_zero hp hp' hJ h hΦ hsm hends hξ hη2
    fun w g hw => by
      obtain ⟨h1, h2⟩ := hU'.tendsto_integral_edge hp hp' h hΦ hhol hξ hlim hw.contDiff
        hw.hasCompactSupport hw.apply_eq_zero
      exact hw.integral_eq_zero hD hη hη2 h0 h1 h2
  have hres : volume.restrict Transverse.openStrip = volume.restrict strip := restrict_openStrip
  rw [← hres] at he
  exact ⟨φ, hφ, η', hη', fun K hK hKs => (hlim K hK hKs).congr_right fun q hq =>
    Measure.eqOn_open_of_ae_eq he Transverse.isOpen_openStrip hη.continuousOn
      ((CR.continuousOn_rep η').mono Transverse.openStrip_subset_strip) (hKs hq)⟩

end FloerAnalysis.NearbyStrips
