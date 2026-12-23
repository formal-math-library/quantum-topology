/-
The difference of two holomorphic maps of a strip on the vertical lines near an edge.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Coordinates
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Tube
import Canon.Lemmas.FloerAnalysis.NearbyStrips.VerticalLines

/-!
# The difference on vertical lines

The integrals of a holomorphic map over vertical lines, against linear forms, hardly depend on the
line. In holomorphic coordinates this holds for the difference of a holomorphic disc and a
holomorphic map near it. So it holds up to small errors in a chart family along the disc.

## Main results

* `FloerAnalysis.NearbyStrips.integral_clm_sub`: the integrals of a holomorphic map.
* `FloerAnalysis.NearbyStrips.exists_abs_integral_sub_le`: the integrals of the difference.
-/

open Complex FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A linear form in the vertical direction, applied to a holomorphic map. -/
private theorem contDiffAt_clm_and_fderiv {l : ℝ → E →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) {h : ℂ → E}
    {p : ℝ × ℝ} (hh : p.2 ∈ tsupport l → AnalyticAt ℂ h ⟨p.1, p.2⟩) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => l p.2 (h ⟨p.1, p.2⟩)) p ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ => l p.2 (h ⟨p.1, p.2⟩)) p v =
        v.2 • deriv l p.2 (h ⟨p.1, p.2⟩) + l p.2 ((⟨v.1, v.2⟩ : ℂ) • deriv h ⟨p.1, p.2⟩) := by
  by_cases hp : p.2 ∈ tsupport l
  · have h1 := ((hh hp).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
      equivRealProdCLM.symm.hasFDerivAt
    have h2 := (hl.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    refine ⟨((hl.comp contDiff_snd).contDiffAt.of_le (by simp)).clm_apply
      (((hh hp).contDiffAt.restrict_scalars ℝ).comp p
        equivRealProdCLM.symm.contDiff.contDiffAt), fun v => ?_⟩
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h2.clm_apply h1).fderiv).trans ?_
    simp [fderiv_eq_smul_deriv]
    exact add_comm _ _
  · have h1 := notMem_tsupport_iff_eventuallyEq.1 hp
    have h2 : (fun p : ℝ × ℝ => l p.2 (h ⟨p.1, p.2⟩)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuousAt_snd.eventually h1] with q hq
      rw [hq]
      rfl
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h2, fun v => ?_⟩
    rw [h2.fderiv_eq, h1.eq_of_nhds, h1.deriv_eq]
    simp

/-- The integral of a holomorphic map against linear forms hardly depends on the line. -/
theorem integral_clm_sub {l : ℝ → E →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) (hlc : HasCompactSupport l)
    {h : ℂ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport l → AnalyticAt ℂ h z) :
    (∫ t, l t (h ⟨b, t⟩)) - ∫ t, l t (h ⟨a, t⟩) =
      ∫ s in a..b, ∫ t, deriv l t (I • h ⟨s, t⟩) := by
  have h1 (s) (hs : s ∈ Icc a b) (t : ℝ) := contDiffAt_clm_and_fderiv hl (p := (s, t))
    fun ht => hh ⟨s, t⟩ hs ht
  have h2 (s) (hs : s ∈ Icc a b) (t : ℝ) := contDiffAt_clm_and_fderiv hl (p := (s, t))
    (h := fun z => I • h z) fun ht => (hh ⟨s, t⟩ hs ht).const_smul
  have h0 (h : ℂ → E) (s : ℝ) (t : ℝ) (ht : t ∉ tsupport l) : l t (h ⟨s, t⟩) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport ht]
    rfl
  rw [integral_sub_integral hab hlc.isCompact (fun s hs t => (h1 s hs t).1)
    (fun s hs t => (h2 s hs t).1) (h0 h) (h0 fun z => I • h z)]
  refine intervalIntegral.integral_congr fun s hs => integral_congr_ae (.of_forall fun t => ?_)
  rw [uIcc_of_le hab] at hs
  simp only [(h1 s hs t).2, (h2 s hs t).2]
  by_cases ht : t ∈ tsupport l
  · have h3 : deriv (fun z => I • h z) ⟨s, t⟩ = I • deriv h ⟨s, t⟩ :=
      deriv_const_smul _ (hh ⟨s, t⟩ hs ht).differentiableAt
    have h5 : (⟨0, 1⟩ : ℂ) = I := rfl
    have h6 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    rw [h3, h5, h6, smul_smul, I_mul_I]
    simp
  · simp [image_eq_zero_of_notMem_tsupport ht]

end Line

variable {d : ℕ}

/-- A real linear map that is bounded below has an inverse. -/
private theorem exists_inverse {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : ℝ}
    (hL : ∀ v, ‖v‖ ≤ K * ‖L v‖) :
    ∃ M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ v, M (L v) = v) ∧ ∀ v, ‖M v‖ ≤ K * ‖v‖ := by
  have h1 : Function.Injective (L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ((hL v).trans_eq ?_)
    rw [show L v = 0 from hv, norm_zero, mul_zero]
  set e := LinearEquiv.ofInjectiveEndo _ h1
  refine ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap, e.symm_apply_apply, fun v => ?_⟩
  refine (hL (e.symm v)).trans_eq ?_
  rw [show L (e.symm v) = v from e.apply_symm_apply v]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The difference is continuous on the vertical lines. -/
theorem IsNearbyStrip.continuous_gap {O : Set (X × X)} {μ : ℝ} {U : ℂ → X}
    (hU : IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (ξ : StripSections d p)
    (hO : ∀ q ∈ strip, ∀ z, (stripForm u q, z) ∈ O → (q, z) ∈ W) (hμ : 0 < μ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hs : s ∈ Icc μ (1 / 2)) :
    Continuous fun t => gap Ψ (CR.rep ξ) U ⟨1 / 2 + σ * (1 / 2 - s), t⟩ := by
  refine (hU.continuousOn_gap h ξ hO hμ.le).comp_continuous (f := fun t : ℝ =>
    (⟨1 / 2 + σ * (1 / 2 - s), t⟩ : ℂ)) (equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)) fun t => ?_
  obtain rfl | rfl := hσ
  · exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1]⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hp : 2 < p) (hp' : p ≠ ⊤)
  (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
  (hξ : IsSectionOf Φ ρ ξ u)
include hp hp' h hΦ hhol hξ

/-- Near an edge the integrals of the difference over vertical lines, against linear forms with a
small support, hardly depend on the line. -/
private theorem exists_local {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc 0 (1 / 4), ∃ O ∈ 𝓝ˢ (diagonal X),
      (∀ q ∈ strip, ∀ z, (stripForm u q, z) ∈ O → (q, z) ∈ W) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ (t₀ : ℝ) (l : ℝ → (Fin d → ℂ) →L[ℝ] ℝ),
      ContDiff ℝ ∞ l → tsupport l ⊆ closedBall t₀ δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ > 0, ∀ U : ℂ → X,
        IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U → ∀ r ∈ Icc μ δ, ∀ B : ℝ,
          let D (r t : ℝ) := gap Ψ (CR.rep ξ) U ⟨1 / 2 + σ * (1 / 2 - r), t⟩
          (∀ s ∈ Icc μ r, ∫ t in closedBall t₀ δ, ‖D s t‖ ≤ B) →
            |(∫ t, l t (D r t)) - ∫ t, l t (D μ t)| ≤
              ε * (∫ t, ‖l t‖ * (‖D r t‖ + ‖D μ t‖)) + C * B * r := by
  obtain ⟨K, hK⟩ := exists_coordinates hp hp' h hΦ hξ
  obtain ⟨δ, hδ, O, hO, hc⟩ := hK (ε / (|K| + 1)) (by positivity)
  have hOW (q) (hq : q ∈ strip) (z) (hz : (stripForm u q, z) ∈ O) : (q, z) ∈ W := by
    obtain ⟨N, F, L, -, -, -, -, h4⟩ := hc q hq
    exact (h4 q hq (by simpa using hδ.le) z hz).2.2.1
  refine ⟨min δ (1 / 4), ⟨by positivity, min_le_right _ _⟩, O, hO, hOW, fun σ hσ t₀ l hl hls => ?_⟩
  obtain ⟨N, F, L, hN, hF, hL, -, h1⟩ := hc (1 / 2 + σ / 2, t₀)
    (by obtain rfl | rfl := hσ <;> norm_num [strip])
  obtain ⟨M, hM, hMK⟩ := exists_inverse fun v => (hL v).1
  set l' : ℝ → (Fin d → ℂ) →L[ℝ] ℝ := fun t => (l t).comp M with hl'
  have hl's : ContDiff ℝ ∞ l' := hl.clm_comp contDiff_const
  have hl't : tsupport l' ⊆ tsupport l := closure_mono fun t ht h => ht (by simp [hl', h])
  have hl'c : HasCompactSupport l' := (isCompact_closedBall t₀ _).of_isClosed_subset
    (isClosed_tsupport l') (hl't.trans hls)
  obtain ⟨C, hC⟩ := (hl's.continuous_deriv (by simp)).bounded_above_of_compact_support hl'c.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK0 : 0 ≤ |K| + 1 := by positivity
  refine ⟨C * (|K| + 1 + ε), by positivity, ?_⟩
  intro μ hμ U hU r hr B D hB
  set q : ℂ → X := fun ζ => stripForm u (ζ.re, ζ.im) with hq
  set f : ℂ → Fin d → ℂ := fun ζ => F (U ζ) - F (q ζ) with hf
  set e : ℝ → ℝ := fun s => 1 / 2 + σ * (1 / 2 - s) with he
  have hr4 : r ≤ 1 / 4 := hr.2.trans (min_le_right _ _)
  have hrδ : r ≤ δ := hr.2.trans (min_le_left _ _)
  have he1 {s : ℝ} (hs : s ∈ Icc μ r) : e s ∈ Icc μ (1 - μ) ∧ |e s - (1 / 2 + σ / 2)| ≤ δ := by
    simp only [he, mem_Icc, abs_le] at hs ⊢
    obtain rfl | rfl := hσ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h2 (s) (hs : s ∈ Icc μ r) (t) (ht : t ∈ tsupport l) : AnalyticAt ℂ f ⟨e s, t⟩ ∧
      ‖f ⟨e s, t⟩‖ ≤ (|K| + 1 + ε) * ‖D s t‖ ∧ ‖M (f ⟨e s, t⟩) - D s t‖ ≤ ε * ‖D s t‖ := by
    obtain ⟨h3, h4⟩ := he1 hs
    have h5 : (e s, t) ∈ strip := ⟨⟨hμ.le.trans h3.1, by linarith [h3.2]⟩, mem_univ _⟩
    obtain ⟨h6, h7, -, h9⟩ := h1 (e s, t) h5 (max_le h4 ((hls ht).trans (min_le_left _ _)))
      (U ⟨e s, t⟩) (hU.mem ⟨e s, t⟩ h3)
    have h12 : ε / (|K| + 1) ≤ ε := div_le_self hε.le (by linarith [abs_nonneg K])
    have h13 := norm_nonneg (D s t)
    change ‖f ⟨e s, t⟩ - L (D s t)‖ ≤ ε / (|K| + 1) * ‖D s t‖ at h9
    refine ⟨?_, ?_, ?_⟩
    · have h10 := (hF.contMDiffAt (hN.mem_nhds h7)).comp (⟨e s, t⟩ : ℂ) (hU.contMDiffAt ⟨e s, t⟩ h3)
      have h11 := (hF.contMDiffAt (hN.mem_nhds h6)).comp (⟨e s, t⟩ : ℂ)
        (GenericCurves.contMDiffAt_stripForm hhol ⟨hμ.trans_le h3.1, by linarith [h3.2]⟩)
      exact (h10.contDiffAt.sub h11.contDiffAt).analyticAt
    · calc ‖f ⟨e s, t⟩‖ ≤ ‖f ⟨e s, t⟩ - L (D s t)‖ + ‖L (D s t)‖ := norm_le_norm_sub_add _ _
        _ ≤ ε * ‖D s t‖ + |K| * ‖D s t‖ := add_le_add (h9.trans (by gcongr))
          ((hL _).2.trans (by gcongr; exact le_abs_self K))
        _ ≤ (|K| + 1 + ε) * ‖D s t‖ := by linarith
    · have h14 : M (f ⟨e s, t⟩) - D s t = M (f ⟨e s, t⟩ - L (D s t)) := by
        rw [M.map_sub _ (L (D s t)), hM]
      calc ‖M (f ⟨e s, t⟩) - D s t‖ ≤ |K| * (ε / (|K| + 1) * ‖D s t‖) := h14 ▸ (hMK _).trans (by
            gcongr
            exact le_abs_self K)
        _ = |K| / (|K| + 1) * (ε * ‖D s t‖) := by ring
        _ ≤ ε * ‖D s t‖ := mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  have hD (s) (hs : s ∈ Icc μ r) : Continuous (D s) :=
    hU.continuous_gap h ξ hOW hμ hσ ⟨hs.1, by linarith [hs.2]⟩
  have hf' (s) (hs : s ∈ Icc μ r) : Continuous fun t => l' t (f ⟨e s, t⟩) :=
    continuous_iff_continuousAt.2 fun t => ((contDiffAt_clm_and_fderiv hl's (p := (e s, t))
      fun ht => (h2 s hs t (hl't ht)).1).1.continuousAt.comp (f := fun t => (e s, t))
        (by fun_prop : ContinuousAt (fun t => (e s, t)) t))
  have hc0 {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ t ∉ tsupport l, φ t = 0) : Integrable φ :=
    hφ.integrable_of_hasCompactSupport (.intro ((isCompact_closedBall t₀ _).of_isClosed_subset
      (isClosed_tsupport l) hls) h0)
  have hl0 {t : ℝ} (ht : t ∉ tsupport l) : l t = 0 := image_eq_zero_of_notMem_tsupport ht
  have hlD (s) (hs : s ∈ Icc μ r) : |(∫ t, l t (D s t)) - ∫ t, l' t (f ⟨e s, t⟩)| ≤
      ε * ∫ t, ‖l t‖ * ‖D s t‖ := by
    rw [← integral_sub (hc0 (hl.continuous.clm_apply (hD s hs)) fun t ht => by simp [hl0 ht])
      (hc0 (hf' s hs) fun t ht => by simp [hl', hl0 ht]), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hc0 (continuous_const.mul (hl.continuous.norm.mul
      (hD s hs).norm)) fun t ht => by simp [hl0 ht]) (.of_forall fun t => ?_)
    by_cases ht : t ∈ tsupport l
    · rw [hl', ContinuousLinearMap.comp_apply, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
      refine ((l t).le_opNorm _).trans ?_
      rw [mul_left_comm]
      gcongr
      exact (h2 s hs t ht).2.2
    · simp [hl', hl0 ht]
  have key (a b) (ha : a ∈ Icc μ r) (hb : b ∈ Icc μ r) (hab : e a ≤ e b) :
      |(∫ t, l' t (f ⟨e b, t⟩)) - ∫ t, l' t (f ⟨e a, t⟩)| ≤ C * (|K| + 1 + ε) * B * r := by
    have h3 (x) (hx : x ∈ Icc (e a) (e b)) : ∃ s ∈ Icc μ r, e s = x := by
      simp only [he] at hx ⊢
      refine ⟨1 / 2 - σ * (x - 1 / 2), ?_, ?_⟩
      · obtain rfl | rfl := hσ
        · exact ⟨by linarith [hx.2, hb.1], by linarith [hx.1, ha.2]⟩
        · exact ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩
      · obtain rfl | rfl := hσ <;> ring
    rw [integral_clm_sub hl's hl'c hab fun z hz ht => by
      obtain ⟨s, hs, h4⟩ := h3 z.re hz
      have h5 := (h2 s hs z.im (hl't ht)).1
      rwa [h4] at h5, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (|K| + 1 + ε) * B)
      fun x hx => ?_).trans ?_
    · rw [uIoc_of_le hab] at hx
      obtain ⟨s, hs, rfl⟩ := h3 x (Ioc_subset_Icc_self hx)
      have h4 (t : ℝ) (ht : t ∉ tsupport l) : deriv l' t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => ht (hl't (tsupport_deriv_subset h))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall t₀ (min δ (1 / 4)))
        fun t ht => by simp [h4 t fun h => ht (hls h)]]
      refine (norm_integral_le_of_norm_le (((continuous_const.mul (hD s hs).norm).continuousOn
        ).integrableOn_compact (isCompact_closedBall _ _)) (.of_forall fun t => ?_)).trans
          ((integral_const_mul (C * (|K| + 1 + ε)) _).trans_le
            (mul_le_mul_of_nonneg_left (hB s hs) (by positivity)))
      change _ ≤ C * (|K| + 1 + ε) * ‖D s t‖
      by_cases ht : t ∈ tsupport l
      · refine ((deriv l' t).le_opNorm _).trans ?_
        rw [norm_smul, norm_I, one_mul, mul_assoc]
        exact mul_le_mul (hC t) (h2 s hs t ht).2.1 (norm_nonneg _) hC0
      · rw [h4 t ht, zero_apply, norm_zero]
        positivity
    · have h4 : 0 ≤ B := (integral_nonneg fun t => norm_nonneg _).trans (hB μ ⟨le_rfl, hr.1⟩)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h5 : e b - e a = σ * (a - b) := by simp only [he]; ring
      have h6 : |a - b| ≤ r := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      rw [h5, abs_mul]
      obtain rfl | rfl := hσ <;> simpa using h6
  have h3 : |(∫ t, l' t (f ⟨e r, t⟩)) - ∫ t, l' t (f ⟨e μ, t⟩)| ≤ C * (|K| + 1 + ε) * B * r := by
    obtain h4 | h4 := le_total (e μ) (e r)
    · exact key μ r ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ h4
    · rw [abs_sub_comm]
      exact key r μ ⟨hr.1, le_rfl⟩ ⟨le_rfl, hr.1⟩ h4
  have h4 (s) (hs : s ∈ Icc μ r) : Integrable fun t => ‖l t‖ * ‖D s t‖ :=
    hc0 (hl.continuous.norm.mul (hD s hs).norm) fun t ht => by simp [hl0 ht]
  have h5 : ∫ t, ‖l t‖ * (‖D r t‖ + ‖D μ t‖) =
      (∫ t, ‖l t‖ * ‖D r t‖) + ∫ t, ‖l t‖ * ‖D μ t‖ := by
    rw [← integral_add (h4 r ⟨hr.1, le_rfl⟩) (h4 μ ⟨le_rfl, hr.1⟩)]
    simp only [mul_add]
  rw [h5, mul_add]
  have h8 := abs_le.1 (hlD r ⟨hr.1, le_rfl⟩)
  have h6 := abs_le.1 (hlD μ ⟨le_rfl, hr.1⟩)
  have h7 := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The difference on vertical lines**: near an edge its integrals against linear forms hardly
depend on the line. -/
theorem exists_abs_integral_sub_le {ε : ℝ} (hε : 0 < ε) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {l : ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) {T : ℝ} (hlT : tsupport l ⊆ Icc (-T) T) :
    ∃ δ ∈ Ioc 0 (1 / 4), ∃ O ∈ 𝓝ˢ (diagonal X),
      (∀ q ∈ strip, ∀ z, (stripForm u q, z) ∈ O → (q, z) ∈ W) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ μ > 0, ∀ U : ℂ → X,
        IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U → ∀ r ∈ Icc μ δ, ∀ B : ℝ,
          let D (r t : ℝ) := gap Ψ (CR.rep ξ) U ⟨1 / 2 + σ * (1 / 2 - r), t⟩
          (∀ s ∈ Icc μ r, ∫ t in Icc (-(T + 1)) (T + 1), ‖D s t‖ ≤ B) →
            |(∫ t, l t (D r t)) - ∫ t, l t (D μ t)| ≤
              ε * (∫ t, ‖l t‖ * (‖D r t‖ + ‖D μ t‖)) + C * B * r := by
  obtain ⟨δ, hδ, O, hO, hOW, h1⟩ := exists_local hp hp' h hΦ hhol hξ hε
  obtain ⟨s, hs, hsT⟩ := (isCompact_Icc (a := -T) (b := T)).elim_nhds_subcover (fun t => ball t δ)
    fun t _ => ball_mem_nhds t hδ.1
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ)
    (isClosed_Icc (a := -T) (b := T)) (fun i : s => ball (i : ℝ) δ) (fun _ => isOpen_ball)
      (by rwa [iUnion_subtype])
  set L : s → ℝ → (Fin d → ℂ) →L[ℝ] ℝ := fun i t => f i t • l t with hL
  have hLs (i) : ContDiff ℝ ∞ (L i) := (f i).contMDiff.contDiff.smul hl
  have hLf (i) : tsupport (L i) ⊆ closedBall (i : ℝ) δ :=
    (tsupport_smul_subset_left (f i) l).trans ((hf i).trans ball_subset_closedBall)
  choose C hC0 hC using fun i : s => h1 σ hσ i (L i) (hLs i) (hLf i)
  refine ⟨δ, hδ, O, hO, hOW, ∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, ?_⟩
  intro μ hμ U hU r hr B D hB
  have h2 (t : ℝ) : l t = ∑ i, L i t := by
    by_cases ht : t ∈ Icc (-T) T
    · rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one ht, one_smul]
    · simp [hL, image_eq_zero_of_notMem_tsupport fun h => ht (hlT h)]
  have h3 (t : ℝ) : ‖l t‖ = ∑ i, ‖L i t‖ := by
    by_cases ht : t ∈ Icc (-T) T
    · simp_rw [hL, norm_smul, Real.norm_of_nonneg (f.nonneg _ t)]
      rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, f.sum_eq_one ht, one_mul]
    · simp [hL, image_eq_zero_of_notMem_tsupport fun h => ht (hlT h)]
  have hD (s) (hs : s ∈ Icc μ r) : Continuous (D s) :=
    hU.continuous_gap h ξ hOW hμ hσ ⟨hs.1, by linarith [hs.2, hr.2, hδ.2]⟩
  have hi (i) {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ t, L i t = 0 → φ t = 0) : Integrable φ :=
    hφ.integrable_of_hasCompactSupport (.intro (isCompact_closedBall (i : ℝ) δ)
      fun t ht => h0 t (image_eq_zero_of_notMem_tsupport fun h => ht (hLf i h)))
  have h4 (a) (ha : a ∈ Icc μ r) : ∫ t, l t (D a t) = ∑ i, ∫ t, L i t (D a t) := by
    rw [← integral_finsetSum _ fun i _ => hi i ((hLs i).continuous.clm_apply (hD a ha))
      fun t ht => by rw [ht]; rfl]
    simp [h2]
  have h5 : ∫ t, ‖l t‖ * (‖D r t‖ + ‖D μ t‖) = ∑ i, ∫ t, ‖L i t‖ * (‖D r t‖ + ‖D μ t‖) := by
    rw [← integral_finsetSum _ fun i _ => hi i (φ := fun t => ‖L i t‖ * (‖D r t‖ + ‖D μ t‖))
      ((hLs i).continuous.norm.mul ((hD r ⟨hr.1, le_rfl⟩).norm.add (hD μ ⟨le_rfl, hr.1⟩).norm))
        fun t ht => by simp [ht]]
    simp only [h3, Finset.sum_mul]
  rw [h4 r ⟨hr.1, le_rfl⟩, h4 μ ⟨le_rfl, hr.1⟩, ← Finset.sum_sub_distrib, h5, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine hC i μ hμ U hU r hr B fun a ha => (setIntegral_mono_set ?_ ?_ ?_).trans (hB a ha)
  · exact (hD a ha).norm.continuousOn.integrableOn_compact isCompact_Icc
  · exact .of_forall fun t => norm_nonneg _
  · rw [Real.closedBall_eq_Icc]
    have h6 := hs i i.2
    exact (Icc_subset_Icc (by linarith [h6.1, hδ.2]) (by linarith [h6.2, hδ.2])).eventuallyLE

end FloerAnalysis.NearbyStrips
