/-
Limits of holomorphic maps near a disc inside the strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Basic
import Canon.Lemmas.FloerAnalysis.Transverse.LinearRegularity
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalMovedFeet
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.EntireSquare
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit

/-!
# Limits inside the strip

Holomorphic maps that tend to a holomorphic disc differ from it by sections of a chart family.
Divided by numbers that bound their mean squares, these sections have a limit inside the strip, for
a subsequence. It is a solution of the linearised equation.

## Main results

* `FloerAnalysis.NearbyStrips.IsApproaching.exists_tendsto`
-/

open Complex FloerAnalysis.GenericCurves FloerAnalysis.TR Filter HeegaardFloer MeasureTheory Metric
open Set Topology
open FloerAnalysis.NICE (planePoint)
open scoped ContDiff ENNReal Manifold Real

noncomputable section

namespace FloerAnalysis.NearbyStrips

variable {d : ℕ}

/-- The value of a holomorphic map at the centre of a disc and its mean square. -/
theorem norm_sq_le_integral_ball {f : ℂ → Fin d → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) :
    π * r ^ 2 * ‖f c‖ ^ 2 ≤ ∫ z in ball c r, ‖f z‖ ^ 2 := by
  have hint : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball c r) :=
    ((hf.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have key (i : Fin d) : π * r ^ 2 * ‖f c i‖ ^ 2 ≤ ∫ z in ball c r, ‖f z‖ ^ 2 := by
    have h1 : DifferentiableOn ℂ (fun z => f (z + c) i ^ 2) (closedBall 0 r) := by
      refine DifferentiableOn.pow (fun z hz => ?_) 2
      refine (differentiableWithinAt_pi.1 (hf (z + c) ?_) i).comp z
        (differentiableWithinAt_id.add_const c) fun w hw => ?_ <;>
      simpa [mem_closedBall, dist_eq_norm] using ‹_ ∈ closedBall (0 : ℂ) r›
    have h2 := StableMappingClass.Moduli.setIntegral_ball_eq_of_differentiableOn h1 hr
    have h3 : ∫ z in ball c r, f z i ^ 2 = ∫ z in ball (0 : ℂ) r, f (z + c) i ^ 2 := by
      rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
        (measurableEmbedding_addRight c) (fun z => f z i ^ 2)]
      congr 2
      ext z
      simp [mem_ball, dist_eq_norm]
    calc π * r ^ 2 * ‖f c i‖ ^ 2 = ‖∫ z in ball c r, f z i ^ 2‖ := by
          rw [h3, h2, norm_smul, Real.norm_of_nonneg (by positivity), zero_add, norm_pow]
      _ ≤ ∫ z in ball c r, ‖f z i ^ 2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in ball c r, ‖f z‖ ^ 2 := by
          refine integral_mono_of_nonneg (.of_forall fun z => by positivity) hint
            (.of_forall fun z => ?_)
          simp only [norm_pow]
          gcongr
          exact norm_le_pi_norm (f z) i
  have h4 : 0 < π * r ^ 2 := by positivity
  have h5 : ‖f c‖ ≤ √((∫ z in ball c r, ‖f z‖ ^ 2) / (π * r ^ 2)) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le
      ((le_div_iff₀' h4).2 (key i))
  rw [← le_div_iff₀' h4]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).1 h5

/-- The points near those of a compact part of a graph are near it. -/
theorem mem_nhdsSet_diagonal {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]
    {K : Set A} (hK : IsCompact K) {q : A → X} (hq : ContinuousOn q K) {W : Set (A × X)}
    (hW : IsOpen W) (hKW : ∀ a ∈ K, (a, q a) ∈ W) :
    {p : X × X | ∀ a ∈ K, q a = p.1 → (a, p.2) ∈ W} ∈ 𝓝ˢ (diagonal X) := by
  have := isCompact_iff_compactSpace.1 hK
  have h1 : IsProperMap fun a : K × X => (q a.1, a.2) :=
    (continuousOn_iff_continuous_domRestrict.1 hq).isProperMap.prodMap isProperMap_id
  have h2 : IsClosed ((fun a : K × X => ((a.1 : A), a.2)) ⁻¹' W)ᶜ :=
    (hW.preimage (by fun_prop)).isClosed_compl
  have h3 := (h1.isClosedMap _ h2).isOpen_compl
  refine mem_of_superset (h3.mem_nhdsSet.2 ?_) fun p hp a ha hap => ?_
  · rintro ⟨x, y⟩ (hxy : x = y) ⟨⟨a, z⟩, h, h'⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    refine h ?_
    rw [mem_preimage, show z = q a from h₂.trans (hxy.symm.trans h₁.symm)]
    exact hKW a a.2
  · by_contra h
    exact hp ⟨(⟨a, ha⟩, p.2), h, Prod.ext hap rfl⟩

/-- A compact part of the open strip is in a smaller closed rectangle. -/
theorem eventually_subset_rectangle {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ Transverse.openStrip) : ∀ᶠ n : ℕ in atTop,
      K ⊆ Icc (n + 1 : ℝ)⁻¹ (1 - (n + 1 : ℝ)⁻¹) ×ˢ Icc (-n : ℝ) n := by
  obtain ⟨ε, hε, h1⟩ := hK.exists_forall_le' (f := fun q => min q.1 (1 - q.1)) (a := 0)
    (by fun_prop) fun q hq => lt_min (hKs hq).1.1 (sub_pos.2 (hKs hq).1.2)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := Prod.snd) continuousOn_snd
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max B ε⁻¹)] with n hn q hq
  have h2 : (n + 1 : ℝ)⁻¹ ≤ ε := inv_le_of_inv_le₀ hε (by linarith [(le_max_right _ _).trans hn])
  obtain ⟨h3, h4⟩ := le_min_iff.1 (h1 q hq)
  exact ⟨⟨h2.trans h3, by linarith⟩, abs_le.1 ((hB q hq).trans ((le_max_left _ _).trans hn))⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative, at the points of a disc, of the inverse of a chart family in the coordinates
at the point `x₀` of the manifold. -/
def inverseDeriv (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (u : C(closedBall (0 : ℂ) 1, X)) (x₀ : X)
    (a : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fderiv ℝ (fun v => Ψ (a, (chartAt (Fin d → ℂ) x₀).symm v))
    (chartAt (Fin d → ℂ) x₀ (stripForm u a))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p} {x₀ : X}
  (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)

include h

/-- The inverse of a chart family is smooth in the coordinates of the manifold. -/
theorem contDiffAt_inverse_symm {a : ℝ × ℝ} {z : X} (hz : (a, z) ∈ W)
    (hzs : z ∈ (chartAt (Fin d → ℂ) x₀).source) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Ψ (q.1, (chartAt (Fin d → ℂ) x₀).symm q.2))
      (a, chartAt (Fin d → ℂ) x₀ z) := by
  set e := chartAt (Fin d → ℂ) x₀
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e.symm (e z) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (x := x₀)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hzs))
  have h2 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, e.symm q.2)) (a, e z) :=
    contDiff_fst.contDiffAt.contMDiffAt.prodMk
      (h1.comp (a, e z) contDiff_snd.contDiffAt.contMDiffAt)
  refine ContMDiffAt.contDiffAt (ContMDiffAt.comp_of_eq
    (h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hz)) h2 ?_)
  rw [e.left_inv hzs]

variable (hξ : IsSectionOf Φ ρ ξ u)

include hξ

/-- Near a point of a disc the difference in a chart family is nearly a linear function of the
difference of the coordinates of the manifold. -/
theorem exists_inverseDeriv_bounds {c : ℝ × ℝ} (hc : c ∈ Transverse.openStrip)
    (hx₀ : stripForm u c ∈ (chartAt (Fin d → ℂ) x₀).source) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ O : Set ((ℝ × ℝ) × X), IsOpen O ∧ (c, stripForm u c) ∈ O ∧
      ∀ a z, (a, z) ∈ O → (a, stripForm u a) ∈ O →
        let e := chartAt (Fin d → ℂ) x₀
        let v := e z - e (stripForm u a)
        a ∈ Transverse.openStrip ∧ z ∈ e.source ∧ ‖v‖ ≤ K * ‖Ψ (a, z) - CR.rep ξ a‖ ∧
          ‖inverseDeriv Ψ u x₀ a‖ ≤ K ∧
          ‖Ψ (a, z) - CR.rep ξ a - inverseDeriv Ψ u x₀ a v‖ ≤ K * ‖v‖ ^ 2 := by
  set e := chartAt (Fin d → ℂ) x₀
  obtain ⟨hcW, hcΨ⟩ := hξ.eq_inverse h (Transverse.openStrip_subset_strip hc)
  have hΦ := hξ.2 c (Transverse.openStrip_subset_strip hc)
  generalize stripForm u c = w at *
  have hV : (c, CR.rep ξ c) ∈ V := hcΨ ▸ (h.right_inv _ hcW).1
  have hF : ContDiffAt ℝ 2 (e ∘ Φ) (c, CR.rep ξ c) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds (hΦ ▸ hx₀))).comp (c, CR.rep ξ c)
        (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV))).contDiffAt.of_le
          ENat.LEInfty.out
  obtain ⟨r₁, hr₁, K₁, hK₁, h₁⟩ :=
    QuantisationTheory.BVBFV.SeamRegularisation.exists_taylor_bound hF
  obtain ⟨r₂, hr₂, K₂, hK₂, h₂⟩ :=
    QuantisationTheory.BVBFV.SeamRegularisation.exists_taylor_bound
      ((contDiffAt_inverse_symm h hcW hx₀).of_le (m := 2) ENat.LEInfty.out)
  have hW := h.isOpen_target.mem_nhds hcW
  have hΨ : ContinuousAt Ψ (c, w) := h.contMDiffOn_inverse.continuousOn.continuousAt hW
  have h3 : ∀ᶠ q in 𝓝 (c, w), q ∈ W ∧ q.1 ∈ Transverse.openStrip ∧ q.2 ∈ e.source ∧
      (q.1, Ψ q) ∈ ball (c, CR.rep ξ c) r₁ ∧ (q.1, e q.2) ∈ ball (c, e w) r₂ :=
    (eventually_mem_set.2 hW).and
      ((continuousAt_fst.eventually (Transverse.isOpen_openStrip.mem_nhds hc)).and
      ((continuousAt_snd.eventually (e.open_source.mem_nhds hx₀)).and
      (((continuousAt_fst.prodMk hΨ).eventually (isOpen_ball.mem_nhds
        (by beta_reduce; rw [hcΨ]; exact mem_ball_self hr₁))).and
      ((continuousAt_fst.prodMk (ContinuousAt.comp (x := (c, w)) (e.continuousAt hx₀)
        continuousAt_snd)).eventually (isOpen_ball.mem_nhds (mem_ball_self hr₂))))))
  obtain ⟨O, hO, hOo, hcO⟩ := _root_.mem_nhds_iff.1 h3
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, O, hOo, hcO, fun a z haz haw => ?_⟩
  obtain ⟨hW₁, ha, hs₁, hF₁, hG₁⟩ := hO haz
  obtain ⟨hW₂, -, hs₂, hF₂, hG₂⟩ := hO haw
  have hξa := (hξ.eq_inverse h (Transverse.openStrip_subset_strip ha)).2
  have hsub (v v' : Fin d → ℂ) : ((a, v) - (a, v') : (ℝ × ℝ) × (Fin d → ℂ)) = (0, v - v') := by
    simp
  have hn (v : Fin d → ℂ) : ‖((0 : ℝ × ℝ), v)‖ = ‖v‖ := by simp
  set D := fderiv ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Ψ (q.1, e.symm q.2)) (a, e (stripForm u a))
  have hD (v : Fin d → ℂ) : inverseDeriv Ψ u x₀ a v = D (0, v) :=
    DFunLike.congr_fun (HasFDerivAt.comp _ ((contDiffAt_inverse_symm h hW₂ hs₂).differentiableAt
      (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right a (e (stripForm u a)))).fderiv v
  have e₁ := ((h₁ _ hF₁).2 _ hF₂).1
  rw [Function.comp_apply, Function.comp_apply, (h.right_inv _ hW₁).2, (h.right_inv _ hW₂).2,
    hsub, hn, hξa] at e₁
  have e₂ : ‖D‖ ≤ K₂ := (h₂ _ hG₂).1
  have e₃ : ‖Ψ (a, e.symm (e (stripForm u a))) - Ψ (a, e.symm (e z)) -
      D ((a, e (stripForm u a)) - (a, e z))‖ ≤
        K₂ * ‖((a, e (stripForm u a)) - (a, e z) : (ℝ × ℝ) × (Fin d → ℂ))‖ ^ 2 :=
    ((h₂ _ hG₂).2 _ hG₁).2.2
  rw [e.left_inv hs₁, e.left_inv hs₂, hξa, hsub, hn, ← neg_sub (e z), ← hD, map_neg, norm_neg,
    ← norm_neg] at e₃
  refine ⟨ha, hs₁, e₁.trans (by gcongr; exact le_max_left _ _),
    ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_of_le_left hK₁)) fun v => ?_,
    (le_of_eq_of_le (by congr 1; abel) e₃).trans (by gcongr; exact le_max_right _ _)⟩
  rw [hD, ← hn v]
  exact (D.le_opNorm _).trans (by gcongr; exact e₂.trans (le_max_right _ _))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)

include hhol

/-- Holomorphic variations of a disc in the coordinates of the manifold are solutions of the
linearised equation in a chart family. -/
theorem linearExpr_inverseDeriv {a : ℝ × ℝ} (ha : a ∈ Transverse.openStrip)
    (hx₀ : stripForm u a ∈ (chartAt (Fin d → ℂ) x₀).source) {f : ℂ → Fin d → ℂ}
    (hf : AnalyticAt ℂ f (planePoint a)) :
    ContDiffAt ℝ ∞ (fun b => inverseDeriv Ψ u x₀ b (f (planePoint b))) a ∧
      linearExpr Φ (complexStructurePath X) (CR.rep ξ)
        (fun b => inverseDeriv Ψ u x₀ b (f (planePoint b))) a = 0 := by
  set e := chartAt (Fin d → ℂ) x₀
  have hw := contMDiffAt_stripForm hhol (ζ := planePoint a)
    (show (planePoint a).re ∈ Ioo 0 1 by simpa using ha.1)
  have hwa : stripForm u ((planePoint a).re, (planePoint a).im) = stripForm u a := by simp
  have hwc : ContinuousAt (stripForm u) a := by
    simpa [Function.comp_def] using hw.continuousAt.comp (f := planePoint) (by fun_prop)
  have hs : ∀ᶠ b in 𝓝 a, b ∈ strip ∧ stripForm u b ∈ e.source :=
    (eventually_of_mem (Transverse.isOpen_openStrip.mem_nhds ha) fun _ hb =>
      Transverse.openStrip_subset_strip hb).and (hwc.eventually (e.open_source.mem_nhds hx₀))
  let F (ζ z : ℂ) : X := e.symm (e (stripForm u (ζ.re, ζ.im)) + z • f ζ)
  have hF : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun q : ℂ × ℂ => F q.1 q.2)
      (planePoint a, 0) := by
    have h1 : ContDiffAt ℂ ω (fun ζ : ℂ => e (stripForm u (ζ.re, ζ.im))) (planePoint a) :=
      (ContMDiffAt.comp (planePoint a)
        ((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω) (x := x₀)).contMDiffAt
          (e.open_source.mem_nhds (by rwa [hwa]))) hw).contDiffAt
    have h2 : ContDiffAt ℂ ω (fun q : ℂ × ℂ => e (stripForm u (q.1.re, q.1.im)) + q.2 • f q.1)
        (planePoint a, 0) :=
      (h1.comp (planePoint a, (0 : ℂ)) contDiffAt_fst).add (contDiffAt_snd.smul
        ((hf.contDiffAt (n := ω)).comp (planePoint a, (0 : ℂ)) contDiffAt_fst))
    have h3 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e.symm (e (stripForm u a)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω) (x := x₀)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hx₀))
    exact h3.comp_of_eq h2.contMDiffAt (by simp)
  have hF0 : ∀ᶠ b in 𝓝 a, F (planePoint b) 0 = stripForm u b := hs.mono fun b hb => by
    simpa [F] using e.left_inv hb.2
  have hη : (fun b => inverseDeriv Ψ u x₀ b (f (planePoint b))) =ᶠ[𝓝 a]
      fun b => fderiv ℝ (fun z => Ψ (b, F (planePoint b) z)) 0 1 := hs.mono fun b hb => by
    have h1 : DifferentiableAt ℝ (fun v => Ψ (b, e.symm v)) (e (stripForm u b)) :=
      ((contDiffAt_inverse_symm h (hξ.eq_inverse h hb.1).1 hb.2).differentiableAt (by simp)).comp
        (f := fun v => (b, v)) _ (by fun_prop)
    have h2 : HasFDerivAt (fun z : ℂ => e (stripForm u b) + z • f (planePoint b))
        ((ContinuousLinearMap.id ℝ ℂ).smulRight (f (planePoint b))) 0 :=
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (f (planePoint b))).hasFDerivAt.const_add _
    have h3 := HasFDerivAt.comp (0 : ℂ) (g := fun v => Ψ (b, e.symm v)) (by
      rw [zero_smul, add_zero]
      exact h1.hasFDerivAt) h2
    have h4 : (fun z => Ψ (b, F (planePoint b) z)) = (fun v => Ψ (b, e.symm v)) ∘
        fun z : ℂ => e (stripForm u b) + z • f (planePoint b) := by
      ext z
      simp [F]
    beta_reduce
    rw [h4, h3.fderiv]
    simp [inverseDeriv, e]
  have hJ := isAlmostComplexPath_complexStructurePath (d := d) (X := X)
  obtain ⟨-, -, -, heq⟩ := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hhol fun q hq => (hξ.eq_inverse h hq).1
  have hev : CR.rep ξ =ᶠ[𝓝 a] fun b => Ψ (b, stripForm u b) :=
    hs.mono fun b hb => (hξ.eq_inverse h hb.1).2.symm
  have h1 := linearExpr_variation h hξ ha (by
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact heq a ha.1) hF hF0 (differentiableAt_const (1 : ℂ))
  refine ⟨(((contDiffAt_variation h hξ ha hF hF0).clm_apply contDiffAt_const)).congr_of_eventuallyEq
    hη, ?_⟩
  simp only [linearExpr, hη.fderiv_eq, hη.eq_of_nhds] at h1 ⊢
  rw [h1]
  simp

variable [T2Space X] {C ℓ : ℝ} {μ N : ℕ → ℝ} {U : ℕ → ℂ → X}
  (hU : IsApproaching Ψ (CR.rep ξ) (fun ζ => stripForm u (ζ.re, ζ.im)) C ℓ μ N U)

include hU

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] h hξ hhol in
/-- Over a compact part of the strip the maps are in the neighbourhoods of the graph of the disc. -/
theorem IsApproaching.eventually_mem {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ strip)
    {O : Set ((ℝ × ℝ) × X)} (hO : IsOpen O) (hKO : ∀ a ∈ K, (a, stripForm u a) ∈ O) :
    ∀ᶠ n in atTop, ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ K → ζ.re ∈ Icc (μ n) (1 - μ n) →
      ((ζ.re, ζ.im), U n ζ) ∈ O := by
  filter_upwards [hU.isNearbyStrip _ (mem_nhdsSet_diagonal hK
    ((StripDisc.continuousOn_stripForm u).mono hKs) hO hKO)] with n hn ζ hζ hζ'
  exact hn.mem ζ hζ' _ hζ rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hhol in
/-- The differences are continuous. -/
theorem IsApproaching.eventually_continuousOn (T : ℝ) : ∀ᶠ n in atTop,
    ContinuousOn (gap Ψ (CR.rep ξ) (U n)) (Icc (μ n) (1 - μ n) ×ℂ Icc (-T) T) := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-T) T ⊆ strip := prod_mono Subset.rfl (subset_univ _)
  filter_upwards [hU.eventually_mem (isCompact_Icc.prod isCompact_Icc) hsub h.isOpen_target
    fun a ha => (hξ.eq_inverse h (hsub ha)).1, hU.isNearbyStrip univ univ_mem] with n hn hn' ζ hζ
  have hμ := hU.width_pos n
  have h1 : MapsTo (fun ζ : ℂ => (ζ.re, ζ.im)) (Icc (μ n) (1 - μ n) ×ℂ Icc (-T) T)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) := fun ζ hζ =>
    ⟨⟨hμ.le.trans hζ.1.1, hζ.1.2.trans (by linarith)⟩, hζ.2⟩
  have h2 : ContinuousOn (CR.rep ξ) strip :=
    (h.contMDiffOn_inverse.continuousOn.comp (continuousOn_id.prodMk
      (StripDisc.continuousOn_stripForm u)) fun a ha => (hξ.eq_inverse h ha).1).congr
        fun a ha => (hξ.eq_inverse h ha).2.symm
  have h3 : ContinuousAt (fun ζ : ℂ => Ψ ((ζ.re, ζ.im), U n ζ)) ζ :=
    ContinuousAt.comp (f := fun ζ : ℂ => ((ζ.re, ζ.im), U n ζ))
      (h.contMDiffOn_inverse.continuousOn.continuousAt
        (h.isOpen_target.mem_nhds (hn ζ (h1 hζ) hζ.1)))
      ((by fun_prop : ContinuousAt (fun ζ : ℂ => (ζ.re, ζ.im)) ζ).prodMk
        (hn'.contMDiffAt ζ hζ.1).continuousAt)
  exact h3.continuousWithinAt.sub (h2.comp (by fun_prop) (fun ζ hζ => hsub (h1 hζ)) ζ hζ)

/-- Near a point of the open strip the differences, divided by their size, tend to a solution of
the linearised equation along every ultrafilter. -/
theorem IsApproaching.exists_tendsto_nhds {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    {c : ℝ × ℝ} (hc : c ∈ Transverse.openStrip) : ∃ O ∈ 𝓝 c, ∃ η : ℝ × ℝ → Fin d → ℂ,
      (∀ a ∈ O, ContDiffAt ℝ ∞ η a ∧
        linearExpr Φ (complexStructurePath X) (CR.rep ξ) η a = 0) ∧
      TendstoUniformlyOn (fun n a => (N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨a.1, a.2⟩) η l O := by
  obtain ⟨K, hK, O, hO, hcO, hb⟩ :=
    exists_inverseDeriv_bounds h hξ hc (mem_chart_source (Fin d → ℂ) (stripForm u c))
  set x₀ := stripForm u c
  set e := chartAt (Fin d → ℂ) x₀
  have hw : ContinuousOn (stripForm u) Transverse.openStrip :=
    (StripDisc.continuousOn_stripForm u).mono Transverse.openStrip_subset_strip
  -- a small square about `c`
  obtain ⟨δ, hδ, hδO⟩ := nhds_basis_closedBall.eventually_iff.1
    ((continuousAt_id.prodMk (hw.continuousAt (Transverse.isOpen_openStrip.mem_nhds hc))).eventually
      (hO.mem_nhds hcO))
  have hδs (a : ℝ × ℝ) (ha : a ∈ closedBall c δ) : a ∈ Transverse.openStrip :=
    (hb a _ (hδO ha) (hδO ha)).1
  have hP (ζ : ℂ) (hζ : ζ ∈ closedBall (planePoint c) δ) : (ζ.re, ζ.im) ∈ closedBall c δ := by
    rw [mem_closedBall, dist_eq_norm] at hζ ⊢
    refine (norm_prod_le_iff.2 ⟨?_, ?_⟩).trans hζ
    · simpa using abs_re_le_norm (ζ - planePoint c)
    · simpa using abs_im_le_norm (ζ - planePoint c)
  -- the differences in the coordinates
  let v (n : ℕ) (ζ : ℂ) : Fin d → ℂ := e (U n ζ) - e (stripForm u (ζ.re, ζ.im))
  have hμ : ∀ᶠ n in atTop, ∀ a ∈ closedBall c δ, a.1 ∈ Icc (μ n) (1 - μ n) := by
    have h1 : 0 < c.1 - δ := (hδs (c.1 - δ, c.2) (by simp [Prod.dist_eq, abs_of_pos hδ, hδ.le])).1.1
    have h2 : c.1 + δ < 1 := (hδs (c.1 + δ, c.2) (by simp [Prod.dist_eq, abs_of_pos hδ, hδ.le])).1.2
    filter_upwards [hU.tendsto.eventually (gt_mem_nhds h1),
      hU.tendsto.eventually (gt_mem_nhds (sub_pos.2 h2))] with n hn hn' a ha
    have h3 := abs_le.1 ((le_max_left _ _).trans ha : dist a.1 c.1 ≤ δ)
    exact ⟨by linarith, by linarith⟩
  have hmem := (hU.eventually_mem (isCompact_closedBall c δ)
    (fun a ha => Transverse.openStrip_subset_strip (hδs a ha)) hO fun a ha => hδO ha).and hμ
  have hgap : ∀ᶠ n in atTop, ∀ ζ ∈ closedBall (planePoint c) δ,
      ‖v n ζ‖ ≤ K * ‖gap Ψ (CR.rep ξ) (U n) ζ‖ ∧ ‖gap Ψ (CR.rep ξ) (U n) ζ -
        inverseDeriv Ψ u x₀ (ζ.re, ζ.im) (v n ζ)‖ ≤ K * ‖v n ζ‖ ^ 2 := by
    filter_upwards [hmem] with n hn ζ hζ
    obtain ⟨-, -, h1, -, h2⟩ := hb _ _ (hn.1 ζ (hP ζ hζ) (hn.2 _ (hP ζ hζ))) (hδO (hP ζ hζ))
    exact ⟨h1, h2⟩
  have hv : ∀ᶠ n in atTop, DifferentiableOn ℂ (v n) (closedBall (planePoint c) δ) := by
    filter_upwards [hmem, hU.isNearbyStrip univ univ_mem] with n hn hn' ζ hζ
    have h1 : U n ζ ∈ e.source :=
      (hb _ _ (hn.1 ζ (hP ζ hζ) (hn.2 _ (hP ζ hζ))) (hδO (hP ζ hζ))).2.1
    have h2 : stripForm u (ζ.re, ζ.im) ∈ e.source := (hb _ _ (hδO (hP ζ hζ)) (hδO (hP ζ hζ))).2.1
    have he {z : X} (hz : z ∈ e.source) : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e z :=
      (contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).contMDiffAt (e.open_source.mem_nhds hz)
    refine (DifferentiableAt.sub ?_ ?_).differentiableWithinAt
    · exact ((he h1).comp ζ (hn'.contMDiffAt ζ (hn.2 _ (hP ζ hζ)))).contDiffAt.differentiableAt
        (by simp)
    · exact (ContMDiffAt.comp ζ (he h2) (contMDiffAt_stripForm hhol
        (show ζ.re ∈ Ioo 0 1 from (hδs _ (hP ζ hζ)).1))).contDiffAt.differentiableAt (by simp)
  have hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ ζ ∈ closedBall (planePoint c) δ, ‖v n ζ‖ < ε := by
    intro ε hε
    have h1 := hw.isOpen_inter_preimage Transverse.isOpen_openStrip e.open_source
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × X => ‖e q.2 - e (stripForm u q.1)‖)
        ((Transverse.openStrip ∩ stripForm u ⁻¹' e.source) ×ˢ e.source) :=
      ((e.continuousOn.comp continuousOn_snd fun q hq => hq.2).sub
        (e.continuousOn.comp (hw.comp continuousOn_fst fun q hq => hq.1.1)
          fun q hq => hq.1.2)).norm
    filter_upwards [hU.eventually_mem (isCompact_closedBall c δ)
      (fun a ha => Transverse.openStrip_subset_strip (hδs a ha))
      (h2.isOpen_inter_preimage (h1.prod e.open_source) isOpen_Iio (t := Iio ε)) fun a ha =>
        ⟨⟨⟨hδs a ha, (hb _ _ (hδO ha) (hδO ha)).2.1⟩, (hb _ _ (hδO ha) (hδO ha)).2.1⟩,
          by simpa using hε⟩, hμ] with n hn hn' ζ hζ
    exact (hn ζ (hP ζ hζ) (hn' _ (hP ζ hζ))).2
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ n in atTop, ∀ ζ ∈ ball (planePoint c) (δ / 2),
      ‖(N n)⁻¹ • v n ζ‖ ≤ M := by
    refine ⟨√(K ^ 2 * C / (π * (δ / 2) ^ 2)), ?_⟩
    filter_upwards [hv, hgap, hμ, hU.integral_le (|c.2| + δ),
      hU.eventually_continuousOn h hξ (|c.2| + δ)] with n hv hg hμ hC hcont ζ hζ
    have hsub : closedBall ζ (δ / 2) ⊆ closedBall (planePoint c) δ :=
      closedBall_subset_closedBall' (by linarith [mem_ball.1 hζ])
    have hrect : closedBall (planePoint c) δ ⊆
        Icc (μ n) (1 - μ n) ×ℂ Icc (-(|c.2| + δ)) (|c.2| + δ) := fun z hz => by
      have h1 := abs_le.1 ((le_max_right _ _).trans (hP z hz) : dist z.im c.2 ≤ δ)
      exact ⟨hμ _ (hP z hz), by linarith [neg_abs_le c.2], by linarith [le_abs_self c.2]⟩
    have hint : IntegrableOn (fun z => ‖gap Ψ (CR.rep ξ) (U n) z‖ ^ 2)
        (Icc (μ n) (1 - μ n) ×ℂ Icc (-(|c.2| + δ)) (|c.2| + δ)) :=
      (hcont.norm.pow 2).integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    have h1 := norm_sq_le_integral_ball (half_pos hδ) (hv.mono hsub)
    have h2 : ∫ z in ball ζ (δ / 2), ‖v n z‖ ^ 2 ≤ K ^ 2 * (C * N n ^ 2) :=
      calc ∫ z in ball ζ (δ / 2), ‖v n z‖ ^ 2
          ≤ ∫ z in ball ζ (δ / 2), K ^ 2 * ‖gap Ψ (CR.rep ξ) (U n) z‖ ^ 2 := by
            refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
              ((hint.mono_set (ball_subset_closedBall.trans (hsub.trans hrect))).const_mul _) ?_
            refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => ?_)
            beta_reduce
            rw [← mul_pow]
            gcongr
            exact (hg z (hsub (ball_subset_closedBall hz))).1
        _ ≤ K ^ 2 * (C * N n ^ 2) := by
            rw [integral_const_mul]
            gcongr
            exact (setIntegral_mono_set hint (.of_forall fun z => by positivity)
              (ball_subset_closedBall.trans (hsub.trans hrect)).eventuallyLE).trans hC
    have hN := hU.size_pos n
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, mul_pow, inv_pow]
    have h3 := h1.trans h2
    rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
    linarith
  -- the limit in the coordinates
  choose H hH hHl using fun i => StableMappingClass.Moduli.exists_limit_of_bounded l
    (G := fun n ζ => ((N n)⁻¹ • v n ζ) i) (c := planePoint c) (R := δ / 2) (M := M)
    (hl ((hv.and hM).mono fun n hn => ⟨fun ζ hζ => ((differentiableWithinAt_pi.1
      ((hn.1 ζ (ball_subset_closedBall (ball_subset_ball (by linarith) hζ))).const_smul (N n)⁻¹)
        i).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))),
      fun ζ hζ => (norm_le_pi_norm _ i).trans (hn.2 ζ hζ)⟩))
  have hQ (a : ℝ × ℝ) (ha : planePoint a ∈ ball (planePoint c) (δ / 4)) : a ∈ closedBall c δ := by
    simpa using hP (planePoint a) (ball_subset_closedBall (ball_subset_ball (by linarith) ha))
  refine ⟨planePoint ⁻¹' ball (planePoint c) (δ / 4), ContinuousAt.preimage_mem_nhds (by fun_prop)
    (ball_mem_nhds _ (by positivity)), fun a => inverseDeriv Ψ u x₀ a fun i => H i (planePoint a),
    fun a ha => linearExpr_inverseDeriv h hξ hhol (hδs a (hQ a ha))
      (hb _ _ (hδO (hQ a ha)) (hδO (hQ a ha))).2.1 (f := fun ζ i => H i ζ)
        (DifferentiableOn.analyticAt (s := ball (planePoint c) (δ / 2))
          (differentiableOn_pi.2 hH) (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) ha))),
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  have hK0 : 0 < K := by linarith
  have h1 : ∀ᶠ n in (l : Filter ℕ), ∀ i, ∀ ζ ∈ closedBall (planePoint c) (δ / 4),
      dist (H i ζ) (((N n)⁻¹ • v n ζ) i) < ε / (2 * K) := eventually_all.2 fun i =>
    Metric.tendstoUniformlyOn_iff.1 (hHl i (δ / 4) (by linarith) (fun _ => id)
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun a z _ => by simpa using hε)) _
        (by positivity)
  filter_upwards [h1, hl hM, hl hgap, hl (hsmall (ε / (2 * K * (|M| + 1))) (by positivity))]
    with n h1 hM hg hs a ha
  have hN := hU.size_pos n
  have ha' : planePoint a ∈ closedBall (planePoint c) δ :=
    ball_subset_closedBall (ball_subset_ball (by linarith) ha)
  have h2 := (hg _ ha').2
  have h3 := hM _ (ball_subset_ball (by linarith) ha)
  have h4 := (hs _ ha').le
  have h5 := (hb _ _ (hδO (hQ a ha)) (hδO (hQ a ha))).2.2.2.1
  rw [show (((planePoint a).re, (planePoint a).im) : ℝ × ℝ) = a by simp] at h2
  rw [mk_eq_add_mul_I, dist_comm, dist_eq_norm]
  set D := inverseDeriv Ψ u x₀ a
  set w := v n (planePoint a)
  set G := gap Ψ (CR.rep ξ) (U n) (planePoint a)
  have h6 : ‖(N n)⁻¹ • w - fun i => H i (planePoint a)‖ < ε / (2 * K) :=
    (pi_norm_lt_iff (by positivity)).2 fun i => by
      rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
      exact h1 i _ (ball_subset_closedBall ha)
  have h7 : (N n)⁻¹ • G - D (fun i => H i (planePoint a)) =
      (N n)⁻¹ • (G - D w) + D ((N n)⁻¹ • w - fun i => H i (planePoint a)) := by
    rw [map_sub D ((N n)⁻¹ • w), map_smul, smul_sub]
    abel
  have h8 : ‖(N n)⁻¹ • (G - D w)‖ ≤ ε / 2 :=
    calc ‖(N n)⁻¹ • (G - D w)‖ ≤ (N n)⁻¹ * (K * ‖w‖ ^ 2) := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le]
          gcongr
      _ = K * ‖(N n)⁻¹ • w‖ * ‖w‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le]
          ring
      _ ≤ K * (|M| + 1) * (ε / (2 * K * (|M| + 1))) := by
          gcongr
          exact h3.trans ((le_abs_self M).trans (by linarith))
      _ = ε / 2 := by field_simp
  have h9 : ‖D ((N n)⁻¹ • w - fun i => H i (planePoint a))‖ < ε / 2 :=
    calc _ ≤ K * ‖(N n)⁻¹ • w - fun i => H i (planePoint a)‖ := D.le_of_opNorm_le h5 _
      _ < K * (ε / (2 * K)) := by gcongr
      _ = ε / 2 := by field_simp
  exact (h7 ▸ norm_add_le _ _).trans_lt (by linarith)

/-- **Limits inside**: a subsequence of the differences, divided by their size, converges to a
solution of the linearised equation. -/
theorem IsApproaching.exists_tendsto : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : ℝ × ℝ → Fin d → ℂ,
    ContDiffOn ℝ ∞ η Transverse.openStrip ∧ (∀ q ∈ Transverse.openStrip,
      linearExpr Φ (complexStructurePath X) (CR.rep ξ) η q = 0) ∧
    ∀ K, IsCompact K → K ⊆ Transverse.openStrip → TendstoUniformlyOn
      (fun n q => (N (φ n))⁻¹ • gap Ψ (CR.rep ξ) (U (φ n)) ⟨q.1, q.2⟩) η atTop K := by
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let f (n : ℕ) (q : ℝ × ℝ) : Fin d → ℂ := (N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨q.1, q.2⟩
  let η (q : ℝ × ℝ) : Fin d → ℂ := limUnder (l : Filter ℕ) fun n => f n q
  have key (c : ℝ × ℝ) (hc : c ∈ Transverse.openStrip) : (ContDiffAt ℝ ∞ η c ∧
      linearExpr Φ (complexStructurePath X) (CR.rep ξ) η c = 0) ∧
        ∃ O ∈ 𝓝 c, TendstoUniformlyOn f η l O := by
    obtain ⟨O, hO, θ, hθ, hlim⟩ := hU.exists_tendsto_nhds h hξ hhol hl hc
    have h1 : EqOn η θ O := fun a ha => (hlim.tendsto_at ha).limUnder_eq
    have h2 : η =ᶠ[𝓝 c] θ := eventually_of_mem hO h1
    obtain ⟨h3, h4⟩ := hθ c (mem_of_mem_nhds hO)
    refine ⟨⟨h3.congr_of_eventuallyEq h2, ?_⟩, O, hO, hlim.congr_right h1.symm⟩
    rwa [linearExpr, h2.fderiv_eq, h2.eq_of_nhds]
  have hlu := (tendstoLocallyUniformlyOn_iff_forall_isCompact Transverse.isOpen_openStrip).1
    fun V hV c hc =>
      let ⟨O, hO, h⟩ := (key c hc).2
      ⟨O, mem_nhdsWithin_of_mem_nhds hO, h V hV⟩
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun n : ℕ =>
    (Metric.tendstoUniformlyOn_iff.1 (hlu (Icc (n + 1 : ℝ)⁻¹ (1 - (n + 1 : ℝ)⁻¹) ×ˢ Icc (-n : ℝ) n)
      (fun q hq => ⟨⟨lt_of_lt_of_le (by positivity) hq.1.1, hq.1.2.trans_lt
        (sub_lt_self _ (by positivity))⟩, mem_univ _⟩) (isCompact_Icc.prod isCompact_Icc)) _
          (Nat.one_div_pos_of_nat (n := n))).frequently.filter_mono hl
  refine ⟨φ, hφ, η, fun q hq => (key q hq).1.1.contDiffWithinAt, fun q hq => (key q hq).1.2,
    fun K hK hKs => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [eventually_subset_rectangle hK hKs,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn hn' q hq
  exact (h1 n q (hn hq)).trans hn'

end FloerAnalysis.NearbyStrips
