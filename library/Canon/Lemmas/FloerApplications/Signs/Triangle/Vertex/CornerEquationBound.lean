/-
The defect of a section glued at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation

/-!
# The defect at the middle vertex

A smooth section of the triangle that vanishes deep at the middle vertex and a smooth section of a
disc that vanishes late make, in the glued chart family, a section whose equation is that of the
triangle above the window, that of the disc at the turned strip, changed by the derivative of the
coordinates, on the window, and zero between.  The change is bounded in the scaled equation and
carries the measure of the punctured strip to at most a multiple of that of the strip, so the
defect is at most the defect of the triangle plus a fixed multiple of that of the disc.

## Main results

* `FarFloer.Signs.map_stripPointAtCorner_le`: the window in the measure of the strip.
* `FarFloer.Signs.exists_norm_corner_equation_le`: the bound of the defect.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory FloerAnalysis FloerAnalysis.Punctured
open HeegaardFloer hiding halfPlanePoint
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (cornerCoordinate cornerDerivative cornerPoint halfPlanePoint
  triangleSections)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

/-- The points of the open strip deep at the middle vertex. -/
def cornerWindow : Set (ℝ × ℝ) :=
  {x | x ∈ openStrip ∧ (cornerCoord x).2 < -2}

/-- The window is open. -/
theorem isOpen_cornerWindow : IsOpen cornerWindow :=
  (contDiffOn_cornerCoord.continuousOn.snd.mono
    openStrip_subset_triangleStrip).isOpen_inter_preimage isOpen_openStrip
      (isOpen_Iio (a := (-2 : ℝ)))

/-- Deep at the middle vertex the inverse of the derivative of the coordinates of the turned strip
is that of the coordinate at the puncture times a number of modulus between a half and two. -/
theorem exists_inv_cornerDerivative_eq_mul {x : ℝ × ℝ} (hx : x ∈ FloerAnalysis.triangleStrip)
    (hlev : (cornerCoord x).2 < -2) :
    ∃ κ : ℂ, (cornerDerivative (cornerCoordinate x))⁻¹ =
        cornerDeriv 0 (equivRealProdCLM.symm x) * κ ∧ ‖κ‖ ≤ 2 ∧ 1 / 2 ≤ ‖κ‖ := by
  obtain ⟨-, -, hq0, -, -, hle, -⟩ := deep_facts hx (.inl (by linarith))
  set u := (halfPlanePoint (cornerCoordinate x))⁻¹
  have hun : ‖u‖ ≤ 1 / 2 := by
    rw [norm_inv, ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
    have h1 : Real.exp (Real.pi * (cornerCoordinate x).2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hlow : 1 / 2 ≤ ‖(1 : ℂ) + u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  refine ⟨1 + u, ?_, (norm_add_le _ _).trans (by rw [norm_one]; linarith), hlow⟩
  have hkcd := inv_cornerDeriv_of_neg (x := x) hx hq0
  have hcd0 : cornerDeriv 0 (equivRealProdCLM.symm x) ≠ 0 := fun e => by
    rw [e, inv_zero, zero_mul] at hkcd
    rw [← hkcd, norm_zero] at hlow
    linarith
  rw [← hkcd, ← mul_assoc, mul_inv_cancel₀ hcd0, one_mul]

/-- In the scale of the puncture that derivative is bounded. -/
theorem scale_mul_norm_inv_cornerDerivative_le {x : ℝ × ℝ} (hx : x ∈ FloerAnalysis.triangleStrip)
    (hlev : (cornerCoord x).2 < -2) :
    scale ({0} : Finset ℝ) x * ‖(cornerDerivative (cornerCoordinate x))⁻¹‖ ≤ 2 := by
  obtain ⟨κ, hk, hup, -⟩ := exists_inv_cornerDerivative_eq_mul hx hlev
  set cd := cornerDeriv 0 (equivRealProdCLM.symm x)
  have hden : puncturedDensity {0} x = 1 + ‖cd‖ ^ 2 := puncturedDensity_singleton x
  rw [hk, norm_mul, scale, unscale, hden, inv_mul_le_iff₀ (by positivity)]
  have : ‖cd‖ ≤ Real.sqrt (1 + ‖cd‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [mul_le_mul this hup (norm_nonneg _) (Real.sqrt_nonneg _)]

/-- **The coordinates of the turned strip deep at the middle vertex**: their derivative, its size
in the scale of the puncture, and the weight there. -/
theorem hasFDerivAt_stripPointAtCorner {x : ℝ × ℝ} (hx : x ∈ cornerWindow) (T : ℝ) :
    HasFDerivAt (stripPointAtCorner T)
        (planeMul (cornerDerivative (cornerCoordinate x))⁻¹) x ∧
      scale ({0} : Finset ℝ) x * ‖(cornerDerivative (cornerCoordinate x))⁻¹‖ ≤ 2 ∧
      puncturedDensity {0} x ≤ 40 * ‖(cornerDerivative (cornerCoordinate x))⁻¹‖ ^ 2 := by
  obtain ⟨hxo, hlev⟩ := hx
  have hxt := openStrip_subset_triangleStrip hxo
  have hxs : x ∈ strip := hxt.1
  have hnhd : strip ∈ 𝓝 x :=
    mem_of_superset (isOpen_openStrip.mem_nhds hxo) fun a ha =>
      (openStrip_subset_triangleStrip ha).1
  obtain ⟨hlt, hq, hq0, -, hs, -⟩ := deep_facts hxt (.inl (by linarith))
  set k := (cornerDerivative (cornerCoordinate x))⁻¹
  obtain ⟨hd, h10, h01⟩ := fderivWithin_comp_stripPointAtCorner (φ := stripPointAtCorner T)
    (f := id) (T := T) hxt hlt EventuallyEq.rfl differentiableWithinAt_id
  have hq' : stripPointAtCorner T x ∈ strip := ⟨hq.1, mem_univ _⟩
  rw [fderivWithin_of_mem_nhds hnhd, fderivWithin_id (TR.uniqueDiffOn_strip _ hq')] at h10 h01
  have hD := (hd.differentiableAt hnhd).hasFDerivAt
  have e : fderiv ℝ (stripPointAtCorner T) x = planeMul k := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, h10, h01]
    rw [planeMul_apply]
    simp [k]
    ring_nf
  refine ⟨e ▸ hD, scale_mul_norm_inv_cornerDerivative_le hxt hlev, ?_⟩
  obtain ⟨κ, hk, -, hlow⟩ := exists_inv_cornerDerivative_eq_mul hxt hlev
  set cd := cornerDeriv 0 (equivRealProdCLM.symm x)
  have hsize : cornerSize 0 (equivRealProdCLM.symm x) =
      Real.exp (2 * Real.pi * (cornerCoord x).2) := by
    rw [← exp_im_cornerMap (mem_interior_strip_iff.1
      (by rwa [interior_strip_eq_openStrip] : x ∈ interior strip))]
    rfl
  have hsmall : cornerSize 0 (equivRealProdCLM.symm x) < 1 / 2 := by
    rw [hsize]
    have h1 : Real.exp (2 * Real.pi * (cornerCoord x).2) ≤ Real.exp (-2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  have hcd := one_third_le_norm_cornerDeriv hsmall (by rw [hsize]; exact (Real.exp_pos _).ne')
  show puncturedDensity {0} x ≤ 40 * ‖k‖ ^ 2
  rw [puncturedDensity_singleton, show k = cd * κ from hk, norm_mul, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlow 2) (sq_nonneg ‖cd‖)]

/-- **The window in the measure of the strip**: the coordinates of the turned strip carry the
punctured measure there to at most a multiple of that of the strip. -/
theorem map_stripPointAtCorner_le (T : ℝ) :
    Measure.map (stripPointAtCorner T)
        ((puncturedMeasure ({0} : Finset ℝ)).restrict cornerWindow) ≤
      ((40 : ℝ≥0) : ℝ≥0∞) • puncturedMeasure (∅ : Finset ℝ) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set k : ℝ × ℝ → ℂ := fun x => (cornerDerivative (cornerCoordinate x))⁻¹
  have hd : ∀ x ∈ cornerWindow, HasFDerivAt (stripPointAtCorner T) (planeMul (k x)) x :=
    fun x hx => (hasFDerivAt_stripPointAtCorner hx T).1
  have hA := isOpen_cornerWindow.measurableSet
  have hin : cornerWindow ⊆ strip := fun x hx => (openStrip_subset_triangleStrip hx.1).1
  have hm : AEMeasurable (stripPointAtCorner T)
      ((puncturedMeasure ({0} : Finset ℝ)).restrict cornerWindow) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hA
  have hi : InjOn (stripPointAtCorner T) cornerWindow := fun x hx x' hx' he => by
    obtain ⟨-, -, -, e, -⟩ :=
      deep_facts (openStrip_subset_triangleStrip hx.1) (.inl (by linarith [hx.2]))
    obtain ⟨-, -, -, e', -⟩ :=
      deep_facts (openStrip_subset_triangleStrip hx'.1) (.inl (by linarith [hx'.2]))
    have h : cornerCoordinate x = cornerCoordinate x' := by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [stripPointAtCorner, add_left_inj] at h1 h2
      exact Prod.ext h1 h2
    rw [← e, h, e']
  refine Measure.le_iff.2 fun s hs => ?_
  obtain ⟨t, htA, htm, hts⟩ : ∃ t, t ⊆ cornerWindow ∩ stripPointAtCorner T ⁻¹' s ∧
      MeasurableSet t ∧ (puncturedMeasure ({0} : Finset ℝ)).restrict cornerWindow
        (stripPointAtCorner T ⁻¹' s) = puncturedMeasure {0} t := by
    obtain ⟨t, hts, ht, hte⟩ := (hm.nullMeasurable hs).exists_measurable_subset_ae_eq
    refine ⟨cornerWindow ∩ t, inter_subset_inter_right _ hts, hA.inter ht, ?_⟩
    rw [← measure_congr hte, Measure.restrict_apply ht, inter_comm]
  rw [Measure.map_apply_of_aemeasurable hm hs, hts, Measure.smul_apply, smul_eq_mul,
    puncturedMeasure, puncturedMeasure, withDensity_apply _ htm, withDensity_apply _ hs,
    Measure.restrict_restrict_of_subset fun x hx => hin (htA hx).1, Measure.restrict_restrict hs]
  calc ∫⁻ x in t, ENNReal.ofReal (puncturedDensity {0} x)
      ≤ ∫⁻ x in t, ((40 : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |(planeMul (k x)).det| := by
        refine setLIntegral_mono' htm fun x hx => ?_
        rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hasFDerivAt_stripPointAtCorner (htA hx).1 T).2.2
    _ = ((40 : ℝ≥0) : ℝ≥0∞) * ∫⁻ x in t, ENNReal.ofReal |(planeMul (k x)).det| :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [lintegral_abs_det_fderiv_eq_addHaar_image volume htm
          (fun x hx => (hd x (htA hx).1).hasFDerivWithinAt) (hi.mono fun x hx => (htA hx).1),
          ← setLIntegral_one]
        refine (lintegral_mono_set (image_subset_iff.2 fun x hx => ?_)).trans
          (lintegral_mono fun y => ENNReal.one_le_ofReal.2 (one_le_puncturedDensity _ _))
        refine ⟨(htA hx).2, ?_, mem_univ _⟩
        exact (deep_facts (openStrip_subset_triangleStrip (htA hx).1.1)
          (.inl (by linarith [(htA hx).1.2]))).2.1.1

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x₀ y' y v : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} {ρ R N T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- Between the triangle and the disc, and below the disc, the glued term of order zero vanishes
at the zero section. -/
theorem IsJoinedCorner.triangleZero_between
    (h : IsJoinedCorner Tα Tβ Tγ x₀ y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hRN : R < N)
    (hT : N + 2 + R ≤ 2 * T) {q : ℝ × ℝ} (hq : q ∈ FloerAnalysis.triangleStrip)
    (hlev : (cornerCoord q).2 ≤ -(N + 1)) (hfar : R < |(stripPointAtCorner T q).2|) :
    triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, 0) =
      0 := by
  have hR := h.fst.time_nonneg
  have hO := h.subset_extension hq
  have hgq := h.eq_coordinate hq
  have hg : (g q).2 < -R := by rw [hgq]; linarith
  have hcc := (deep_facts hq (.inl (by linarith))).2.2.2.2.2.2.2
  have hD2 : (deepPoint N T g q).2 = (stripPointAtCorner T q).2 := by
    simp only [deepPoint, stripPointAtCorner, hgq, hcc, Prod.snd_add]
  have hm : (deepPoint N T g q, (0 : Fin d → ℂ)) ∈ V₂ := by
    rcases h.subset_glueCornerSet (N := N) (T := T) hRN
      (show (q, (0 : Fin d → ℂ)) ∈ FloerAnalysis.triangleStrip ×ˢ ball 0 ρ from
        ⟨hq, mem_ball_self h.fst.radius_pos⟩) with ⟨-, -, hm⟩ | ⟨-, h1 | ⟨-, h1⟩⟩
    · exact hm
    · linarith [(cornerZone_subset le_rfl
        (show q ∈ cornerZone 1 from ⟨hq, by linarith⟩)).2]
    · rw [hgq] at h1
      linarith
  -- the base derivative of the disc family vanishes where the zero section stands
  have hβ : ∀ w, GLUB.baseDeriv Φ₂ (deepPoint N T g q, (0 : Fin d → ℂ)) w = 0 := by
    have hV : ∀ᶠ a in 𝓝 (deepPoint N T g q), (a, (0 : Fin d → ℂ)) ∈ V₂ :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (h.snd.isOpen_source.mem_nhds hm)
    obtain ⟨z, hz⟩ : ∃ z : X, ∀ᶠ a in 𝓝 (deepPoint N T g q), Φ₂ (a, 0) = z := by
      rw [← hD2] at hfar
      rcases lt_abs.1 hfar with hp | hn
      · exact ⟨y, hV.mp (((isOpen_Ioi.preimage continuous_snd).eventually_mem hp).mono
          fun a ha' ha => h.snd.zero_pos a ha ha')⟩
      · exact ⟨y', hV.mp (((isOpen_Iio.preimage continuous_snd).eventually_mem
          (show (deepPoint N T g q).2 < -R by linarith)).mono
          fun a ha' ha => h.snd.zero_neg a ha ha')⟩
    intro w
    have hi : HasFDerivAt (fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ)))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Fin d → ℂ)) (deepPoint N T g q) :=
      hasFDerivAt_prodMk_left _ _
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) (deepPoint N T g q) (g := Φ₂)
      (f := fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ)))
      ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt
        (by simp)) hi.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hi.fderiv, EventuallyEq.mfderiv_eq
      (show Φ₂ ∘ (fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ))) =ᶠ[𝓝 (deepPoint N T g q)] fun _ => z
        from hz), mfderiv_const] at hc
    exact ((ContinuousLinearMap.ext_iff.1 hc w).symm)
  obtain ⟨-, he, -⟩ := h.glue_eventuallyEq (N := N) (T := T) h.fst.isOpen_source
    h.snd.isOpen_source hRN hT h.agree
  have hz := (chart_coefficients_of_eventuallyEq_comp (q := (q, (0 : Fin d → ℂ)))
    ((h.contDiffAt_deepPoint hO hg).differentiableAt (by simp))
    ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt
      (by simp))
    (h.snd.isInvertible _ hm) (he (q, 0) hO hg hm) (K (trianglePoint q))).2
  rw [show triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q
    (0, 0) = _ from hz, hβ, hβ, map_zero, map_zero, add_zero]

/-- **On the window** the scaled equation of a section read at the turned strip is at most a
multiple of the equation of the disc there. -/
theorem IsJoinedCorner.norm_window_equation_le [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (h : IsJoinedCorner Tα Tβ Tγ x₀ y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hRN : R < N)
    (hT : N + 2 + R ≤ 2 * T) {x : ℝ × ℝ} (hxw : x ∈ cornerWindow)
    (hlo : -(2 * T + N + 3) < (cornerCoord x).2) (hhi : (cornerCoord x).2 < -(N + 2))
    {Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hK : K (trianglePoint x) = Jbc (cornerCoordinate x).1)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc) {ξ f : ℝ × ℝ → Fin d → ℂ}
    (hξ : ∀ᶠ q in 𝓝 x, ξ q = f (stripPointAtCorner T q))
    (hf : ContDiffWithinAt ℝ ∞ f strip (stripPointAtCorner T x))
    (hsmall : ‖f (stripPointAtCorner T x)‖ < ρ) {B : ℝ}
    (hB : ‖TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T x)
      (0, f (stripPointAtCorner T x))‖ ≤ B) :
    ‖scale ({0} : Finset ℝ) x • (fderiv ℝ ξ x (1, 0) +
        triangleLead (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) x
          (0, f (stripPointAtCorner T x)) (fderiv ℝ ξ x (0, 1)) +
        triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) x
          (0, f (stripPointAtCorner T x)))‖ ≤
      2 * (1 + B) * ‖fderiv ℝ f (stripPointAtCorner T x) (1, 0) +
        TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T x)
          (0, f (stripPointAtCorner T x)) (fderiv ℝ f (stripPointAtCorner T x) (0, 1)) +
        TR.chartZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T x)
          (0, f (stripPointAtCorner T x))‖ := by
  obtain ⟨-, hσk, -⟩ := hasFDerivAt_stripPointAtCorner hxw T
  obtain ⟨hxo, hlev⟩ := hxw
  have hxt := openStrip_subset_triangleStrip hxo
  obtain ⟨hlt, hs, hq0, hcp, -⟩ := deep_facts hxt (.inl (by linarith))
  set τ := stripPointAtCorner T with hτ
  have hτs : τ x ∈ strip := ⟨hs.1, mem_univ _⟩
  have hτo : τ x ∈ openStrip := by
    refine ⟨⟨hs.1.1.lt_of_ne fun e => ?_, hs.1.2.lt_of_ne fun e => ?_⟩, mem_univ _⟩
    · have h1 := (cornerPoint_edge hq0).1.1
      rw [e, Prod.mk.eta, hcp] at h1
      linarith [hxo.1.1]
    · have h1 := (cornerPoint_edge hq0).2.1
      rw [← e, Prod.mk.eta, hcp] at h1
      linarith [hxo.1.1]
  obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_window (K := K) (T := T)
    (a := ((0 : EuclideanSpace ℝ (Fin 0)), f (τ x))) hRN hT hxt (mem_ball_zero_iff.2 hsmall) hJ
    hlo hhi hK
  obtain ⟨-, d₁, d₂⟩ := fderivWithin_comp_stripPointAtCorner (φ := ξ) (f := f) (T := T) hxt hlt
    (hξ.filter_mono nhdsWithin_le_nhds) (hf.differentiableWithinAt (by simp))
  rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hxo)
      fun a ha => (openStrip_subset_triangleStrip ha).1),
    fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hτo)
      fun a ha => (openStrip_subset_triangleStrip ha).1)] at d₁ d₂
  have hsq : ∀ w, TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (τ x) (0, f (τ x))
      (TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (τ x) (0, f (τ x)) w) = -w :=
    GLUB.chartA_chartA (q := (τ x, f (τ x))) (fun _ hs' => hJ.1 _ hs') hτs.1
      (h.snd.isInvertible _ (h.snd.subset_source ⟨hτs, mem_ball_zero_iff.2 hsmall⟩))
  rw [e₁, e₂, d₁, d₂, quasilinear_turn hsq, norm_smul,
    Real.norm_of_nonneg (scale_spec ({0} : Finset ℝ) x).1.le]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_cornerFactor_le _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB) (norm_nonneg _))) (norm_nonneg _)))
    (scale_spec ({0} : Finset ℝ) x).1.le).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσk
    (add_nonneg zero_le_one ((norm_nonneg _).trans hB))) (norm_nonneg _)

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x₀ y' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Jab Jbc Jac Jab' Jac' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hC : IsSpaced (∅ : Finset ℝ)}
  {Jt : GLUB.Jets (puncturedMeasure (∅ : Finset ℝ)) p (Fin d → ℂ) (PuncturedSections d hC p)}

/-- A class that is at most the sum of two has at most the sum of their norms. -/
theorem norm_le_add_mul_of_ae_le {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f a b : Lp E p μ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖a x‖ + c * ‖b x‖) : ‖f‖ ≤ ‖a‖ + c * ‖b‖ := by
  set A := (Lp.memLp a).norm.toLp
  set B := (Lp.memLp b).norm.toLp
  have hle : ‖f‖ ≤ ‖A + c • B‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_add A (c • B), Lp.coeFn_smul c B,
      (Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with x k₀ k₁ k₂ k₃ k₄
    rw [k₁, Pi.add_apply, k₂, Pi.smul_apply, k₃, k₄]
    exact k₀.trans (le_abs_self _)
  refine hle.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg hc, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm, eLpNorm_norm,
    ← Lp.norm_def, ← Lp.norm_def]

/-- **The pointwise bound.**  The scaled equation of the sum is at most that of the triangle plus
a multiple of that of the disc at the turned strip. -/
theorem IsJoinedCorner.norm_equation_apply_le
    (h : IsJoinedCorner Tα Tβ Tγ x₀ y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc) {T₀ R' N T B : ℝ}
    (hlate : ∀ q ∈ strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    (hR' : 2 ≤ R') (hR'N : R' ≤ N) (hRN : R < N) (hNT₀ : T₀ + 2 ≤ N)
    (hT : N + R' + R + 4 < T) (hB0 : 0 ≤ B) {ξ f₁ f₂ : ℝ × ℝ → Fin d → ℂ}
    (hf₂ : ContDiffOn ℝ ∞ f₂ strip)
    (hv₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 ≤ -R' → f₁ q = 0)
    (hv₂ : ∀ q ∈ strip, R' ≤ |q.2| → f₂ q = 0)
    (hsum : ∀ q ∈ FloerAnalysis.triangleStrip, (-R' < (cornerCoord q).2 → ξ q = f₁ q) ∧
      ((cornerCoord q).2 ≤ -R' → ξ q = f₂ (stripPointAtCorner T q)))
    {x : ℝ × ℝ} (hx : x ∈ openStrip) (hr₁ : ‖f₁ x‖ < ρ) (hr₂ : ∀ q, ‖f₂ q‖ < ρ)
    (hB : x ∈ cornerWindow →
      ‖TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T x)
        (0, f₂ (stripPointAtCorner T x))‖ ≤ B) :
    ‖scale ({0} : Finset ℝ) x • (fderiv ℝ ξ x (1, 0) +
        triangleLead (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) x
          ((0 : EuclideanSpace ℝ (Fin 0)), ξ x) (fderiv ℝ ξ x (0, 1)) +
        triangleZero (glueCornerChart N T g Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) x
          ((0 : EuclideanSpace ℝ (Fin 0)), ξ x))‖ ≤
      ‖scale ({0} : Finset ℝ) x • (fderiv ℝ f₁ x (1, 0) +
        triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) x
          ((0 : EuclideanSpace ℝ (Fin 0)), f₁ x) (fderiv ℝ f₁ x (0, 1)) +
        triangleZero Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) x
          ((0 : EuclideanSpace ℝ (Fin 0)), f₁ x))‖ +
      2 * (1 + B) * cornerWindow.indicator (fun x =>
        ‖fderiv ℝ f₂ (stripPointAtCorner T x) (1, 0) +
          TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T x)
            ((0 : EuclideanSpace ℝ (Fin 0)), f₂ (stripPointAtCorner T x))
            (fderiv ℝ f₂ (stripPointAtCorner T x) (0, 1)) +
          TR.chartZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (stripPointAtCorner T x)
            ((0 : EuclideanSpace ℝ (Fin 0)), f₂ (stripPointAtCorner T x))‖) x := by
  have hR := h.fst.time_nonneg
  have hT' : N + 2 + R ≤ 2 * T := by linarith
  have hxt := openStrip_subset_triangleStrip hx
  set τ := stripPointAtCorner T with hτ
  have hind : ∀ F : ℝ × ℝ → Fin d → ℂ,
      0 ≤ 2 * (1 + B) * cornerWindow.indicator (fun x => ‖F x‖) x := fun F =>
    mul_nonneg (by linarith) (indicator_nonneg (fun _ _ => norm_nonneg _) x)
  have hu : ContinuousAt (fun q => (cornerCoord q).2) x :=
    (contDiffOn_cornerCoord.continuousOn.mono openStrip_subset_triangleStrip).snd.continuousAt
      (isOpen_openStrip.mem_nhds hx)
  rcases lt_or_ge (-(N + 1)) (cornerCoord x).2 with hA' | hA'
  · -- above the window the equation is that of the triangle
    have hev : ξ =ᶠ[𝓝 x] f₁ := by
      filter_upwards [hu.eventually (lt_mem_nhds hA'), isOpen_openStrip.mem_nhds hx] with q hq hqo
      have hqt := openStrip_subset_triangleStrip hqo
      by_cases hl : -R' < (cornerCoord q).2
      · exact (hsum q hqt).1 hl
      · rw [(hsum q hqt).2 (not_lt.1 hl), hv₁ q hqt (not_lt.1 hl)]
        obtain ⟨-, hs, -, -, -, -, hle, -⟩ := deep_facts hqt (.inl (by linarith [not_lt.1 hl]))
        exact hv₂ _ ⟨hs.1, mem_univ _⟩ (le_abs.2 (.inl (show R' ≤ (cornerCoordinate q).2 + 2 * T by
          linarith)))
    obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_outer (K := K) (T := T)
      (a := ((0 : EuclideanSpace ℝ (Fin 0)), f₁ x)) hRN hT' hxt
      (mem_ball_zero_iff.2 hr₁) hA'
    rw [hev.fderiv_eq, hev.self_of_nhds, e₁, e₂]
    exact le_add_of_nonneg_right (hind _)
  have hxw : x ∈ cornerWindow := ⟨hx, by linarith⟩
  obtain ⟨hlt, hs, -, -, -, hle', hle, -⟩ := deep_facts hxt (.inl (by linarith))
  obtain ⟨hτd, hσk, -⟩ := hasFDerivAt_stripPointAtCorner hxw T
  have hτs : τ x ∈ strip := ⟨hs.1, mem_univ _⟩
  have hdeep : ∀ᶠ q in 𝓝 x, ξ q = f₂ (τ q) := by
    filter_upwards [hu.eventually (gt_mem_nhds (show (cornerCoord x).2 < -R' by linarith)),
      isOpen_openStrip.mem_nhds hx] with q hq hqo
    exact (hsum q (openStrip_subset_triangleStrip hqo)).2 hq.le
  by_cases hwin : -(2 * T + N + 3) < (cornerCoord x).2 ∧ (cornerCoord x).2 < -(N + 2)
  · -- on the window it is that of the disc at the turned strip
    have hKx : K (trianglePoint x) = Jbc (cornerCoordinate x).1 := by
      rw [trianglePoint, ← Orientation.stripPoint_eq_stripMap]
      obtain ⟨-, -, -, hcp, -⟩ := deep_facts hxt (.inl hlt)
      conv_lhs => rw [← hcp]
      exact hlate _ hs (by linarith)
    rw [hdeep.self_of_nhds, indicator_of_mem hxw]
    exact (h.norm_window_equation_le hRN hT' hxw hwin.1 hwin.2 hKx hJ hdeep
      (hf₂ (τ x) hτs) (hr₂ _) (hB hxw)).trans (le_add_of_nonneg_left (norm_nonneg _))
  · -- between and below it vanishes
    have hfar : N + 2 < |(τ x).2| := by
      show N + 2 < |(cornerCoordinate x).2 + 2 * T|
      rcases not_and_or.1 hwin with hlo | hhi
      · exact lt_abs.2 (.inr (by linarith [not_lt.1 hlo]))
      · exact lt_abs.2 (.inl (by linarith [not_lt.1 hhi]))
    have hev : ξ =ᶠ[𝓝 x] fun _ => (0 : Fin d → ℂ) := by
      filter_upwards [hdeep, hτd.continuousAt.snd.abs.eventually
        (lt_mem_nhds (show R' < |(τ x).2| by linarith)), isOpen_cornerWindow.mem_nhds hxw]
        with q hq hq' hqw
      rw [hq]
      exact hv₂ _ ⟨(deep_facts (openStrip_subset_triangleStrip hqw.1)
        (.inl (by linarith [hqw.2]))).2.1.1, mem_univ _⟩ hq'.le
    rw [hev.fderiv_eq, hev.self_of_nhds, fderiv_fun_const]
    simp only [Pi.zero_apply, zero_apply, map_zero, zero_add]
    rw [h.triangleZero_between hRN hT' hxt hA' (by linarith : R < |(τ x).2|), smul_zero, norm_zero]
    exact add_nonneg (norm_nonneg _) (hind _)

/-- **The defect at the middle vertex.**  With one constant, for high levels and late necks, a
smooth section of the triangle that vanishes below the level `-R'` and a smooth section of the
disc that vanishes beyond `R'`, added at the middle vertex, have in the glued family a defect
at most that of the triangle plus the constant times that of the disc. -/
theorem exists_norm_corner_equation_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ x₀ y v Jab' Jbc Jac' K)
    (hS : IsTriangleSetting Tα Tβ Tγ x₀ y' v Jab Jbc Jac K)
    (h : IsJoinedCorner Tα Tβ Tγ x₀ y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (c : GLUB.Coefficients (puncturedMeasure (∅ : Finset ℝ)) p (Fin d → ℂ)) (hcρ : c.radius < ρ)
    (ha : ∀ q w, c.a q w = TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hb : ∀ q w, c.b q w = scaledZero ∅
      (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hJt : IsStoredJets Jt) :
    ∃ A ≥ (0 : ℝ), ∀ R' ≥ (2 : ℝ), ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ T₁ : ℝ, ∀ T > T₁,
      ∀ (η₁ g₀ : PuncturedSections d isSpaced_zero p) (η₂ : PuncturedSections d hC p),
        rep η₁ ∈ triangleSections d → ContDiffOn ℝ ∞ (rep η₂) strip →
        rep g₀ ∈ triangleSections d →
        (∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 ≤ -R' → rep η₁ q = 0) →
        (∀ q ∈ strip, R' ≤ |q.2| → rep η₂ q = 0) →
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (-R' < (cornerCoord q).2 → rep g₀ q = rep η₁ q) ∧
          ((cornerCoord q).2 ≤ -R' → rep g₀ q = rep η₂ (stripPointAtCorner T q))) →
        (∀ q, ‖rep η₁ q‖ ≤ c.radius) → (∀ q, ‖rep η₂ q‖ ≤ c.radius) →
        (∀ q, ‖rep g₀ q‖ ≤ c.radius) →
        ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀‖ ≤
          ‖triangleEquation (p := p) Φ₁ K η₁‖ + A * ‖c.op Jt η₂‖ := by
  obtain ⟨R₁, hab₁⟩ := hS₁.coeff _ _ _ _ _ _ h.fst
  obtain ⟨T₀, -, -, hlate⟩ := hS.late
  have hR := h.fst.time_nonneg
  set B := max c.bound 0
  set A : ℝ := 2 * (1 + B) * (40 : ℝ) ^ (1 / p).toReal
  refine ⟨A, by positivity, fun R' hR'2 => ⟨max (max (R + 1) R') (T₀ + 2), fun N hN =>
    ⟨N + |R'| + R + 4, fun T hT η₁ g₀ η₂ hη₁ hη₂ hg₀ hv₁ hv₂ hsum hr₁ hr₂ hr₀ => ?_⟩⟩⟩
  obtain ⟨hN', hNT₀⟩ := max_le_iff.1 hN
  obtain ⟨hRN, hR'N⟩ := max_le_iff.1 hN'
  have hRN' : R < N := by linarith
  have hR'a := le_abs_self R'
  have hR'0 := abs_nonneg R'
  have hT' : N + 2 + R ≤ 2 * T := by linarith
  obtain ⟨R₀, hab⟩ := hS.coeff _ _ _ _ _ _ (h.isTriangleChart_glue (N := N) (T := T) hRN' hT')
  set a := triangleLead (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K
  set b := triangleZero (glueCornerChart N T g Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K
  set τ := stripPointAtCorner T
  -- the bound of the disc's equation at the moved points
  set F₁ := triangleEquation (p := p) Φ₁ K η₁
  set F₂ := c.op Jt η₂
  have hsub : IsSubstitution (puncturedMeasure ({0} : Finset ℝ)) (puncturedMeasure (∅ : Finset ℝ))
      cornerWindow τ (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) 40 1 :=
    ⟨isOpen_cornerWindow.measurableSet, ContinuousOn.aemeasurable (fun x hx =>
      (hasFDerivAt_stripPointAtCorner hx T).1.continuousAt.continuousWithinAt)
        isOpen_cornerWindow.measurableSet, map_stripPointAtCorner_le T,
      aestronglyMeasurable_const, Eventually.of_forall fun _ => ContinuousLinearMap.norm_id_le⟩
  set G := substitution (p := p) hsub F₂
  have hG : ‖G‖ ≤ (40 : ℝ) ^ (1 / p).toReal * ‖F₂‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((LinearMap.mkContinuous_norm_le _ (by positivity) _).trans_eq (by simp)) (norm_nonneg _))
  have hin₂ : c.InBall Jt η₂ := by
    filter_upwards [hJt η₂, rep_ae_eq η₂] with x hx hx'
    rw [mem_closedBall_zero_iff, hx.1.trans hx']
    exact hr₂ x
  have hQ : ∀ᵐ y ∂puncturedMeasure (∅ : Finset ℝ),
      ‖c.a y (rep η₂ y)‖ ≤ B ∧ F₂ y = fderiv ℝ (rep η₂) y (1, 0) +
        TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) y (0, rep η₂ y)
          (fderiv ℝ (rep η₂) y (0, 1)) +
        TR.chartZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) y (0, rep η₂ y) := by
    filter_upwards [c.coeFn_op Jt hin₂, c.ae_bound, hJt η₂, rep_ae_eq η₂,
      jet_ae_eq_fderiv η₂ ((hη₂.of_le (by simp)).mono fun a ha =>
        (openStrip_subset_triangleStrip ha).1)]
      with y h₁ h₂ h₃ h₄ h₅
    refine ⟨(h₂ _ (mem_closedBall_zero_iff.2 (hr₂ y))).1.trans (le_max_left _ _), h₁.trans ?_⟩
    rw [GLUB.Coefficients.opFun, GLUB.quasilinear, h₃.1, h₃.2.1, h₃.2.2, ha, hb, h₅]
    simp only [scaledZero, scale_empty, one_smul]
  have hQ' : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), x ∈ cornerWindow →
      ‖c.a (τ x) (rep η₂ (τ x))‖ ≤ B ∧ F₂ (τ x) = fderiv ℝ (rep η₂) (τ x) (1, 0) +
        TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (τ x) (0, rep η₂ (τ x))
          (fderiv ℝ (rep η₂) (τ x) (0, 1)) +
        TR.chartZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) (τ x) (0, rep η₂ (τ x)) :=
    (ae_restrict_iff' hsub.measurableSet).1 (ae_of_ae_map hsub.aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul hsub.map_le).ae_le hQ))
  have hdom : ∀ {ξ : PuncturedSections d isSpaced_zero p}, (∀ q, ‖rep ξ q‖ ≤ c.radius) →
      ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ puncturedDomain univ ρ :=
    fun hξ => ⟨mem_univ _, c.radius, hcρ, hξ⟩
  have hsm : ∀ {ξ : PuncturedSections d isSpaced_zero p}, rep ξ ∈ triangleSections d →
      ContDiffOn ℝ 1 (rep ξ) openStrip := fun hξ =>
    (hξ.1.2.1.of_le (by simp)).mono openStrip_subset_triangleStrip
  have hGc : G =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
      substitutionFun cornerWindow τ (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) F₂ :=
    coeFn_substitution hsub F₂
  -- the pointwise bound
  have key : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ‖triangleEquation (p := p) (glueCornerChart N T g Φ₁ Φ₂) K g₀ x‖ ≤
        ‖F₁ x‖ + 2 * (1 + B) * ‖G x‖ := by
    filter_upwards [puncturedMap_ae hp hp' hab (hdom hr₀), puncturedMap_ae hp hp' hab₁ (hdom hr₁),
      jet_ae_eq_fderiv g₀ (hsm hg₀), jet_ae_eq_fderiv η₁ (hsm hη₁), hQ',
      hGc, ae_mem_openStrip] with x h₀ h₁ j₀ j₁ hQx hGx hx
    rw [j₀] at h₀
    rw [j₁] at h₁
    simp only [TR.jetExpr, scaledZero, map_smul, ← smul_add] at h₀ h₁
    have hb' := h.norm_equation_apply_le hS.almostComplex_bc hlate hR'2 hR'N hRN' hNT₀
      (by linarith : N + R' + R + 4 < T) (le_max_right c.bound 0) hη₂ hv₁ hv₂ hsum hx
      ((hr₁ x).trans_lt hcρ) (fun q => (hr₂ q).trans_lt hcρ)
      fun hw => (ha _ _).symm ▸ (hQx hw).1
    refine ((congrArg norm h₀).le.trans hb').trans
      (add_le_add (congrArg norm h₁).ge (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have hG' := congrArg norm hGx
    by_cases hw : x ∈ cornerWindow
    · rw [indicator_of_mem hw]
      refine le_of_eq ((congrArg norm (hQx hw).2).symm.trans ?_)
      exact ((congrArg norm ((indicator_of_mem hw _).trans rfl)).symm.trans hG'.symm)
    · rw [indicator_of_notMem hw]
      exact norm_nonneg _
  refine (norm_le_add_mul_of_ae_le (by positivity) key).trans (add_le_add le_rfl ?_)
  calc 2 * (1 + B) * ‖G‖ ≤ 2 * (1 + B) * ((40 : ℝ) ^ (1 / p).toReal * ‖F₂‖) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = A * ‖F₂‖ := by ring

end FarFloer.Signs

end
