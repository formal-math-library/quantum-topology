/-
Coefficients on a punctured strip along a parameter that varies with the point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear

/-!
# Coefficients on a punctured strip along a varying parameter

Coefficients on a punctured strip with parameters, read at a parameter that varies continuously
with the point in a compact set, are coefficients of a quasilinear map with one bound for all such
parameters.  At two parameters they differ by at most a multiple of the distance of these, and for
the term of order zero by one that, off the core, is also proportional to the value.  So a family
of structures whose parameter tends uniformly to that of a limit family gives coefficients that
tend to those of the limit.

## Main results

* `FloerAnalysis.Punctured.exists_bounds_near_compact`: bounds near a compact set of parameters.
* `FloerAnalysis.Punctured.exists_punctured_coefficients_along`: the coefficients along a
  parameter and their distances.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative in the value of a smooth function of the point, the parameter and the value is
continuous in the three. -/
theorem continuousOn_fderiv_value {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set P} {ρ : ℝ} {f : ℝ × ℝ → P × (Fin d → ℂ) → G} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => f q.1 q.2)
      (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ)) :
    (∀ x ∈ puncturedStrip C, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      HasFDerivAt (fun v => f x (z.1, v)) (fderiv ℝ (fun v => f x (z.1, v)) z.2) z.2) ∧
    ContinuousOn (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => fderiv ℝ (fun v => f q.1 (q.2.1, v)) q.2.2)
      (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) := by
  set W : Set ((ℝ × ℝ) × P × (Fin d → ℂ)) := puncturedStrip C ×ˢ U ×ˢ ball 0 ρ
  set F : (ℝ × ℝ) × P × (Fin d → ℂ) → G := fun q => f q.1 q.2
  set L := (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × (Fin d → ℂ))).comp
    (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))
  have hWu : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_puncturedStrip C).prod (hU.uniqueDiffOn.prod isOpen_ball.uniqueDiffOn)
  have hsec : ∀ q ∈ W, HasFDerivAt (fun v => f q.1 (q.2.1, v))
      ((fderivWithin ℝ F W q).comp L) q.2.2 := fun q hq => by
    have hι : HasFDerivAt (fun v : Fin d → ℂ => (q.1, q.2.1, v)) L q.2.2 :=
      (hasFDerivAt_prodMk_right q.1 q.2).comp q.2.2 (hasFDerivAt_prodMk_right q.2.1 q.2.2)
    exact (((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp q.2.2
      hι.hasFDerivWithinAt (t := W) (s := ball (0 : Fin d → ℂ) ρ)
      fun w hw => ⟨hq.1, hq.2.1, hw⟩).hasFDerivAt (isOpen_ball.mem_nhds hq.2.2)
  exact ⟨fun x hx z hz => (hsec (x, z) ⟨hx, hz⟩).differentiableAt.hasFDerivAt,
    (((hf.continuousOn_fderivWithin hWu (by simp))).clm_comp continuousOn_const).congr
      fun q hq => (hsec q hq).fderiv⟩

/-- A map that is bounded with its derivative over a neighbourhood of a set of parameters is
Lipschitz there, the pairs of far parameters included. -/
theorem norm_sub_le_of_bounds {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S O : Set P} {r r' δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hSO : ∀ c ∈ S, ball c δ ⊆ O)
    (hr : r < r') {g : P × (Fin d → ℂ) → H}
    (hg : DifferentiableOn ℝ g (O ×ˢ ball 0 r')) (h₀ : ∀ z ∈ O ×ˢ ball 0 r', ‖g z‖ ≤ A)
    (h₁ : ∀ z ∈ O ×ˢ ball 0 r', ‖fderivWithin ℝ g (O ×ˢ ball 0 r') z‖ ≤ A)
    {z z' : P × (Fin d → ℂ)} (hz : z ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r)
    (hz' : z' ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r) :
    ‖g z - g z'‖ ≤ (A + 2 * A / δ) * ‖z - z'‖ := by
  have hb : closedBall (0 : Fin d → ℂ) r ⊆ ball 0 r' := closedBall_subset_ball hr
  have hd₀ : 0 ≤ 2 * A / δ := by positivity
  rcases lt_or_ge ‖z.1 - z'.1‖ δ with hd | hd
  · have hsub : ball z'.1 δ ×ˢ ball (0 : Fin d → ℂ) r' ⊆ O ×ˢ ball 0 r' :=
      prod_mono (hSO _ hz'.1) subset_rfl
    refine (((convex_ball z'.1 δ).prod (convex_ball (0 : Fin d → ℂ) r'))
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := g)
      (fun w hw => ((hg w (hsub hw)).hasFDerivWithinAt).mono hsub)
      (fun w hw => h₁ w (hsub hw)) ⟨mem_ball_self hδ, hb hz'.2⟩
      ⟨by rwa [mem_ball, dist_eq_norm], hb hz.2⟩).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd₀) (norm_nonneg _)
  · have hd' : δ ≤ ‖z - z'‖ := hd.trans (norm_fst_le (z - z'))
    calc ‖g z - g z'‖ ≤ A + A := (norm_sub_le _ _).trans (add_le_add
          (h₀ z ⟨hSO _ hz.1 (mem_ball_self hδ), hb hz.2⟩)
          (h₀ z' ⟨hSO _ hz'.1 (mem_ball_self hδ), hb hz'.2⟩))
      _ = 2 * A / δ * δ := by rw [div_mul_cancel₀ _ hδ.ne']; ring
      _ ≤ (A + 2 * A / δ) * ‖z - z'‖ :=
          mul_le_mul (le_add_of_nonneg_left hA) hd' hδ.le (add_nonneg hA hd₀)

/-- A family with bounds over a neighbourhood of a set of parameters is there bounded and
Lipschitz in parameter and value, and so is its derivative in the value. -/
theorem exists_bounds_near_compact {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S O : Set P} {r r' δ : ℝ} (hδ : 0 < δ) (hO : IsOpen O) (hSO : ∀ c ∈ S, ball c δ ⊆ O)
    (hr : r < r') {f : ι → P × (Fin d → ℂ) → G}
    (hf : HasUniformDerivBounds ⊤ f (O ×ˢ ball (0 : Fin d → ℂ) r')) :
    ∃ B, 0 ≤ B ∧ ∀ i, ∀ z ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r,
      HasFDerivAt (fun v => f i (z.1, v)) (fderiv ℝ (fun v => f i (z.1, v)) z.2) z.2 ∧
      ‖f i z‖ ≤ B ∧ ‖fderiv ℝ (fun v => f i (z.1, v)) z.2‖ ≤ B ∧
      ∀ z' ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r, ‖f i z - f i z'‖ ≤ B * ‖z - z'‖ ∧
        ‖fderiv ℝ (fun v => f i (z.1, v)) z.2 - fderiv ℝ (fun v => f i (z'.1, v)) z'.2‖ ≤
          B * ‖z - z'‖ := by
  set W := O ×ˢ ball (0 : Fin d → ℂ) r'
  have hWo : IsOpen W := hO.prod isOpen_ball
  have hf' := hf.fderivWithin hWo.uniqueDiffOn (m := ⊤) le_top
  obtain ⟨B₀, hB₀0, hB₀⟩ := hf.exists_norm_le
  obtain ⟨B₁, hB₁0, hB₁⟩ := hf'.exists_norm_le
  obtain ⟨B₂, hB₂0, hB₂⟩ := hf'.exists_norm_fderivWithin_le le_top hWo.uniqueDiffOn
  set A := max (max B₀ B₁) B₂
  have hA0 : 0 ≤ A := hB₂0.trans (le_max_right _ _)
  set B := A + 2 * A / δ
  have hAB : A ≤ B := le_add_of_nonneg_right (by positivity)
  have hin : ∀ {z}, z ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r → z ∈ W := fun hz =>
    ⟨hSO _ hz.1 (mem_ball_self hδ), closedBall_subset_ball hr hz.2⟩
  have hsec : ∀ i, ∀ z ∈ W, HasFDerivAt (fun v => f i (z.1, v))
      ((fderivWithin ℝ (f i) W z).comp (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))) z.2 :=
    fun i z hz => by
      have h1 : HasFDerivAt (f i) (fderivWithin ℝ (f i) W z) z :=
        (((hf.1 i).differentiableOn (by simp)) z hz).hasFDerivWithinAt.hasFDerivAt
          (hWo.mem_nhds hz)
      exact h1.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  refine ⟨B, hA0.trans hAB, fun i z hz => ⟨(hsec i z (hin hz)).differentiableAt.hasFDerivAt,
    ((hB₀ i z (hin hz)).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hAB, ?_,
    fun z' hz' => ⟨?_, ?_⟩⟩⟩
  · rw [(hsec i z (hin hz)).fderiv]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans hAB
    calc _ ≤ B₁ * 1 := mul_le_mul (hB₁ i z (hin hz)) (ContinuousLinearMap.norm_inr_le_one ..)
            (norm_nonneg _) hB₁0
      _ ≤ A := (mul_one B₁).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  · exact norm_sub_le_of_bounds hδ hA0 hSO hr ((hf.1 i).differentiableOn (by simp))
      (fun w hw => (hB₀ i w hw).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (fun w hw => (hB₁ i w hw).trans ((le_max_right _ _).trans (le_max_left _ _))) hz hz'
  · rw [(hsec i z (hin hz)).fderiv, (hsec i z' (hin hz')).fderiv, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)).trans ?_
    exact norm_sub_le_of_bounds hδ hA0 hSO hr ((hf'.1 i).differentiableOn (by simp))
      (fun w hw => (hB₁ i w hw).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (fun w hw => (hB₂ i w hw).trans (le_max_right _ _)) hz hz'

variable {U S : Set P} {ρ R r : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

/-- **Coefficients along a varying parameter.**  There is one bound `B` such that along every
continuous parameter with values in a compact set the coefficients are those of a quasilinear map
with bound `B`, and at two parameters they differ by at most `B` times the distance of these. -/
theorem exists_punctured_coefficients_along [FiniteDimensional ℝ P] (p : ℝ≥0∞)
    (h : IsPuncturedCoeff C U ρ R a b) (hS : IsCompact S) (hSU : S ⊆ U) (hr : 0 < r)
    (hrρ : r < ρ) :
    ∃ B, 0 ≤ B ∧
      (∀ σ : ℝ × ℝ → P, ContinuousOn σ (puncturedStrip C) → MapsTo σ (puncturedStrip C) S →
        ∃ K : GLUB.Coefficients (puncturedMeasure C) p (Fin d → ℂ),
          K.radius = r ∧ K.bound = B ∧ (∀ x v, K.a x v = a x (σ x, v)) ∧
            (∀ x v, K.b x v = scaledZero C b x (σ x, v)) ∧
            (∀ x v, K.Da x v = fderiv ℝ (fun v => a x (σ x, v)) v) ∧
            ∀ x v, K.Db x v = scale C x • fderiv ℝ (fun v => b x (σ x, v)) v) ∧
      ∀ x ∈ puncturedStrip C, ∀ c ∈ S, ∀ c' ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        ‖a x (c, v) - a x (c', v)‖ ≤ B * ‖c - c'‖ ∧
        ‖fderiv ℝ (fun v => a x (c, v)) v - fderiv ℝ (fun v => a x (c', v)) v‖ ≤ B * ‖c - c'‖ ∧
        ‖scale C x • fderiv ℝ (fun v => b x (c, v)) v -
          scale C x • fderiv ℝ (fun v => b x (c', v)) v‖ ≤ B * ‖c - c'‖ ∧
        ‖scaledZero C b x (c, v) - scaledZero C b x (c', v)‖ ≤
          B * ‖c - c'‖ * (‖v‖ + (core C R).indicator 1 x) := by
  set E := Fin d → ℂ
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open h.isOpen hSU
  obtain ⟨r', hrr', hr'ρ⟩ := exists_between hrρ
  have hOK : thickening δ S ⊆ cthickening δ S := thickening_subset_cthickening δ S
  have hK : IsCompact (cthickening δ S) := hS.cthickening
  have hSO : ∀ c ∈ S, ball c δ ⊆ thickening δ S := fun c hc => ball_subset_thickening hc δ
  obtain ⟨Ba, hBa0, hBa⟩ := exists_bounds_near_compact hδ isOpen_thickening hSO hrr'
    (h.bounded_lead.uniform (fun x hx => h.contDiffOn_lead.comp
      (f := fun z : P × E => (x, z)) (contDiff_prodMk_right x).contDiffOn fun z hz => ⟨hx, hz⟩)
      isOpen_thickening hOK hδU hK hr'ρ)
  obtain ⟨Bp, hBp0, hBp⟩ := exists_bounds_near_compact hδ isOpen_thickening hSO hrr'
    (uniform_zeroPieces h isOpen_thickening hOK hδU hK hr'ρ)
  obtain ⟨Bs, hBs0, hBs⟩ := exists_norm_assemble_le (d := d) C
  set B := max Ba (Bs * Bp)
  have hball : closedBall (0 : E) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr.le
  have hnorm : ∀ (c c' : P) (v : E), ‖((c, v) : P × E) - (c', v)‖ = ‖c - c'‖ := fun c c' v => by
    simp [Prod.norm_def]
  have hnorm' : ∀ (c : P) (v w : E), ‖((c, v) : P × E) - (c, w)‖ = ‖v - w‖ := fun c v w => by
    simp [Prod.norm_def]
  -- the derivative of the scaled term of order zero through the pieces
  have hcomb : ∀ x ∈ puncturedStrip C, ∀ c ∈ S, ∀ v ∈ closedBall (0 : E) r,
      scale C x • fderiv ℝ (fun v => b x (c, v)) v =
        (assemble C x).comp (fderiv ℝ (fun v => zeroPieces C a b x (c, v)) v) :=
    fun x hx c hc v hv => smul_fderiv_eq_assemble h (hSU hc) hx (hball hv)
  have hass : ∀ (x : ℝ × ℝ) (L : E →L[ℝ] PieceValue d C) {t : ℝ}, ‖L‖ ≤ Bp * t → 0 ≤ t →
      ‖(assemble C x).comp L‖ ≤ B * t := fun x L t hL ht => by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hBs x) hL (norm_nonneg _) hBs0)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht
  refine ⟨B, le_max_of_le_left hBa0, fun σ hσ hσS => ?_, fun x hx c hc c' hc' v hv => ?_⟩
  · obtain ⟨hda, hfa⟩ := continuousOn_fderiv_value h.isOpen h.contDiffOn_lead
    obtain ⟨hdb, hfb⟩ := continuousOn_fderiv_value h.isOpen h.contDiffOn_zero
    have hS' := ae_mem_puncturedStrip C
    have hcomp : ∀ {H : Type _} [NormedAddCommGroup H] [NormedSpace ℝ H]
        {g : (ℝ × ℝ) × P × E → H}, ContinuousOn g (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) →
        ContinuousOn (fun q : (ℝ × ℝ) × E => g (q.1, σ q.1, q.2))
          (puncturedStrip C ×ˢ closedBall 0 r) := fun hg =>
      hg.comp (continuous_fst.continuousOn.prodMk ((hσ.comp continuous_fst.continuousOn
        fun q hq => hq.1).prodMk continuous_snd.continuousOn))
        fun q hq => ⟨hq.1, hSU (hσS hq.1), hball hq.2⟩
    have hscale : AEStronglyMeasurable (scale C) (puncturedMeasure C) :=
      (measurable_scale C).1.aestronglyMeasurable
    let K : GLUB.Coefficients (puncturedMeasure C) p E :=
      { a := fun x v => a x (σ x, v)
        b := fun x v => scaledZero C b x (σ x, v)
        Da := fun x v => fderiv ℝ (fun v => a x (σ x, v)) v
        Db := fun x v => scale C x • fderiv ℝ (fun v => b x (σ x, v)) v
        radius := r
        bound := B
        radius_pos := hr
        bound_nonneg := le_max_of_le_left hBa0
        ae_hasFDeriv_a := hS'.mono fun x hx v hv =>
          (hda x hx (σ x, v) ⟨hSU (hσS hx), hball hv⟩).hasFDerivWithinAt
        ae_hasFDeriv_b := hS'.mono fun x hx v hv =>
          ((hdb x hx (σ x, v) ⟨hSU (hσS hx), hball hv⟩).const_smul (scale C x)).hasFDerivWithinAt
        ae_bound := by
          filter_upwards [hS'] with x hx v hv
          obtain ⟨-, h₁, h₂, -⟩ := hBa ⟨x, hx⟩ (σ x, v) ⟨hσS hx, hv⟩
          obtain ⟨-, -, h₃, -⟩ := hBp ⟨x, hx⟩ (σ x, v) ⟨hσS hx, hv⟩
          refine ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_left _ _), ?_⟩
          rw [hcomb x hx _ (hσS hx) v hv]
          simpa using hass x _ (t := 1) (by simpa using h₃) zero_le_one
        ae_lipschitz := by
          filter_upwards [hS'] with x hx v hv w hw
          have h₁ := ((hBa ⟨x, hx⟩ (σ x, v) ⟨hσS hx, hv⟩).2.2.2 (σ x, w) ⟨hσS hx, hw⟩).2
          have h₂ := ((hBp ⟨x, hx⟩ (σ x, v) ⟨hσS hx, hv⟩).2.2.2 (σ x, w) ⟨hσS hx, hw⟩).2
          rw [hnorm'] at h₁ h₂
          refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), ?_⟩
          rw [hcomb x hx _ (hσS hx) v hv, hcomb x hx _ (hσS hx) w hw,
            ← ContinuousLinearMap.comp_sub]
          exact hass x _ h₂ (norm_nonneg _)
        aestronglyMeasurable_comp := fun u hu hmem =>
          ⟨aestronglyMeasurable_comp (hcomp h.contDiffOn_lead.continuousOn) hu hmem,
            hscale.smul (aestronglyMeasurable_comp (hcomp h.contDiffOn_zero.continuousOn) hu hmem),
            aestronglyMeasurable_comp (hcomp hfa) hu hmem,
            hscale.smul (aestronglyMeasurable_comp (hcomp hfb) hu hmem)⟩
        memLp_b_zero := by
          refine MemLp.of_le (memLp_indicator_const p (isCompact_core C R).measurableSet (Bs * Bp)
            (Or.inr (measure_core_lt_top C R).ne))
            (hscale.smul (aestronglyMeasurable_comp (u := fun _ => (0 : E))
              (hcomp h.contDiffOn_zero.continuousOn) aestronglyMeasurable_const
              (Eventually.of_forall fun _ => h0))) ?_
          filter_upwards [hS'] with x hx
          show ‖scaledZero C b x (σ x, 0)‖ ≤ _
          rw [← assemble_zeroPieces h hx (z := (σ x, (0 : E))) ⟨hSU (hσS hx), hball h0⟩]
          by_cases hxK : x ∈ core C R
          · rw [indicator_of_mem hxK, Real.norm_of_nonneg (mul_nonneg hBs0 hBp0)]
            exact ((assemble C x).le_opNorm _).trans
              (mul_le_mul (hBs x) (hBp ⟨x, hx⟩ (σ x, 0) ⟨hσS hx, h0⟩).2.1 (norm_nonneg _) hBs0)
          · rw [zeroPieces_eq_zero h hx hxK (hSU (hσS hx)), map_zero, norm_zero]
            exact norm_nonneg _ }
    exact ⟨K, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨h₁, h₂⟩ := (hBa ⟨x, hx⟩ (c, v) ⟨hc, hv⟩).2.2.2 (c', v) ⟨hc', hv⟩
  obtain ⟨-, h₄⟩ := (hBp ⟨x, hx⟩ (c, v) ⟨hc, hv⟩).2.2.2 (c', v) ⟨hc', hv⟩
  rw [hnorm] at h₁ h₂ h₄
  have hle : Ba * ‖c - c'‖ ≤ B * ‖c - c'‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨h₁.trans hle, h₂.trans hle, ?_, ?_⟩
  · rw [hcomb x hx c hc v hv, hcomb x hx c' hc' v hv, ← ContinuousLinearMap.comp_sub]
    exact hass x _ h₄ (norm_nonneg _)
  set Z : P → E → PieceValue d C := fun c v => zeroPieces C a b x (c, v)
  have hmvt : ‖(Z c v - Z c' v) - (Z c 0 - Z c' 0)‖ ≤ Bp * ‖c - c'‖ * ‖v - 0‖ := by
    refine (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => Z c v - Z c' v) (fun w hw =>
        ((hBp ⟨x, hx⟩ (c, w) ⟨hc, hw⟩).1.sub (hBp ⟨x, hx⟩ (c', w) ⟨hc', hw⟩).1).hasFDerivWithinAt)
      (fun w hw => ?_) h0 hv
    have := ((hBp ⟨x, hx⟩ (c, w) ⟨hc, hw⟩).2.2.2 (c', w) ⟨hc', hw⟩).2
    rwa [hnorm] at this
  have hzb : ‖Z c 0 - Z c' 0‖ ≤ Bp * ‖c - c'‖ * (core C R).indicator 1 x := by
    by_cases hxK : x ∈ core C R
    · have := ((hBp ⟨x, hx⟩ (c, 0) ⟨hc, h0⟩).2.2.2 (c', 0) ⟨hc', h0⟩).1
      rw [hnorm] at this
      simpa [indicator_of_mem hxK, Z] using this
    · simp [Z, zeroPieces_eq_zero h hx hxK (hSU hc), zeroPieces_eq_zero h hx hxK (hSU hc'),
        indicator_of_notMem hxK]
  rw [sub_zero] at hmvt
  rw [← assemble_zeroPieces h hx (z := (c, v)) ⟨hSU hc, hball hv⟩,
    ← assemble_zeroPieces h hx (z := (c', v)) ⟨hSU hc', hball hv⟩, ← map_sub]
  refine ((assemble C x).le_opNorm _).trans ?_
  have hI : 0 ≤ ‖v‖ + (core C R).indicator 1 x :=
    add_nonneg (norm_nonneg v) (indicator_nonneg (fun _ _ => zero_le_one) _)
  calc ‖(assemble C x : PieceValue d C →L[ℝ] E)‖ * ‖Z c v - Z c' v‖
      ≤ Bs * (Bp * ‖c - c'‖ * (‖v‖ + (core C R).indicator 1 x)) := by
        refine mul_le_mul (hBs x) ?_ (norm_nonneg _) hBs0
        linarith [norm_le_norm_add_norm_sub' (Z c v - Z c' v) (Z c 0 - Z c' 0),
          mul_add (Bp * ‖c - c'‖) ‖v‖ ((core C R).indicator 1 x)]
    _ = Bs * Bp * ‖c - c'‖ * (‖v‖ + (core C R).indicator 1 x) := by ring
    _ ≤ B * ‖c - c'‖ * (‖v‖ + (core C R).indicator 1 x) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hI

end FloerAnalysis.Punctured

end
