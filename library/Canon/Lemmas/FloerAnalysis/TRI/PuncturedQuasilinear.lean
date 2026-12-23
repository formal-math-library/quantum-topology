/-
The equation on the punctured strip as a quasilinear map.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues

/-!
# The equation on the punctured strip as a quasilinear map

At a fixed parameter the leading coefficient and the pieces of the scaled term of order zero are
bounded with their derivatives in the value, uniformly in the point, and these pieces are combined
by bounded maps.  So they are coefficients of a quasilinear map in the sense of gluing, the map
is the equation of the sections, and the derivative of the equation in the section is its
linearisation.

## Main results

* `FloerAnalysis.Punctured.exists_coefficients`: the coefficients.
* `FloerAnalysis.Punctured.op_eq_puncturedMap`: the map is the equation.
* `FloerAnalysis.Punctured.hasFDerivAt_puncturedMap_slice`: the derivative in the section.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ}

/-- A function continuous on the strip without punctures times a closed ball, composed with a
measurable map with values in the ball, is measurable. -/
theorem aestronglyMeasurable_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {f : (ℝ × ℝ) × E → G} {r : ℝ}
    (hf : ContinuousOn f (puncturedStrip C ×ˢ closedBall 0 r)) {u : ℝ × ℝ → E}
    (hu : AEStronglyMeasurable u (puncturedMeasure C))
    (hmem : ∀ᵐ x ∂puncturedMeasure C, u x ∈ closedBall (0 : E) r) :
    AEStronglyMeasurable (fun x => f (x, u x)) (puncturedMeasure C) := by
  have hg : AEMeasurable (fun x => (x, u x)) (puncturedMeasure C) :=
    aemeasurable_id.prodMk hu.aemeasurable
  have hS : MeasurableSet (puncturedStrip C ×ˢ closedBall (0 : E) r) :=
    (measurableSet_puncturedStrip C).prod measurableSet_closedBall
  have hmap : ∀ᵐ q ∂(puncturedMeasure C).map fun x => (x, u x),
      q ∈ puncturedStrip C ×ˢ closedBall (0 : E) r :=
    (ae_map_iff hg hS).2 (by filter_upwards [hmem, ae_mem_puncturedStrip C] with x h h'
      using ⟨h', h⟩)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hm := hf.aestronglyMeasurable (μ := (puncturedMeasure C).map fun x => (x, u x)) hS
  rw [Measure.restrict_eq_self_of_ae_mem hmap] at hm
  exact hm.comp_aemeasurable hg

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The fibre derivative of a smooth function on the strip without punctures times a ball. -/
theorem contDiffOn_fibreFDeriv {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ρ : ℝ} {f : ℝ × ℝ → V → G}
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × V => f q.1 q.2) (puncturedStrip C ×ˢ ball 0 ρ)) :
    (∀ x ∈ puncturedStrip C, ∀ v ∈ ball (0 : V) ρ, HasFDerivAt (f x) (fderiv ℝ (f x) v) v) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × V => fderiv ℝ (f q.1) q.2)
        (puncturedStrip C ×ˢ ball 0 ρ) := by
  set K : Set ((ℝ × ℝ) × V) := puncturedStrip C ×ˢ ball 0 ρ
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_puncturedStrip C).prod isOpen_ball.uniqueDiffOn
  have hsec : ∀ x ∈ puncturedStrip C, ∀ v ∈ ball (0 : V) ρ, HasFDerivAt (f x)
      ((fderivWithin ℝ (fun q : (ℝ × ℝ) × V => f q.1 q.2) K (x, v)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) V)) v := fun x hx v hv =>
    ((((hf (x, v) ⟨hx, hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt).comp v
      (hasFDerivAt_prodMk_right x v).hasFDerivWithinAt
      fun w hw => ⟨hx, hw⟩).hasFDerivAt (isOpen_ball.mem_nhds hv)
  refine ⟨fun x hx v hv => (hsec x hx v hv).differentiableAt.hasFDerivAt, ?_⟩
  exact ((hf.fderivWithin hKu (by simp)).clm_comp contDiffOn_const).congr
    fun q hq => (hsec q.1 hq.1 q.2 hq.2).fderiv

/-- A family with bounds on a ball has bounded value, bounded derivative and Lipschitz derivative
in the fibre. -/
theorem exists_fibre_bounds {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℝ} {f : ℝ × ℝ → V → G}
    (hf : HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => f x) (ball 0 r)) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ puncturedStrip C, ∀ v ∈ ball (0 : V) r,
      ‖f x v‖ ≤ B ∧ ‖fderiv ℝ (f x) v‖ ≤ B ∧
        ∀ w ∈ ball (0 : V) r, ‖fderiv ℝ (f x) v - fderiv ℝ (f x) w‖ ≤ B * ‖v - w‖ := by
  have hu : UniqueDiffOn ℝ (ball (0 : V) r) := isOpen_ball.uniqueDiffOn
  have hf' := hf.fderivWithin hu (m := ⊤) le_top
  obtain ⟨B₀, -, hB₀⟩ := hf.exists_norm_le
  obtain ⟨B₁, -, hB₁⟩ := hf'.exists_norm_le
  obtain ⟨B₂, hB₂0, hB₂⟩ := hf'.exists_norm_fderivWithin_le le_top hu
  refine ⟨max (max B₀ B₁) B₂, hB₂0.trans (le_max_right _ _), fun x hx v hv => ?_⟩
  have hD : ∀ w ∈ ball (0 : V) r,
      fderivWithin ℝ (f x) (ball 0 r) w = fderiv ℝ (f x) w := fun w hw =>
    fderivWithin_of_isOpen isOpen_ball hw
  refine ⟨(hB₀ ⟨x, hx⟩ v hv).trans ((le_max_left _ _).trans (le_max_left _ _)),
    hD v hv ▸ (hB₁ ⟨x, hx⟩ v hv).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun w hw => ?_⟩
  rw [← hD v hv, ← hD w hw]
  exact (convex_ball (0 : V) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (((hf'.1 ⟨x, hx⟩).differentiableOn (by simp)) z hz).hasFDerivWithinAt)
    (fun z hz => (hB₂ ⟨x, hx⟩ z hz).trans (le_max_right _ _)) hw hv

variable {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} {c : P}

/-- The fixed parameter slices of the coefficients are smooth. -/
theorem contDiffOn_slice (h : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => a q.1 (c, q.2))
        (puncturedStrip C ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => b q.1 (c, q.2))
        (puncturedStrip C ×ˢ ball 0 ρ) := by
  have hι : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hm : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2))
      (puncturedStrip C ×ˢ ball 0 ρ) (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, hc, hq.2⟩
  refine ⟨?_, ?_⟩
  · exact ContDiffOn.comp (g := fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2) h.contDiffOn_lead
      hι.contDiffOn hm
  · exact ContDiffOn.comp (g := fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2) h.contDiffOn_zero
      hι.contDiffOn hm

/-- The fixed parameter slices of the pieces are smooth. -/
theorem contDiffOn_zeroPieces_slice (h : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => zeroPieces C a b q.1 (c, q.2))
      (puncturedStrip C ×ˢ ball 0 ρ) := by
  have hι : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have h2 := (contDiffOn_zeroPieces h).comp hι.contDiffOn
    (s := puncturedStrip C ×ˢ ball (0 : Fin d → ℂ) ρ) fun _ hq => ⟨hq.1, hc, hq.2⟩
  exact h2

/-- The derivative of the scaled term of order zero is the combination of those of the pieces. -/
theorem smul_fderiv_eq_assemble (h : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) {v : Fin d → ℂ} (hv : v ∈ ball (0 : Fin d → ℂ) ρ) :
    scale C x • fderiv ℝ (fun v => b x (c, v)) v =
      (assemble C x).comp (fderiv ℝ (fun v => zeroPieces C a b x (c, v)) v) := by
  obtain ⟨-, hb⟩ := contDiffOn_slice h hc
  have hp := contDiffOn_zeroPieces_slice h hc
  have h1 := ((contDiffOn_fibreFDeriv (f := fun x v => b x (c, v)) hb).1 x hx v hv).const_smul
    (scale C x)
  have h2 := (assemble (d := d) C x).hasFDerivAt.comp v
    ((contDiffOn_fibreFDeriv (f := fun x v => zeroPieces C a b x (c, v)) hp).1 x hx v hv)
  exact h1.unique (h2.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_ball.mem_nhds hv) fun w hw =>
      (assemble_zeroPieces h hx (z := (c, w)) ⟨hc, hw⟩).symm))

/-- The coefficients at one parameter, on a closed ball inside that of the coefficients, as
coefficients of a quasilinear map. -/
theorem exists_coefficients [FiniteDimensional ℝ P] (p : ℝ≥0∞)
    (h : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∃ K : GLUB.Coefficients (puncturedMeasure C) p (Fin d → ℂ),
      K.radius = r ∧ (∀ x v, K.a x v = a x (c, v)) ∧
        (∀ x v, K.b x v = scaledZero C b x (c, v)) ∧
        (∀ x v, K.Da x v = fderiv ℝ (fun v => a x (c, v)) v) ∧
        ∀ x v, K.Db x v = scale C x • fderiv ℝ (fun v => b x (c, v)) v := by
  set E := Fin d → ℂ
  obtain ⟨ha, hb⟩ := contDiffOn_slice h hc
  have hp := contDiffOn_zeroPieces_slice h hc
  obtain ⟨hda, hfa⟩ := contDiffOn_fibreFDeriv (f := fun x v => a x (c, v)) ha
  obtain ⟨hdb, hfb⟩ := contDiffOn_fibreFDeriv (f := fun x v => b x (c, v)) hb
  obtain ⟨r', hrr', hr'ρ⟩ := exists_between hrρ
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hc)
  have hu : UniqueDiffOn ℝ (ball c δ ×ˢ ball (0 : E) r') :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn
  have hι : ContDiff ℝ ∞ fun v : E => (c, v) := contDiff_prodMk_right c
  have hin₀ : HasUniformDerivBounds ⊤ (fun (_ : puncturedStrip C) (v : E) => (c, v))
      (ball 0 r') :=
    HasUniformDerivBounds.of_contDiffOn_isCompact hι.contDiffOn uniqueDiffOn_univ
      (isCompact_closedBall 0 r') (subset_univ _) ball_subset_closedBall isOpen_ball.uniqueDiffOn
  have hmaps : ∀ _x : puncturedStrip C,
      MapsTo (fun v : E => (c, v)) (ball 0 r') (ball c δ ×ˢ ball 0 r') :=
    fun _ v hv => ⟨mem_ball_self hδ, hv⟩
  obtain ⟨Ba, hBa0, hBa⟩ := exists_fibre_bounds (f := fun x v => a x (c, v))
    ((h.bounded_lead.uniform (fun x hx => h.contDiffOn_lead.comp
      (f := fun z : P × E => (x, z)) (contDiff_prodMk_right x).contDiffOn fun z hz => ⟨hx, hz⟩)
      isOpen_ball ball_subset_closedBall hδU (isCompact_closedBall c δ) hr'ρ).comp hin₀ hu
      isOpen_ball.uniqueDiffOn hmaps)
  obtain ⟨Bp, hBp0, hBp⟩ := exists_fibre_bounds
    (f := fun x v => zeroPieces C a b x (c, v))
    ((uniform_zeroPieces h isOpen_ball ball_subset_closedBall hδU (isCompact_closedBall c δ)
      hr'ρ).comp hin₀ hu isOpen_ball.uniqueDiffOn hmaps)
  have hin' : ∀ {v : E}, v ∈ closedBall (0 : E) r → v ∈ ball (0 : E) r' := fun hv =>
    closedBall_subset_ball hrr' hv
  obtain ⟨Bs, hBs0, hBs⟩ := exists_norm_assemble_le (d := d) C
  have hin : ∀ {v : E}, v ∈ closedBall (0 : E) r → v ∈ ball (0 : E) ρ := fun hv =>
    closedBall_subset_ball hrρ hv
  have hS := ae_mem_puncturedStrip C
  have hsub : puncturedStrip C ×ˢ closedBall (0 : E) r ⊆ puncturedStrip C ×ˢ ball 0 ρ :=
    prod_mono subset_rfl (closedBall_subset_ball hrρ)
  have hscale : AEStronglyMeasurable (scale C) (puncturedMeasure C) :=
    (measurable_scale C).1.aestronglyMeasurable
  refine ⟨{
    a := fun x v => a x (c, v)
    b := fun x v => scaledZero C b x (c, v)
    Da := fun x v => fderiv ℝ (fun v => a x (c, v)) v
    Db := fun x v => scale C x • fderiv ℝ (fun v => b x (c, v)) v
    radius := r
    bound := max Ba (Bs * Bp)
    radius_pos := hr
    bound_nonneg := le_max_of_le_left hBa0
    ae_hasFDeriv_a := hS.mono fun x hx v hv => (hda x hx v (hin hv)).hasFDerivWithinAt
    ae_hasFDeriv_b := hS.mono fun x hx v hv =>
      ((hdb x hx v (hin hv)).const_smul (scale C x)).hasFDerivWithinAt
    ae_bound := ?_
    ae_lipschitz := ?_
    aestronglyMeasurable_comp := ?_
    memLp_b_zero := ?_ }, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · filter_upwards [hS] with x hx v hv
    refine ⟨(hBa x hx v (hin' hv)).1.trans (le_max_left _ _),
      (hBa x hx v (hin' hv)).2.1.trans (le_max_left _ _), ?_⟩
    rw [smul_fderiv_eq_assemble h hc hx (hin hv)]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hBs x)
      (hBp x hx v (hin' hv)).2.1
      (norm_nonneg _) hBs0)).trans (le_max_right _ _)
  · filter_upwards [hS] with x hx v hv w hw
    refine ⟨((hBa x hx v (hin' hv)).2.2 w (hin' hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), ?_⟩
    rw [smul_fderiv_eq_assemble h hc hx (hin hv), smul_fderiv_eq_assemble h hc hx (hin hw),
      ← ContinuousLinearMap.comp_sub]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hBs x)
      ((hBp x hx v (hin' hv)).2.2 w (hin' hw)) (norm_nonneg _) hBs0)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro u hu hmem
    exact ⟨aestronglyMeasurable_comp (ha.continuousOn.mono hsub) hu hmem,
      hscale.smul (aestronglyMeasurable_comp (hb.continuousOn.mono hsub) hu hmem),
      aestronglyMeasurable_comp (hfa.continuousOn.mono hsub) hu hmem,
      hscale.smul (aestronglyMeasurable_comp (hfb.continuousOn.mono hsub) hu hmem)⟩
  · have hK := (isCompact_core C R).measurableSet
    have hzero : ∀ᵐ x ∂puncturedMeasure C, x ∉ core C R → scaledZero C b x (c, 0) = 0 := by
      filter_upwards [hS] with x hx hxK
      rw [← assemble_zeroPieces h hx (z := (c, (0 : E))) ⟨hc, mem_ball_self h.radius_pos⟩,
        zeroPieces_eq_zero h hx hxK hc, map_zero]
    refine MemLp.of_le ((memLp_indicator_const p hK (Bs * Bp)
      (Or.inr (measure_core_lt_top C R).ne)))
      (hscale.smul (aestronglyMeasurable_comp (u := fun _ => (0 : E)) (hb.continuousOn.mono hsub)
        aestronglyMeasurable_const (Eventually.of_forall fun _ => mem_closedBall_self hr.le))) ?_
    filter_upwards [hzero, hS] with x hx0 hx
    by_cases hxK : x ∈ core C R
    · rw [indicator_of_mem hxK, Real.norm_of_nonneg (mul_nonneg hBs0 hBp0),
        ← assemble_zeroPieces h hx (z := (c, (0 : E))) ⟨hc, mem_ball_self h.radius_pos⟩]
      exact ((assemble C x).le_opNorm _).trans
        (mul_le_mul (hBs x) (hBp x hx 0 (hin' (mem_closedBall_self hr.le))).1 (norm_nonneg _) hBs0)
    · simp [hx0 hxK, indicator_of_notMem hxK]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}
  {J : GLUB.Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)}
  {K : GLUB.Coefficients (puncturedMeasure C) p (Fin d → ℂ)}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- With these coefficients the quasilinear map is the equation. -/
theorem op_eq_puncturedMap
    (hJ : ∀ ξ : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
      J.val ξ x = rep ξ x ∧
      J.ds ξ x = ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 ∧
      J.dt ξ x = ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2)
    (ha : ∀ x v, K.a x v = a x (c, v)) (hb : ∀ x v, K.b x v = scaledZero C b x (c, v))
    {ξ : PuncturedSections d hC p} (hξ : K.InBall J ξ) : K.op J ξ = puncturedMap a b (c, ξ) := by
  have heq : K.opFun J ξ =ᵐ[puncturedMeasure C] fun x =>
      TR.jetExpr a (scaledZero C b) x (c, (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
    filter_upwards [hJ ξ, rep_ae_eq ξ] with x hx hr
    obtain ⟨h₀, h₁, h₂⟩ := hx
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, ha, hb, h₀, h₁, h₂, ← hr]
  have hm := (K.memLp_opFun J hξ).ae_eq heq
  refine Lp.ext ((K.coeFn_op J hξ).trans (heq.trans ?_))
  rw [puncturedMap, dif_pos hm]
  exact hm.coeFn_toLp.symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The derivative of the equation in the section is the linearisation. -/
theorem hasFDerivAt_puncturedMap_slice
    (hJ : ∀ ξ : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
      J.val ξ x = rep ξ x ∧
      J.ds ξ x = ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 ∧
      J.dt ξ x = ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2)
    (ha : ∀ x v, K.a x v = a x (c, v)) (hb : ∀ x v, K.b x v = scaledZero C b x (c, v))
    {ξ : PuncturedSections d hC p} (hξ : K.InBall J ξ) {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ + m ≤ K.radius) :
    HasFDerivAt (fun η => puncturedMap a b (c, η)) (K.deriv J hξ) ξ := by
  refine (hasFDerivAt_op J K hξ hm hmargin).congr_of_eventuallyEq ?_
  have hsmall : ∀ᶠ η : PuncturedSections d hC p in 𝓝 ξ, J.supConst * ‖η - ξ‖ ≤ m := by
    have : Tendsto (fun η => J.supConst * ‖η - ξ‖) (𝓝 ξ) (𝓝 0) :=
      ((continuous_id.sub continuous_const).norm.const_mul J.supConst).tendsto' ξ 0 (by simp)
    exact this.eventually_le_const hm
  filter_upwards [hsmall] with η hη
  refine (op_eq_puncturedMap hJ ha hb ?_).symm
  filter_upwards [hmargin, J.ae_norm_val_le (η - ξ),
    (J.val.map_add ξ (η - ξ)) ▸ Lp.coeFn_add (J.val ξ) (J.val (η - ξ))] with x h₁ h₂ h₃
  rw [add_sub_cancel] at h₃
  rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
  exact (norm_add_le _ _).trans (by linarith)

end FloerAnalysis.Punctured
