/-
Sections cut off beyond a time and their representatives.
-/
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FloerApplications.Signs.StillRep
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingCuts

/-!
# Sections cut off

A decaying section multiplied by a cut-off of the time is a decaying section, and where it
vanishes beyond a time its representative for a straight joining stands still beyond some time.
Where two chart families are joined, two such representatives have one frame at the seam.

## Main definitions

* `FarFloer.Signs.middleCutoff R`: the cut-off that is one up to `R` and zero beyond `R + 1`.

## Main results

* `FarFloer.Signs.isDecayingSection_cut`: cut sections decay.
* `FarFloer.Signs.agreeAt_memberRep_clamp`: their representatives stand still.
* `FarFloer.Signs.fibreDeriv_seam`: the frames agree at the seam.
-/

open scoped Manifold ContDiff Topology ENNReal Pointwise
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.Continuation

noncomputable section

namespace FarFloer.Signs

section Cutoff

/-- One up to the time `R` on both sides and zero beyond `R + 1`. -/
def middleCutoff (R t : ℝ) : ℝ :=
  Real.smoothTransition (R + 1 - t) * Real.smoothTransition (R + 1 + t)

/-- The cut-off is smooth. -/
theorem contDiff_middleCutoff (R : ℝ) : ContDiff ℝ ∞ (middleCutoff R) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- The cut-off is one up to `R`. -/
theorem middleCutoff_eq_one {R t : ℝ} (h : |t| ≤ R) : middleCutoff R t = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [middleCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The cut-off vanishes beyond `R + 1`. -/
theorem middleCutoff_eq_zero {R t : ℝ} (h : R + 1 ≤ |t|) : middleCutoff R t = 0 := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [middleCutoff, Real.smoothTransition.zero_of_nonpos (show R + 1 - t ≤ 0 by linarith),
      zero_mul]
  · rw [abs_of_nonpos h0] at h
    rw [middleCutoff, Real.smoothTransition.zero_of_nonpos (show R + 1 + t ≤ 0 by linarith),
      mul_zero]

/-- The slopes of the cut-offs are bounded uniformly. -/
theorem exists_slope_middleCutoff : ∃ C, ∀ R t, |deriv (middleCutoff R) t| ≤ C := by
  obtain ⟨C, hC⟩ := GLUA.exists_bound_deriv_smoothTransition
  refine ⟨C + C, fun R t => ?_⟩
  have h₁ : ∀ u, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u := fun u =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hd := ((h₁ (R + 1 - t)).comp t ((hasDerivAt_id t).const_sub (R + 1))).mul
    ((h₁ (R + 1 + t)).comp t ((hasDerivAt_id t).const_add (R + 1)))
  refine (congrArg abs (hd.deriv : deriv (middleCutoff R) t = _)).le.trans ?_
  simp only [Function.comp_apply, mul_neg, mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  · rw [abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)
  · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)

/-- The cut-off is a cut-off. -/
theorem isCutoff_middleCutoff (R : ℝ) : GLUA.IsCutoff (middleCutoff R) := by
  refine ⟨contDiff_middleCutoff R, fun t => ?_, exists_slope_middleCutoff.imp fun _ h => h R⟩
  rw [middleCutoff, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The derivatives of all orders of the cut-off are bounded. -/
theorem exists_bound_middleCutoff (R : ℝ) (k : ℕ) :
    ∃ C, ∀ t, ‖iteratedFDeriv ℝ k (middleCutoff R) t‖ ≤ C := by
  have hs : HasCompactSupport (middleCutoff R) :=
    HasCompactSupport.intro (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun t ht =>
      middleCutoff_eq_zero (not_lt.1 fun h => ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
  exact ((contDiff_middleCutoff R).continuous_iteratedFDeriv
    (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support (hs.iteratedFDeriv k)

end Cutoff

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj} {ρ : ℝ}

/-- The representative of a translated section. -/
theorem rep_shift (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj)
    (c : ℝ) (ξ : TR.StripSections d p) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    CR.rep (hW.shift c ξ) q = CR.rep ξ (q.1, q.2 + c) := by
  have e : hW.shift c ξ = Orientation.moveSection (-c) ξ :=
    Subtype.ext (by
      show GLUA.translation GLUA.isTimeInvariant_strip c (CR.jet ξ) =
        GLUA.translation GLUA.isTimeInvariant_strip (-(-c)) (CR.jet ξ)
      rw [neg_neg])
  rw [e, Orientation.rep_moveSection _ _ hq, sub_neg_eq_add]

/-- The representative of a section cut off. -/
theorem rep_cut (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj)
    {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) (ξ : TR.StripSections d p) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) : CR.rep (hW.cut hχ ξ) q = χ q.2 • CR.rep ξ q :=
  Orientation.rep_cutSection hχ ξ hq

/-- A map equal on the strip to a decaying section is one. -/
theorem isDecayingSection_congr {f g : ℝ × ℝ → Fin d → ℂ} (hf : IsDecayingSection ρ f)
    (h : EqOn g f HeegaardFloer.strip) : IsDecayingSection ρ g := by
  obtain ⟨r, hr, hle⟩ := hf.small
  obtain ⟨δ, hδ, C, hC⟩ := hf.decay
  exact ⟨hf.bounds.congr fun _ => h, ⟨r, hr, fun q hq => (h hq).symm ▸ hle q hq⟩,
    fun q hq he => (h hq).symm ▸ hf.edge q hq he, δ, hδ, C, fun q hq => (h hq).symm ▸ hC q hq⟩

/-- A decaying section cut off beyond a time decays. -/
theorem isDecayingSection_cut {ξ : TR.StripSections d p} (hf : IsDecayingSection ρ (CR.rep ξ))
    (R : ℝ) : IsDecayingSection ρ (CR.rep (hW.cut (isCutoff_middleCutoff R) ξ)) :=
  isDecayingSection_congr (hf.smul (contDiff_middleCutoff R) (isCutoff_middleCutoff R).abs_le_one
    (exists_bound_middleCutoff R)) fun _ hq => rep_cut hW _ _ hq

/-- The strip moved in time is the strip. -/
theorem vadd_strip (c : ℝ) : ((0 : ℝ), c) +ᵥ HeegaardFloer.strip = HeegaardFloer.strip := by
  ext q
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp [HeegaardFloer.strip]

/-- A decaying section moved in time decays. -/
theorem isDecayingSection_comp_shift {f : ℝ × ℝ → Fin d → ℂ} (hf : IsDecayingSection ρ f)
    (c : ℝ) : IsDecayingSection ρ fun q => f (q + (0, c)) := by
  have hm : ∀ q ∈ HeegaardFloer.strip, q + (0, c) ∈ HeegaardFloer.strip := fun q hq =>
    ⟨by simpa using hq.1, mem_univ _⟩
  obtain ⟨r, hr, hle⟩ := hf.small
  obtain ⟨δ, hδ, C, hC⟩ := hf.decay
  refine ⟨⟨fun i => (hf.bounds.1 i).comp (contDiff_id.add contDiff_const).contDiffOn hm,
      fun k hk => (hf.bounds.2 k hk).imp fun D hD i q hq => ?_⟩,
        ⟨r, hr, fun q hq => hle _ (hm q hq)⟩,
    fun q hq he => hf.edge _ (hm q hq) (by simpa using he),
    δ, hδ, |C| * Real.exp (δ * |c|), fun q hq => ?_⟩
  · rw [iteratedFDerivWithin_comp_add_right, vadd_strip]
    exact hD i _ (hm q hq)
  · refine (hC _ (hm q hq)).trans ?_
    rw [Prod.snd_add, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    have h := abs_add_le (q.2 + c) (-c)
    rw [add_neg_cancel_right, abs_neg] at h
    nlinarith

/-- Where at each point one of two decaying sections vanishes their sum decays. -/
theorem isDecayingSection_add {f g : ℝ × ℝ → Fin d → ℂ} (hf : IsDecayingSection ρ f)
    (hg : IsDecayingSection ρ g) (h : ∀ q ∈ HeegaardFloer.strip, f q = 0 ∨ g q = 0) :
    IsDecayingSection ρ fun q => f q + g q := by
  obtain ⟨r, hr, hle⟩ := hf.small
  obtain ⟨s, hs, hles⟩ := hg.small
  obtain ⟨δ, hδ, C, hC⟩ := hf.decay
  obtain ⟨δ', hδ', C', hC'⟩ := hg.decay
  refine ⟨hf.bounds.add hg.bounds TR.uniqueDiffOn_strip, ⟨max r s, max_lt hr hs, fun q hq => ?_⟩,
    fun q hq he i => ?_, min δ δ', lt_min hδ hδ', |C| + |C'|, fun q hq => ?_⟩
  · rcases h q hq with h0 | h0 <;> rw [h0]
    · rw [zero_add]
      exact (hles q hq).trans (le_max_right _ _)
    · rw [add_zero]
      exact (hle q hq).trans (le_max_left _ _)
  · simp [hf.edge q hq he i, hg.edge q hq he i]
  · have hexp : ∀ e, min δ δ' ≤ e → Real.exp (-e * |q.2|) ≤ Real.exp (-min δ δ' * |q.2|) :=
      fun e he => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg he) (abs_nonneg _))
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hC q hq).trans ?_) ((hC' q hq).trans ?_))
    · exact mul_le_mul (le_abs_self C) (hexp δ (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg C)
    · exact mul_le_mul (le_abs_self C') (hexp δ' (min_le_right _ _)) (Real.exp_pos _).le
        (abs_nonneg C')

/-- The derivative along the strip of a map moved in time. -/
theorem fderivWithin_comp_shift (f : ℝ × ℝ → Fin d → ℂ) (c : ℝ) (q : ℝ × ℝ) :
    fderivWithin ℝ (fun a => f (a + (0, c))) HeegaardFloer.strip q =
      fderivWithin ℝ f HeegaardFloer.strip (q + (0, c)) := by
  rw [fderivWithin_comp_add_right, vadd_strip]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y z z' : X} {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W W₁ W₂ : Set ((ℝ × ℝ) × X)} {R : ℝ}

/-- Chart families with one fibre near a value have there one fibre derivative. -/
theorem fibreDeriv_eq_of_static [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ρ' R' : ℝ}
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hc' : TR.IsDiscChart Tα Tβ z z' Φ₁ Ψ₁ V₁ W₁ ρ' R')
    {q q' : ℝ × ℝ} {v : Fin d → ℂ} (hv : (q, v) ∈ V) (hv' : (q', v) ∈ V₁)
    (h : ∀ᶠ u in 𝓝 v, Φ (q, u) = Φ₁ (q', u)) :
    GLUB.fibreDeriv Φ (q, v) = GLUB.fibreDeriv Φ₁ (q', v) := by
  rw [← mfderiv_fibre hc hv, ← mfderiv_fibre hc' hv']
  exact Filter.EventuallyEq.mfderiv_eq h

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

/-- Where a section vanishes beyond `R₀`, its derivative in time vanishes beyond. -/
theorem fderivWithin_eq_zero_of_eventually {f : ℝ × ℝ → Fin d → ℂ} {R₀ : ℝ}
    (hf : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f q = 0) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (h : R₀ < |q.2|) :
    fderivWithin ℝ f HeegaardFloer.strip q (0, 1) = 0 := by
  have hev : f =ᶠ[𝓝[HeegaardFloer.strip] q] fun _ => (0 : Fin d → ℂ) :=
    mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun a : ℝ × ℝ => |a.2|)).mem_nhds h))
      self_mem_nhdsWithin) fun a ha => hf a ha.2 (le_of_lt ha.1)
  rw [hev.fderivWithin_eq_of_mem hq, fderivWithin_const_apply]
  rfl

/-- **The representative of a section that vanishes late stands still late.** -/
theorem agreeAt_memberRep_clamp (hK : IsStraightJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {f : ℝ × ℝ → Fin d → ℂ} {R₀ R' : ℝ}
    (hf : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f q = 0) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
    (hT : T ≤ R') {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (hqR : R' ≤ |q.2|) :
    AgreeAt (memberRep Φ K f) (memberRep Φ K f) q (GLUB.clampTime R' q) := by
  have hR0 := hc.time_nonneg
  set q' := GLUB.clampTime R' q
  have hq' : q' ∈ HeegaardFloer.strip := ⟨hq.1, mem_univ _⟩
  obtain ⟨σ, hσq, hσq'⟩ : ∃ σ : ℝ, (σ = 1 ∧ R' ≤ q.2 ∨ σ = -1 ∧ q.2 ≤ -R') ∧ q'.2 = σ * R' := by
    rcases le_total 0 q.2 with h | h
    · rw [abs_of_nonneg h] at hqR
      exact ⟨1, .inl ⟨rfl, hqR⟩, by
        simp only [q', GLUB.clampTime, min_eq_left hqR, max_eq_right (show -R' ≤ R' by linarith),
          one_mul]⟩
    · rw [abs_of_nonpos h] at hqR
      exact ⟨-1, .inr ⟨rfl, by linarith⟩, by
        simp only [q', GLUB.clampTime, min_eq_right (show q.2 ≤ R' by linarith),
          max_eq_left (show q.2 ≤ -R' by linarith), neg_one_mul]⟩
  have habs : |q'.2| = R' := by
    rcases hσq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hσq', abs_of_nonneg (show 0 ≤ R' by linarith)]
  have hz : f q = 0 := hf q hq (by linarith)
  have hz' : f q' = 0 := hf q' hq' (by linarith)
  have hmem : ∀ a ∈ HeegaardFloer.strip, (a, (0 : Fin d → ℂ)) ∈ V := fun a ha =>
    hc.subset_source ⟨ha, mem_ball_self hc.radius_pos⟩
  have hball : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (0 : Fin d → ℂ) := ball_mem_nhds _ hc.radius_pos
  have hΦ : ∀ᶠ u in 𝓝 (0 : Fin d → ℂ), Φ (q, u) = Φ (q', u) := by
    filter_upwards [hball] with u hu
    have hV : (q, u) ∈ V := hc.subset_source ⟨hq, hu⟩
    rcases hσq with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (hc.static_pos _ q'.2 hV (show R < q.2 by linarith) (by rw [hσq']; linarith)).2
    · exact (hc.static_neg _ q'.2 hV (show q.2 < -R by linarith) (by rw [hσq']; linarith)).2
  have hfr : (memberRep Φ K f).frame q = (memberRep Φ K f).frame q' := by
    rw [frame_memberRep, frame_memberRep, hz, hz']
    exact fibreDeriv_eq_of_static hc hc (hmem q hq) (hmem q' hq') hΦ
  have hab := hK.isStripCoeff hc
  have hst : ∀ u ∈ ball (0 : Fin d → ℂ) ρ,
      GLUB.chartA Φ (K q.2) (q, u) = GLUB.chartA Φ (K q'.2) (q', u) ∧
        GLUB.chartB Φ (K q.2) (q, u) = GLUB.chartB Φ (K q'.2) (q', u) := by
    intro u hu
    have hz₀ : ((0 : EuclideanSpace ℝ (Fin 0)), u) ∈
        (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin d → ℂ) ρ := ⟨mem_univ _, hu⟩
    have hRT : max (R + 1) T ≤ R' := max_le hR hT
    rcases hσq with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have e₁ := hab.static_pos q.1 hq.1 q.2 (hRT.trans h) _ hz₀
      have e₂ := hab.static_pos q.1 hq.1 q'.2 (by rw [hσq', one_mul]; exact hRT) _ hz₀
      exact ⟨e₁.1.trans e₂.1.symm, e₁.2.trans e₂.2.symm⟩
    · have e₁ := hab.static_neg q.1 hq.1 q.2 (by linarith) _ hz₀
      have e₂ := hab.static_neg q.1 hq.1 q'.2 (by rw [hσq']; linarith) _ hz₀
      exact ⟨e₁.1.trans e₂.1.symm, e₁.2.trans e₂.2.symm⟩
  refine ⟨?_, hfr, congrArg ContinuousLinearMap.inverse hfr, ?_⟩
  · rw [map_memberRep, map_memberRep, hz, hz']
    exact hΦ.self_of_nhds
  · simp only [potential_memberRep, potentialField, hz, hz',
      fderivWithin_eq_zero_of_eventually hf hq (by linarith),
      fderivWithin_eq_zero_of_eventually hf hq' (by linarith)]
    rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset hball fun u hu => (hst u hu).1),
      Filter.EventuallyEq.fderiv_eq (mem_of_superset hball fun u hu => (hst u hu).2)]

/-- **The seam.**  In joined charts representatives of sections that vanish there have one
frame. -/
theorem fibreDeriv_seam (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    {s t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) (ht' : t' < -R) :
    GLUB.fibreDeriv Φ₁ ((s, t), (0 : Fin d → ℂ)) = GLUB.fibreDeriv Φ₂ ((s, t'), 0) := by
  have hin : ∀ u ∈ ball (0 : Fin d → ℂ) ρ, ((s, t), u) ∈ V₁ := fun u hu =>
    h.fst.subset_source ⟨⟨hs, mem_univ _⟩, hu⟩
  refine fibreDeriv_eq_of_static h.fst h.snd (hin 0 (mem_ball_self h.fst.radius_pos))
    (h.snd.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.fst.radius_pos⟩) ?_
  filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) h.fst.radius_pos] with u hu
  exact (h.agree s t t' u ht ht').2 (hin u hu)

end FarFloer.Signs
