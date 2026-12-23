/-
Representatives of the sections of a chart family for a family of paths in time.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.TimeFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRep.Basic

/-!
# Representatives for joining families

A decaying section `f` of a chart family gives, for a family `K t` of paths, a representative: its
map and frame are those of the section and its potential is at the time `t` that of the equation
of `K t` linearised there.  It lies over the class of the disk of the section, the structures of
`K` read in its frame are the leading coefficient of the linearised equation, and its operator is
the derivative of the equation at the section.

## Main definitions

* `FloerAnalysis.Continuation.IsDecayingSection ρ f`: the sections.

## Main results

* `FloerAnalysis.Continuation.isDecayingSection_rep`: sections of disks decay.
* `FloerAnalysis.Continuation.isOver_memberRep`: the representative lies over the class.
* `FloerAnalysis.Continuation.fderiv_equation_eq_linOperator`: the linearised equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ}

/-- A map of the strip into the ball of radius `ρ` with bounded derivatives of all orders, real
values on the edges and exponential decay at both ends. -/
structure IsDecayingSection (ρ : ℝ) (f : ℝ × ℝ → Fin d → ℂ) : Prop where
  /-- The derivatives of all orders are bounded. -/
  bounds : HasUniformDerivBounds ⊤ (fun _ : Unit => f) HeegaardFloer.strip
  /-- The values lie in a smaller ball. -/
  small : ∃ r, r < ρ ∧ ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r
  /-- The values on the edges are real. -/
  edge : ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 → f q ∈ realVectors d
  /-- The map decays exponentially. -/
  decay : ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ C * Real.exp (-δ * |q.2|)

namespace IsDecayingSection

variable {ρ : ℝ} {f : ℝ × ℝ → Fin d → ℂ}

/-- A decaying section is smooth. -/
theorem contDiffOn (hf : IsDecayingSection ρ f) : ContDiffOn ℝ ∞ f HeegaardFloer.strip :=
  (hf.bounds.1 ()).of_le le_rfl

/-- A decaying section lies in the ball. -/
theorem norm_lt (hf : IsDecayingSection ρ f) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    ‖f q‖ < ρ := by
  obtain ⟨r, hr, hle⟩ := hf.small
  exact (hle q hq).trans_lt hr

/-- A decaying section and its derivative in time tend to zero at the ends. -/
theorem exists_norm_le (hf : IsDecayingSection ρ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ q ∈ HeegaardFloer.strip, T ≤ |q.2| →
      ‖f q‖ ≤ ε ∧ ‖fderivWithin ℝ f HeegaardFloer.strip q (0, 1)‖ ≤ ε := by
  obtain ⟨δ, hδ, C, hC⟩ := hf.decay
  have h1 := fun σ : ℤˣ => Transverse.exists_decay_end σ
    (Transverse.hasBoundedDerivs_end hf.bounds σ 0) hδ (fun p hp _ => hC p hp) 1
  obtain ⟨δ₁, hδ₁, C₁, T₁, hd₁⟩ := h1 1
  obtain ⟨δ₂, hδ₂, C₂, T₂, hd₂⟩ := h1 (-1)
  have small : ∀ c e : ℝ, 0 < e → ∀ᶠ t in atTop, |c| * Real.exp (-e * t) ≤ ε := fun c e he =>
    (show Tendsto (fun t => |c| * Real.exp (-e * t)) atTop (𝓝 0) by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos he))).const_mul |c|)
      |>.eventually_le_const hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (((small C δ hδ).and (small C₁ δ₁ hδ₁)).and
    (small C₂ δ₂ hδ₂))
  refine ⟨max T₀ (max T₁ T₂), fun q hq hT => ?_⟩
  obtain ⟨⟨e0, e1⟩, e2⟩ := hT₀ |q.2| ((le_max_left _ _).trans hT)
  refine ⟨((hC q hq).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans e0, ?_⟩
  have hd : ∀ {c e : ℝ}, ‖iteratedFDerivWithin ℝ 1 f HeegaardFloer.strip q‖ ≤
      c * Real.exp (-e * |q.2|) → |c| * Real.exp (-e * |q.2|) ≤ ε →
      ‖fderivWithin ℝ f HeegaardFloer.strip q (0, 1)‖ ≤ ε := fun {c e} h h' => by
    rw [norm_iteratedFDerivWithin_one _ (TR.uniqueDiffOn_strip q hq)] at h
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
    exact (h.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le)).trans h'
  rcases le_total 0 q.2 with h | h
  · exact hd (hd₁ q hq (by
      simpa [abs_of_nonneg h] using ((le_max_left _ _).trans (le_max_right _ _)).trans hT)) e1
  · exact hd (hd₂ q hq (by
      simpa [abs_of_nonpos h] using ((le_max_right _ _).trans (le_max_right _ _)).trans hT)) e2

/-- A decaying section is a section of the ball. -/
theorem isBallSection (hf : IsDecayingSection ρ f) : GLUB.IsBallSection ρ f := by
  refine ⟨hf.contDiffOn.continuousOn, fun q hq => mem_ball_zero_iff.2 (hf.norm_lt hq),
    fun t => hf.edge _ ⟨by simp, mem_univ _⟩ (.inl rfl),
    fun t => hf.edge _ ⟨by simp, mem_univ _⟩ (.inr rfl), ?_, ?_⟩
  all_goals
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT⟩ := hf.exists_norm_le (half_pos hε)
  · filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (-|T|)))] with q hq hqT
    have h : T ≤ |q.2| := (le_abs_self T).trans
      ((le_neg_of_le_neg (show q.2 ≤ -|T| from hqT)).trans (neg_le_abs _))
    rw [dist_zero_right]
    exact (hT q hq h).1.trans_lt (half_lt_self hε)
  · filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop |T|))] with q hq hqT
    have h : T ≤ |q.2| := (le_abs_self T).trans ((show |T| ≤ q.2 from hqT).trans (le_abs_self _))
    rw [dist_zero_right]
    exact (hT q hq h).1.trans_lt (half_lt_self hε)

end IsDecayingSection

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The term of order zero of the equation of `K` linearised in a chart, as a field of the point,
the value and the derivative in time of a section. -/
def potentialField (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (ContinuousLinearMap.apply ℝ (Fin d → ℂ) a.2).comp
      (fderiv ℝ (fun v => GLUB.chartA Φ (K a.1.1.2) (a.1.1, v)) a.1.2) +
    fderiv ℝ (fun v => GLUB.chartB Φ (K a.1.1.2) (a.1.1, v)) a.1.2

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {f : ℝ × ℝ → Fin d → ℂ}

/-- The map of the representative. -/
theorem map_memberRep (q : ℝ × ℝ) : (memberRep Φ K f).map q = Φ (q, f q) := rfl

/-- The frame of the representative. -/
theorem frame_memberRep (q : ℝ × ℝ) :
    (memberRep Φ K f).frame q = GLUB.fibreDeriv Φ (q, f q) := rfl

/-- The map is the one of the representatives of the paths. -/
theorem map_memberRep_eq (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (memberRep Φ K f).map = (Transverse.chartRep Φ J f).map :=
  funext fun q => (map_memberRep q).trans (Transverse.map_chartRep Φ J f q).symm

/-- The frame is the one of the representatives of the paths. -/
theorem frame_memberRep_eq (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (memberRep Φ K f).frame = (Transverse.chartRep Φ J f).frame :=
  funext fun q => (frame_memberRep q).trans (Transverse.frame_chartRep Φ J f q).symm

/-- The potential through the field. -/
theorem potential_memberRep (q : ℝ × ℝ) : (memberRep Φ K f).potential q =
    potentialField Φ K ((q, f q), fderivWithin ℝ f HeegaardFloer.strip q (0, 1)) := rfl

/-- The family read in the frame of the representative is the leading coefficient. -/
theorem familyLead_memberRep (q : ℝ × ℝ) :
    Orientation.familyLead (memberRep Φ K f) K q = GLUB.chartA Φ (K q.2) (q, f q) := rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R R' T : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The coefficients of the family are smooth in the point and the value. -/
theorem contDiffOn_coefficients
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) :
    ContDiffOn ℝ ∞ (fun z => GLUB.chartA Φ (K z.1.2) z) (HeegaardFloer.strip ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun z => GLUB.chartB Φ (K z.1.2) z) (HeegaardFloer.strip ×ˢ ball 0 ρ) := by
  have hin : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2))) (HeegaardFloer.strip ×ˢ ball 0 ρ) :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  exact ⟨(hab.contDiffOn_lead.comp hin fun q hq => ⟨hq.1, mem_univ _, hq.2⟩).congr fun z _ => by
      simp only [Function.comp_apply, familyLead, chartLead],
    (hab.contDiffOn_zero.comp hin fun q hq => ⟨hq.1, mem_univ _, hq.2⟩).congr fun z _ => by
      simp only [Function.comp_apply, familyZero, chartZero]⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential field is smooth. -/
theorem contDiffOn_potentialField
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) :
    ContDiffOn ℝ ∞ (potentialField Φ K)
      ((HeegaardFloer.strip ×ˢ ball (0 : Fin d → ℂ) ρ) ×ˢ univ) := by
  obtain ⟨hsA, hsB⟩ := contDiffOn_coefficients hab
  have hA := Transverse.contDiffOn_fderiv_fibre hsA
  have hB := Transverse.contDiffOn_fderiv_fibre hsB
  refine contDiffOn_clm_apply.2 fun v => ?_
  exact (((hA.comp contDiff_fst.contDiffOn fun _ ha => ha.1).clm_apply
    contDiffOn_const).clm_apply contDiffOn_snd).add
    ((hB.comp contDiff_fst.contDiffOn fun _ ha => ha.1).clm_apply contDiffOn_const)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- An end of a representative depends only on its late values. -/
theorem hasEnd_congr_late {r r' : StripRep d X} {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) {T₀ : ℝ}
    (h : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ ((σ : ℤ) : ℝ) * q.2 →
      r'.map q = r.map q ∧ r'.frame q = r.frame q ∧ r'.potential q = r.potential q) :
    r'.HasEnd z σ := by
  obtain ⟨l, l', hinv, hl, ⟨R₁, hR₁⟩, hm, hfr, hp⟩ := he
  refine ⟨l, l', hinv, hl, ⟨max R₁ T₀, fun q hq hqR => ?_⟩,
    Orientation.convergesAtEnd_congr_tail (R₀ := T₀) hm fun q hq hqT => ?_,
    Orientation.convergesAtEnd_congr_tail (R₀ := T₀) hfr fun q hq hqT => ?_,
    Orientation.convergesAtEnd_congr_tail (R₀ := T₀) hp fun q hq hqT => (h q hq hqT.le).2.2⟩
  · rw [(h q hq ((le_max_right _ _).trans hqR)).1]
    exact hR₁ q hq ((le_max_left _ _).trans hqR)
  · rw [(h q hq hqT.le).1]
  · obtain ⟨h₁, h₂, -⟩ := h q hq hqT.le
    simp only [StripRep.frameInChart]
    rw [h₂]
    exact congrArg (fun D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => D.comp (r.frame q))
      (congrArg (fun w => show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) w) h₁)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The section of a disk with exponential ends decays. -/
theorem isDecayingSection_rep (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) : IsDecayingSection ρ (CR.rep ξ) := by
  obtain ⟨hb, hdec⟩ := Transverse.exists_bounds_section hc hsm hends hξ
  obtain ⟨r, hr, hle⟩ := hξ.1
  exact ⟨hb, ⟨r, hr, fun q _ => hle q⟩, fun q _ he => Transverse.rep_mem_realVectors ξ he, hdec⟩

/-- **The representative lies over the class** of the disk of the section. -/
theorem isOver_memberRep (hK : Orientation.IsTamedJoining Tα Tβ K T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (habt : ∀ t, IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => K t) (chartZero Φ fun _ => K t))
    (hf : IsDecayingSection ρ f) {u : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, f q)) :
    (memberRep Φ K f).IsOver (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) := by
  obtain ⟨r, hrρ, hr⟩ := hf.small
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (0, 0) ⟨by simp, mem_univ _⟩)
  obtain ⟨δ, hδ, C, hdec⟩ := hf.decay
  have hsmall : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ < ρ := fun q hq => hf.norm_lt hq
  have hreal : ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 → f q ∈ realVectors d := hf.edge
  have hend : ∀ (σ : ℤˣ) (z : X),
      (Transverse.chartRep Φ (K (((σ : ℤ) : ℝ) * T)) f).HasEnd z σ →
        (memberRep Φ K f).HasEnd z σ := fun σ z he =>
    hasEnd_congr_late he (T₀ := T) fun q _ hqT => ⟨by rw [← map_memberRep_eq],
      by rw [← frame_memberRep_eq], by
        rw [Transverse.potential_chartRep, ← hK.eq_end σ hqT]
        rfl⟩
  refine ⟨⟨u, hw, rfl, fun q hq => by
      rw [Transverse.diskExtension_stripPoint, hu q hq, map_memberRep]⟩,
    fun q hq => ?_, by
      rw [map_memberRep_eq (K 0), frame_memberRep_eq (K 0)]
      exact Transverse.contMDiffOn_chartRep_frame hc hf.contDiffOn hsmall,
    ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hi := hc.isInvertible _ (Transverse.mk_mem_source hc hq (hsmall q hq))
    exact ⟨ContinuousLinearMap.ext fun v => hi.self_apply_inverse v,
      ContinuousLinearMap.ext fun v => hi.inverse_apply_self v⟩
  · exact (contDiffOn_potentialField hab).comp
      (f := fun q => ((q, f q), fderivWithin ℝ f HeegaardFloer.strip q (0, 1)))
      ((contDiffOn_id.prodMk hf.contDiffOn).prodMk
        ((hf.contDiffOn.fderivWithin TR.uniqueDiffOn_strip le_rfl).clm_apply contDiffOn_const))
      fun q hq => ⟨⟨hq, mem_ball_zero_iff.2 (hsmall q hq)⟩, mem_univ _⟩
  · have hq : ((1 : ℝ), t) ∈ HeegaardFloer.strip := ⟨by simp, mem_univ _⟩
    rw [map_memberRep_eq (K 0), frame_memberRep_eq (K 0)]
    exact Transverse.frame_image_chartRep hc hq (hsmall _ hq) (hreal _ hq (.inr rfl))
      (hc.edge_one t)
  · have hq : ((0 : ℝ), t) ∈ HeegaardFloer.strip := ⟨by simp, mem_univ _⟩
    rw [map_memberRep_eq (K 0), frame_memberRep_eq (K 0)]
    exact Transverse.frame_image_chartRep hc hq (hsmall _ hq) (hreal _ hq (.inl rfl))
      (hc.edge_zero t)
  · exact hend (-1) x (Transverse.hasEnd_chartRep hc (hK.tamed _).1 (habt _) hr0 hrρ hf.bounds hr
      hδ hdec (-1) (fun q hq hqR => hc.zero_neg q hq (by simp at hqR; exact lt_neg.2 hqR))
      fun q t hq hqR ht => hc.static_neg q t hq (by simp at hqR; exact lt_neg.2 hqR)
        (by simp at ht; exact lt_neg.2 ht))
  · exact hend 1 y (Transverse.hasEnd_chartRep hc (hK.tamed _).1 (habt _) hr0 hrρ hf.bounds hr
      hδ hdec 1 (fun q hq hqR => hc.zero_pos q hq (by simpa using hqR))
      fun q t hq hqR ht => hc.static_pos q t hq (by simpa using hqR) (by simpa using ht))

/-- **The linearised equation in operator form.**  At a decaying section the
derivative of the equation is the operator of the family along the representative. -/
theorem fderiv_equation_eq_linOperator (hp : 2 < p) (hp' : p ≠ ⊤)
    (hK : Orientation.IsTamedJoining Tα Tβ K T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (habt : ∀ t, IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => K t) (chartZero Φ fun _ => K t))
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u)
    {ξ : StripSections d p} (hf : IsDecayingSection ρ (CR.rep ξ))
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q)) :
    fderiv ℝ (equation (p := p) Φ K) ξ =
      TR.linOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
        (memberRep Φ K (CR.rep ξ)).potential := by
  have hover := isOver_memberRep hK hc hab habt hf hw hu
  obtain ⟨-, hPb⟩ := Orientation.hasUniformDerivBounds_coefficients hover (hK.tamed 0).1
  set z : EuclideanSpace ℝ (Fin 0) × StripSections d p := (0, ξ)
  obtain ⟨hsA, hsB⟩ := contDiffOn_coefficients hab
  set a := familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K
  set b := familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K
  set w := fun q => fderivWithin ℝ (CR.rep ξ) HeegaardFloer.strip q (0, 1)
  have hzd : z ∈ stripDomain univ ρ := by
    obtain ⟨r, hr, hle⟩ := hf.small
    refine ⟨mem_univ _, r, hr, fun q => ?_⟩
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact hle q hq
    · rw [CR.rep_of_notMem ξ hq, norm_zero]
      exact (norm_nonneg _).trans (hle (0, 0) ⟨by simp, mem_univ _⟩)
  have hwc : ContinuousOn w HeegaardFloer.strip :=
    (hf.contDiffOn.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).clm_apply
      continuousOn_const
  have hw0 : ∀ ε > 0, ∃ T, ∀ q ∈ HeegaardFloer.strip, T ≤ |q.2| → ‖w q‖ ≤ ε := fun ε hε =>
    (hf.exists_norm_le hε).imp fun T hT q hq hqT => (hT q hq hqT).2
  obtain ⟨hLc, hZc, ⟨C₁, hC₁⟩, -⟩ := linCoeff_props hab hp hp' hzd hwc hw0
  have hder : fderiv ℝ (equation (p := p) Φ K) ξ =
      (fderiv ℝ (stripMap a b) z).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (StripSections d p)) :=
    ((((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hzd)).differentiableAt
        (by simp)).hasFDerivAt.comp ξ
      (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)).fderiv
  have hlin := fderiv_stripMap_comp_inr hab hp hp' hzd hwc hw0
    (jet_snd_snd_ae_eq (hf.contDiffOn.of_le (by exact_mod_cast le_top)))
  have hZ : ∀ q ∈ HeegaardFloer.strip,
      linZero a b z w q = (memberRep Φ K (CR.rep ξ)).potential q := by
    intro q hq
    have hd : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        {F : (ℝ × ℝ) × (Fin d → ℂ) → Z}, ContDiffOn ℝ ∞ F (HeegaardFloer.strip ×ˢ ball 0 ρ) →
        fderiv ℝ (fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => F (q, c.2))
            ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q) =
          (fderiv ℝ (fun v => F (q, v)) (CR.rep ξ q)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Fin d → ℂ)) := by
      intro Z _ _ F hF
      have hd : DifferentiableAt ℝ (fun v => F (q, v)) (CR.rep ξ q) :=
        ((hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (s := ball (0 : Fin d → ℂ) ρ) fun v hv => ⟨hq, hv⟩).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hf.norm_lt hq)))).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q)))).fderiv
    have eA : a q = fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) =>
        (fun z => GLUB.chartA Φ (K z.1.2) z) (q, c.2) := by
      funext c
      simp only [a, familyLead, chartLead]
    have eB : b q = fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) =>
        (fun z => GLUB.chartB Φ (K z.1.2) z) (q, c.2) := by
      funext c
      simp only [b, familyZero, chartZero]
    ext v : 1
    rw [linZero_apply, eA, eB, hd hsA, hd hsB, potential_memberRep]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      potentialField, add_apply, ContinuousLinearMap.apply_apply]
    rfl
  obtain ⟨CP, -, hCP⟩ := hPb.exists_norm_le
  rw [hder, hlin]
  refine Eq.symm (ContinuousLinearMap.ext fun η => Lp.ext ?_)
  filter_upwards [linOperator_ae_eq (p := p) hLc (hPb.1 ()).continuousOn
      ⟨max C₁ CP, fun q hq => ⟨(hC₁ q hq).1.trans (le_max_left _ _),
        (hCP () q hq).trans (le_max_right _ _)⟩⟩ η,
    linOperator_ae_eq (p := p) hLc hZc ⟨C₁, hC₁⟩ η, CR.ae_mem_strip] with q h₁ h₂ hq
  rw [h₂, hZ q hq]
  exact h₁

end FloerAnalysis.Continuation
