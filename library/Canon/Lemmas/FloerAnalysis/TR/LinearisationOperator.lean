/-
The linearised equation in a section, as a first order operator on the strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge

/-!
# The linearised equation as an operator `∂_s + J ∂_t + A`

At a parameter `c` and a section `ξ` the derivative of the equation of a strip in the section is
`η ↦ ∂η/∂s + J ∂η/∂t + A η` with `J x = a (x, c, ξ x)` and
`A x = (D_v a (x, c, ξ x) ·) (∂ξ/∂t) + D_v b (x, c, ξ x)`.  Both are continuous and bounded on the
closed strip when `∂ξ/∂t` is continuous there and tends to zero at the ends, and at the ends they
tend to the coefficients of the static equation at the zero section.

## Main definitions

* `FloerAnalysis.TR.linLead`, `FloerAnalysis.TR.linZero`: the two coefficients.

## Main results

* `FloerAnalysis.TR.IsSmoothStripCoeff.linCoeff_props`, `FloerAnalysis.TR.linCoeff_props`:
  continuity, bounds and limits at the ends.
* `FloerAnalysis.TR.jet_snd_snd_ae_eq`: the stored `∂ξ/∂t` of a section of class `C¹` is classical.
* `FloerAnalysis.TR.IsSmoothStripCoeff.fderiv_stripMap_comp_inr`,
  `FloerAnalysis.TR.fderiv_stripMap_comp_inr`: the derivative in the section is the operator.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

/-- The derivative in the second variable of a family smooth on `S × O`, `O` open, is continuous
on `S × O`, and is the derivative of each member. -/
theorem continuousOn_fibreDeriv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {O : Set F} (hS : UniqueDiffOn ℝ S) (hO : IsOpen O) {f : E → F → G}
    (hf : ContDiffOn ℝ ∞ (fun q : E × F => f q.1 q.2) (S ×ˢ O)) :
    ContinuousOn (fun q : E × F => fderiv ℝ (f q.1) q.2) (S ×ˢ O) ∧
      ∀ q ∈ S ×ˢ O, DifferentiableAt ℝ (f q.1) q.2 := by
  have hu : UniqueDiffOn ℝ (S ×ˢ O) := hS.prod hO.uniqueDiffOn
  have hd : ∀ q ∈ S ×ˢ O, HasFDerivAt (f q.1)
      ((fderivWithin ℝ (fun q : E × F => f q.1 q.2) (S ×ˢ O) q).comp
        (ContinuousLinearMap.inr ℝ E F)) q.2 := by
    intro q hq
    have h := ((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hi : HasFDerivWithinAt (fun z : F => (q.1, z)) (ContinuousLinearMap.inr ℝ E F) O q.2 :=
      (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
    exact (h.comp q.2 hi fun z hz =>
      (⟨hq.1, hz⟩ : (q.1, z) ∈ S ×ˢ O)).hasFDerivAt (hO.mem_nhds hq.2)
  refine ⟨?_, fun q hq => (hd q hq).differentiableAt⟩
  exact ((hf.continuousOn_fderivWithin hu (by simp)).clm_comp continuousOn_const).congr
    fun q hq => (hd q hq).fderiv

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The leading coefficient of the linearised equation at `(c, ξ)`. -/
def linLead (a : LeadCoeff d P) (z : P × StripSections d p) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  a x (z.1, CR.rep z.2 x)

/-- The coefficient of order zero of the linearised equation at `(c, ξ)`, for the value `ζ` of
`∂ξ/∂t`. -/
def linZero (a : LeadCoeff d P) (b : ZeroCoeff d P) (z : P × StripSections d p)
    (ζ : ℝ × ℝ → Fin d → ℂ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (ζ x)).comp
      (fderiv ℝ (a x) (z.1, CR.rep z.2 x)) + fderiv ℝ (b x) (z.1, CR.rep z.2 x)).comp
    (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))

/-- The value of the coefficient of order zero. -/
theorem linZero_apply (a : LeadCoeff d P) (b : ZeroCoeff d P) (z : P × StripSections d p)
    (ζ : ℝ × ℝ → Fin d → ℂ) (x : ℝ × ℝ) (v : Fin d → ℂ) :
    linZero a b z ζ x v = fderiv ℝ (a x) (z.1, CR.rep z.2 x) (0, v) (ζ x) +
      fderiv ℝ (b x) (z.1, CR.rep z.2 x) (0, v) :=
  rfl

variable {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}

/-- A family on the strip, static beyond `R` and continuous on `strip × K` for a compact `K`,
converges along values tending to `z₀` to its static value, uniformly in `s`. -/
theorem exists_time_dist_le {Z F : Type*} [MetricSpace Z] [NormedAddCommGroup F] {K : Set Z}
    (hK : IsCompact K) {f : ℝ × ℝ → Z → F}
    (hf : ContinuousOn (fun q : (ℝ × ℝ) × Z => f q.1 q.2) (strip ×ˢ K)) {σ R' : ℝ} {z₀ : Z}
    (hz₀ : z₀ ∈ K) (hstat : ∀ x ∈ strip, R ≤ σ * x.2 → ∀ z ∈ K, f x z = f (x.1, R') z)
    {w : ℝ × ℝ → Z} (hw : ∀ x ∈ strip, w x ∈ K)
    (hlim : ∀ δ > 0, ∃ T, ∀ x ∈ strip, T ≤ σ * x.2 → dist (w x) z₀ ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ x ∈ strip, T ≤ σ * x.2 → ‖f x (w x) - f (x.1, R') z₀‖ ≤ ε := by
  have hc : ContinuousOn (fun q : ℝ × Z => f (q.1, R') q.2) (Icc (0 : ℝ) 1 ×ˢ K) :=
    hf.comp (f := fun q : ℝ × Z => ((q.1, R'), q.2)) (by fun_prop)
      fun q hq => ⟨⟨hq.1, trivial⟩, hq.2⟩
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨T, hT⟩ := hlim (δ / 2) (half_pos hδ)
  refine ⟨max R T, fun x hx hxT => ?_⟩
  rw [hstat x hx ((le_max_left _ _).trans hxT) _ (hw x hx), ← dist_eq_norm]
  refine (hu (x.1, w x) ⟨hx.1, hw x hx⟩ (x.1, z₀) ⟨hx.1, hz₀⟩ ?_).le
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  exact ⟨hδ, (hT x hx ((le_max_right _ _).trans hxT)).trans_lt (half_lt_self hδ)⟩

/-- A family on the strip, static beyond `R` on a set `O` and continuous there, is bounded on
the strip times a compact subset of `O`. -/
theorem exists_bound_of_static_family {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    {K O : Set Z} (hK : IsCompact K) (hKO : K ⊆ O) {f : ℝ × ℝ → Z → F}
    (hf : ContinuousOn (fun q : (ℝ × ℝ) × Z => f q.1 q.2) (strip ×ˢ O))
    (hst : ∀ {σ R' : ℝ}, (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R) → ∀ x ∈ strip, R ≤ σ * x.2 →
      ∀ q ∈ O, f x q = f (x.1, R') q) :
    ∃ C, ∀ x ∈ strip, ∀ q ∈ K, ‖f x q‖ ≤ C :=
  exists_bound_of_static hK (hf.mono (prod_mono subset_rfl hKO))
    (fun s hs t ht q hq => hst (Or.inl ⟨rfl, rfl⟩) (s, t) ⟨hs, trivial⟩ (by simpa using ht) q
      (hKO hq))
    (fun s hs t ht q hq => hst (Or.inr ⟨rfl, rfl⟩) (s, t) ⟨hs, trivial⟩
      (by simp only [neg_mul, one_mul]; linarith) q (hKO hq))

/-- **The coefficients of the linearised equation.** They are continuous and bounded on the
closed strip and tend, uniformly in `s`, to those of the static equation at the zero section. -/
theorem IsSmoothStripCoeff.linCoeff_props (h : IsSmoothStripCoeff U ρ R a b) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) {ζ : ℝ × ℝ → Fin d → ℂ}
    (hζc : ContinuousOn ζ strip) (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε) :
    ContinuousOn (linLead a z) strip ∧ ContinuousOn (linZero a b z ζ) strip ∧
      (∃ C, ∀ x ∈ strip, ‖linLead a z x‖ ≤ C ∧ ‖linZero a b z ζ x‖ ≤ C) ∧
      ∀ σ R', (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R) → ∀ ε > (0 : ℝ),
        ∃ T, ∀ x ∈ strip, T ≤ σ * x.2 →
          ‖linLead a z x - a (x.1, R') (z.1, 0)‖ ≤ ε ∧
          ‖linZero a b z ζ x - (fderiv ℝ (b (x.1, R')) (z.1, 0)).comp
            (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))‖ ≤ ε := by
  obtain ⟨hc, r, hrρ, hr⟩ := hz
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  set O : Set (P × (Fin d → ℂ)) := U ×ˢ ball 0 ρ with hO
  have hOo : IsOpen O := h.isOpen.prod isOpen_ball
  set K : Set (P × (Fin d → ℂ)) := {z.1} ×ˢ closedBall 0 r with hK
  have hKc : IsCompact K := isCompact_singleton.prod (isCompact_closedBall 0 r)
  have hKO : K ⊆ O := prod_mono (singleton_subset_iff.2 hc) (closedBall_subset_ball hrρ)
  have hwK : ∀ x ∈ strip, (z.1, CR.rep z.2 x) ∈ K := fun x _ =>
    ⟨rfl, mem_closedBall_zero_iff.2 (hr x)⟩
  have hz₀ : (z.1, (0 : Fin d → ℂ)) ∈ K := ⟨rfl, mem_closedBall_self hr0⟩
  obtain ⟨hDa, -⟩ := continuousOn_fibreDeriv uniqueDiffOn_strip hOo h.contDiffOn_lead
  obtain ⟨hDb, -⟩ := continuousOn_fibreDeriv uniqueDiffOn_strip hOo h.contDiffOn_zero
  -- beyond `R` the derivatives in the fibre are static as well
  have hstat : ∀ {σ R' : ℝ}, (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R) → ∀ x ∈ strip, R ≤ σ * x.2 →
      ∀ q ∈ O, a x q = a (x.1, R') q ∧ fderiv ℝ (a x) q = fderiv ℝ (a (x.1, R')) q ∧
        fderiv ℝ (b x) q = fderiv ℝ (b (x.1, R')) q := by
    intro σ R' hσ x hx hxR
    have hs : ∀ q ∈ O, a x q = a (x.1, R') q ∧ b x q = b (x.1, R') q := by
      intro q hq
      rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.static_pos x.1 hx.1 x.2 (by linarith) q hq
      · exact h.static_neg x.1 hx.1 x.2 (by linarith) q hq
    exact fun q hq => ⟨(hs q hq).1,
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hOo.mem_nhds hq) fun y hy => (hs y hy).1),
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hOo.mem_nhds hq) fun y hy => (hs y hy).2)⟩
  have hw : ContinuousOn (fun x => (x, ((z.1, CR.rep z.2 x) : P × (Fin d → ℂ)))) strip :=
    continuousOn_id.prodMk (continuousOn_const.prodMk (CR.continuousOn_rep _))
  have hwmaps : MapsTo (fun x => (x, ((z.1, CR.rep z.2 x) : P × (Fin d → ℂ)))) strip
      (strip ×ˢ O) := fun x hx => ⟨hx, hKO (hwK x hx)⟩
  have hAc : ContinuousOn (linZero a b z ζ) strip :=
    (((((ContinuousLinearMap.apply ℝ (Fin d → ℂ)).continuous.comp_continuousOn hζc).clm_comp
      (hDa.comp hw hwmaps)).add (hDb.comp hw hwmaps)).clm_comp continuousOn_const)
  have hJc : ContinuousOn (linLead a z) strip := h.contDiffOn_lead.continuousOn.comp hw hwmaps
  -- bounds of the static families
  obtain ⟨Ca, hCa⟩ := exists_bound_of_static_family hKc hKO h.contDiffOn_lead.continuousOn
    fun hσ x hx hR q hq => (hstat hσ x hx hR q hq).1
  obtain ⟨CDa, hCDa⟩ := exists_bound_of_static_family (f := fun x q => fderiv ℝ (a x) q) hKc hKO
    hDa fun hσ x hx hR q hq => (hstat hσ x hx hR q hq).2.1
  obtain ⟨CDb, hCDb⟩ := exists_bound_of_static_family (f := fun x q => fderiv ℝ (b x) q) hKc hKO
    hDb fun hσ x hx hR q hq => (hstat hσ x hx hR q hq).2.2
  obtain ⟨T₁, hT₁⟩ := hζ0 1 one_pos
  obtain ⟨Cζ, hCζ⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -|T₁|) (b := |T₁|))).exists_bound_of_continuousOn
      (hζc.mono fun x hx => ⟨hx.1, trivial⟩)
  have hζb : ∀ x ∈ strip, ‖ζ x‖ ≤ max Cζ 1 := fun x hx => by
    rcases le_or_gt T₁ |x.2| with ht | ht
    · exact (hT₁ x hx ht).trans (le_max_right _ _)
    · exact (hCζ x ⟨hx.1, abs_le.1 (ht.le.trans (le_abs_self _))⟩).trans (le_max_left _ _)
  have hinr : ∀ L : P × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ‖L.comp (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))‖ ≤ ‖L‖ := fun L =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
      (L.le_opNorm (0, v)).trans (le_of_eq (by simp [Prod.norm_def]))
  have hpair : ∀ (D : P × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ),
      ‖(ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).comp D‖ ≤ ‖D‖ * ‖v‖ := fun D v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => by
      refine ((D q).le_opNorm v).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (D.le_opNorm q) (norm_nonneg _)
  refine ⟨hJc, hAc, ⟨max Ca (CDa * max Cζ 1 + CDb), fun x hx =>
    ⟨(hCa x hx _ (hwK x hx)).trans (le_max_left _ _), ?_⟩⟩, fun σ R' hσ ε hε => ?_⟩
  · refine (hinr _).trans ((norm_add_le _ _).trans ?_)
    refine le_trans (add_le_add ((hpair _ _).trans ?_) (hCDb x hx _ (hwK x hx)))
      (le_max_right _ _)
    exact mul_le_mul (hCDa x hx _ (hwK x hx)) (hζb x hx) (norm_nonneg _)
      (le_trans (ContinuousLinearMap.opNorm_nonneg _) (hCDa x hx _ (hwK x hx)))
  · have habs : ∀ x : ℝ × ℝ, σ * x.2 ≤ |x.2| := fun x => by
      rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simpa using le_abs_self x.2
      · simpa using neg_le_abs x.2
    have hlim : ∀ δ > 0, ∃ T, ∀ x ∈ strip, T ≤ σ * x.2 →
        dist ((z.1, CR.rep z.2 x) : P × (Fin d → ℂ)) (z.1, 0) ≤ δ := fun δ hδ => by
      obtain ⟨T, hT⟩ := exists_norm_rep_le_of_large hp hp' z.2 hδ
      refine ⟨T, fun x hx hxT => ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      exact max_le hδ.le (hT x hx (hxT.trans (habs x)))
    obtain ⟨T₂, hT₂⟩ := exists_time_dist_le hKc
      (h.contDiffOn_lead.continuousOn.mono (prod_mono subset_rfl hKO)) hz₀
      (fun x hx hR q hq => (hstat hσ x hx hR q (hKO hq)).1) hwK hlim hε
    obtain ⟨T₃, hT₃⟩ := exists_time_dist_le (f := fun x q => fderiv ℝ (b x) q) hKc
      (hDb.mono (prod_mono subset_rfl hKO)) hz₀
      (fun x hx hR q hq => (hstat hσ x hx hR q (hKO hq)).2.2) hwK hlim (half_pos hε)
    obtain ⟨T₄, hT₄⟩ := hζ0 (ε / 2 / (|CDa| + 1)) (by positivity)
    refine ⟨max T₂ (max T₃ T₄), fun x hx hxT => ⟨hT₂ x hx ((le_max_left _ _).trans hxT), ?_⟩⟩
    rw [linZero, ← ContinuousLinearMap.sub_comp, add_sub_assoc]
    refine (hinr _).trans ((norm_add_le _ _).trans ?_)
    refine (add_le_add ?_ (hT₃ x hx (((le_max_left _ _).trans (le_max_right _ _)).trans hxT))).trans
      (add_halves ε).le
    refine (hpair _ _).trans ?_
    calc ‖fderiv ℝ (a x) (z.1, CR.rep z.2 x)‖ * ‖ζ x‖
        ≤ (|CDa| + 1) * (ε / 2 / (|CDa| + 1)) :=
          mul_le_mul ((hCDa x hx _ (hwK x hx)).trans (by linarith [le_abs_self CDa]))
            (hT₄ x hx ((((le_max_right _ _).trans (le_max_right _ _)).trans hxT).trans (habs x)))
            (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp

/-- The coefficients of an elliptic equation. -/
theorem linCoeff_props (h : IsStripCoeff U ρ R a b) (hp : 2 < p) (hp' : p ≠ ⊤)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) {ζ : ℝ × ℝ → Fin d → ℂ}
    (hζc : ContinuousOn ζ strip) (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε) :
    ContinuousOn (linLead a z) strip ∧ ContinuousOn (linZero a b z ζ) strip ∧
      (∃ C, ∀ x ∈ strip, ‖linLead a z x‖ ≤ C ∧ ‖linZero a b z ζ x‖ ≤ C) ∧
      ∀ σ R', (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R) → ∀ ε > (0 : ℝ),
        ∃ T, ∀ x ∈ strip, T ≤ σ * x.2 →
          ‖linLead a z x - a (x.1, R') (z.1, 0)‖ ≤ ε ∧
          ‖linZero a b z ζ x - (fderiv ℝ (b (x.1, R')) (z.1, 0)).comp
            (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))‖ ≤ ε :=
  h.toIsSmoothStripCoeff.linCoeff_props hp hp' hz hζc hζ0

/-- The stored `∂ξ/∂t` of a section with a representative of class `C¹` up to the edges is the
classical derivative. -/
theorem jet_snd_snd_ae_eq {ξ : StripSections d p} (hu : ContDiffOn ℝ 1 (CR.rep ξ) strip) :
    (fun x => (CR.jet ξ x).2.2) =ᵐ[volume.restrict strip]
      fun x => fderivWithin ℝ (CR.rep ξ) strip x (0, 1) := by
  have hc : ContinuousOn (fun x => fderivWithin ℝ (CR.rep ξ) strip x (0, 1)) strip :=
    (hu.continuousOn_fderivWithin uniqueDiffOn_strip le_rfl).clm_apply continuousOn_const
  have hj : MemLp (fun x => (CR.jet ξ x).2.2) p (volume.restrict strip) :=
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp'
        (Lp.memLp (CR.jet ξ))
  have hweak : HasWeakPartial strip (0, 1) (CR.rep ξ) fun x => (CR.jet ξ x).2.2 :=
    ξ.2.1.2.congr (CR.rep_ae_eq ξ) (EventuallyEq.refl _ _)
  have hclass := hasWeakPartial_classical hu (0, 1)
  have hwin : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (interior (Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n))),
      (CR.jet ξ x).2.2 = fderivWithin ℝ (CR.rep ξ) strip x (0, 1) := by
    intro n
    have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n) ⊆ strip := fun x hx => ⟨hx.1, trivial⟩
    have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n) := isCompact_Icc.prod isCompact_Icc
    have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict
        (Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n)) :=
      isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hc.mono hsub)
    exact (hweak.mono hsub).ae_eq (hclass.mono hsub)
      (hj.mono_measure (Measure.restrict_mono hsub le_rfl))
      (MemLp.of_bound ((hc.mono hsub).aestronglyMeasurable hKc.measurableSet) C
        ((ae_restrict_mem hKc.measurableSet).mono hC))
  have hcover : interior strip ⊆ ⋃ n : ℕ, interior (Icc (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n) := by
    intro x hx
    rw [strip, interior_prod_eq, interior_univ] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x.2|
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [interior_prod_eq, interior_Icc (a := -(n : ℝ))]
    exact ⟨hx.1, abs_lt.1 hn⟩
  rw [← restrict_interior_strip]
  exact ae_restrict_of_ae_restrict_of_subset hcover ((ae_restrict_iUnion_iff _ _).2 hwin)

/-- **The linearised equation is the operator `∂_s + J ∂_t + A`.** -/
theorem IsSmoothStripCoeff.fderiv_stripMap_comp_inr {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}
    (h : IsSmoothStripCoeff U ρ R a b) (hp : 2 < p) (hp' : p ≠ ⊤)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) {ζ : ℝ × ℝ → Fin d → ℂ}
    (hζc : ContinuousOn ζ strip) (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε)
    (hζ : (fun x => (CR.jet z.2 x).2.2) =ᵐ[volume.restrict strip] ζ) :
    (fderiv ℝ (stripMap a b) z).comp (ContinuousLinearMap.inr ℝ P (StripSections d p)) =
      linOperator (linLead a z) (linZero a b z ζ) := by
  obtain ⟨hJc, hAc, hb, -⟩ := h.linCoeff_props hp hp' hz hζc hζ0
  obtain ⟨hc, r, hrρ, hr⟩ := hz
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  filter_upwards [h.fderiv_stripMap_ae hp hp' ⟨hc, r, hrρ, hr⟩ (0, η),
      linOperator_ae_eq hJc hAc hb η, hζ, CR.rep_ae_eq z.2,
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ :
      MeasurableSet strip)] with x h₁ h₂ h₃ h₄ hx
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  set q : P × (Fin d → ℂ) := (z.1, CR.rep z.2 x)
  have hq : q ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨hc, mem_ball_zero_iff.2 ((hr x).trans_lt hrρ)⟩
  have hq' : ((z.1, (CR.jet z.2 x).1) : P × (Fin d → ℂ)) = q := by rw [h₄]
  set π : P × Jet d →L[ℝ] P × (Fin d → ℂ) := (ContinuousLinearMap.fst ℝ P (Jet d)).prod
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
      (ContinuousLinearMap.snd ℝ P (Jet d)))
  set S : P × Jet d →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
        (ContinuousLinearMap.snd ℝ P (Jet d)))
  set T : P × Jet d →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
        (ContinuousLinearMap.snd ℝ P (Jet d)))
  have hDa := ((continuousOn_fibreDeriv uniqueDiffOn_strip (h.isOpen.prod isOpen_ball)
    h.contDiffOn_lead).2 (x, q) ⟨hx, hq⟩).hasFDerivAt
  have hDb := ((continuousOn_fibreDeriv uniqueDiffOn_strip (h.isOpen.prod isOpen_ball)
    h.contDiffOn_zero).2 (x, q) ⟨hx, hq⟩).hasFDerivAt
  have hπ : π (z.1, CR.jet z.2 x) = q := hq'
  replace hDa : HasFDerivAt (a x) (fderiv ℝ (a x) q) (π (z.1, CR.jet z.2 x)) := by
    rw [hπ]; exact hDa
  replace hDb : HasFDerivAt (b x) (fderiv ℝ (b x) q) (π (z.1, CR.jet z.2 x)) := by
    rw [hπ]; exact hDb
  have hder : HasFDerivAt (fun w : P × Jet d => S w + a x (π w) (T w) + b x (π w))
      (S + ((a x q).comp T + ((fderiv ℝ (a x) q).comp π).flip (T (z.1, CR.jet z.2 x))) +
        (fderiv ℝ (b x) q).comp π) (z.1, CR.jet z.2 x) :=
    (S.hasFDerivAt.add (((hDa.comp (z.1, CR.jet z.2 x) π.hasFDerivAt).clm_apply
      T.hasFDerivAt).congr_fderiv (by simp [hπ]))).add
      (hDb.comp (z.1, CR.jet z.2 x) π.hasFDerivAt)
  rw [show fderiv ℝ (jetExpr a b x) (z.1, CR.jet z.2 x) = _ from hder.fderiv, linZero_apply,
    ← h₃]
  simp only [linLead, π, S, T, q, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.add_apply]
  abel

/-- The linearised operator of an elliptic equation. -/
theorem fderiv_stripMap_comp_inr {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}
    (h : IsStripCoeff U ρ R a b) (hp : 2 < p) (hp' : p ≠ ⊤)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) {ζ : ℝ × ℝ → Fin d → ℂ}
    (hζc : ContinuousOn ζ strip) (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε)
    (hζ : (fun x => (CR.jet z.2 x).2.2) =ᵐ[volume.restrict strip] ζ) :
    (fderiv ℝ (stripMap a b) z).comp (ContinuousLinearMap.inr ℝ P (StripSections d p)) =
      linOperator (linLead a z) (linZero a b z ζ) :=
  h.toIsSmoothStripCoeff.fderiv_stripMap_comp_inr hp hp' hz hζc hζ0 hζ

end FloerAnalysis.TR
