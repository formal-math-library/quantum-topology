/-
The equation of a strip depends continuously on its coefficients.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay

/-!
# The strip equation in its coefficients

If two pairs of smooth coefficients are within `ε`, with their derivatives in the parameter and
the value, on the values of a section and have the same term of order zero beyond a time `R`,
their equations and the derivatives of these at the section are within a multiple of `ε`.  So a
family of equations is uniformly continuous in the coefficients on bounded sets of sections.

## Main results

* `FloerAnalysis.TR.norm_le_of_ae_le_box`: a bound of an element of `L^p` with a box.
* `FloerAnalysis.TR.exists_norm_stripMap_sub_le`: the equation and its derivative.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {α F G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An element of `L^p` bounded by multiples of the lengths of two others and of the indicator of
a set of finite measure. -/
theorem norm_le_of_ae_le_box (hp : p ≠ ⊤) (f : Lp F p μ) (g h : Lp G p μ) {S : Set α}
    (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ A * ‖g x‖ + B * ‖h x‖ + C * S.indicator 1 x) :
    ‖f‖ ≤ A * ‖g‖ + B * ‖h‖ + C * μ.real S ^ (1 / p.toReal) := by
  have hn : ∀ g : Lp G p μ, ‖((Lp.memLp g).norm).toLp (fun x => ‖g x‖)‖ = ‖g‖ := fun g => by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  set g' := ((Lp.memLp g).norm).toLp (fun x => ‖g x‖)
  set h' := ((Lp.memLp h).norm).toLp (fun x => ‖h x‖)
  set e := indicatorConstLp p hS hμS (1 : ℝ)
  have hkey : ‖f‖ ≤ ‖A • g' + B • h' + C • e‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hle, Lp.coeFn_add (A • g' + B • h') (C • e), Lp.coeFn_add (A • g') (B • h'),
      Lp.coeFn_smul A g', Lp.coeFn_smul B h', Lp.coeFn_smul C e, ((Lp.memLp g).norm).coeFn_toLp,
      ((Lp.memLp h).norm).coeFn_toLp, indicatorConstLp_coeFn (p := p) (hs := hS) (hμs := hμS)
        (c := (1 : ℝ))] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine h1.trans ((le_abs_self _).trans_eq ?_)
    rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, h6, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, h7, h8, h9, Real.norm_eq_abs]
    rfl
  have he : ‖e‖ = μ.real S ^ (1 / p.toReal) := by
    rw [norm_indicatorConstLp (zero_lt_one.trans_le Fact.out).ne' hp, norm_one, one_mul]
  refine hkey.trans ((norm_add_le _ _).trans ?_)
  rw [← he, ← hn g, ← hn h]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_ <;>
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg] <;> assumption

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of the expression at a jet at which the coefficients are differentiable. -/
theorem fderiv_jetExpr_apply {a : LeadCoeff d P} {b : ZeroCoeff d P} {x : ℝ × ℝ} {c : P}
    {q : Jet d} (ha : DifferentiableAt ℝ (a x) (c, q.1)) (hb : DifferentiableAt ℝ (b x) (c, q.1))
    (e : P) (η : Jet d) :
    fderiv ℝ (jetExpr a b x) (c, q) (e, η) =
      η.2.1 + (a x (c, q.1) η.2.2 + fderiv ℝ (a x) (c, q.1) (e, η.1) q.2.2) +
        fderiv ℝ (b x) (c, q.1) (e, η.1) := by
  set L : P × Jet d →L[ℝ] P × (Fin d → ℂ) := (ContinuousLinearMap.fst ℝ P (Jet d)).prod
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
      (ContinuousLinearMap.snd ℝ P (Jet d)))
  have hs := ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
      (ContinuousLinearMap.snd ℝ P (Jet d)))).hasFDerivAt (x := (c, q))
  have ht := ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
      (ContinuousLinearMap.snd ℝ P (Jet d)))).hasFDerivAt (x := (c, q))
  have hA := ha.hasFDerivAt.comp (f := fun y => L y) (c, q) L.hasFDerivAt
  have hB := hb.hasFDerivAt.comp (f := fun y => L y) (c, q) L.hasFDerivAt
  exact (congrArg (fun T : P × Jet d →L[ℝ] _ => T (e, η))
    ((hs.add (hA.clm_apply ht)).add hB).fderiv).trans (by simp [L])

/-- The derivatives of two expressions at a jet differ by the differences of the coefficients. -/
theorem norm_fderiv_jetExpr_sub_le {a a' : LeadCoeff d P} {b b' : ZeroCoeff d P} {x : ℝ × ℝ}
    {y : P × Jet d} (ha : DifferentiableAt ℝ (a x) (y.1, y.2.1))
    (ha' : DifferentiableAt ℝ (a' x) (y.1, y.2.1)) (hb : DifferentiableAt ℝ (b x) (y.1, y.2.1))
    (hb' : DifferentiableAt ℝ (b' x) (y.1, y.2.1)) {ε δ : ℝ} (hε : 0 ≤ ε)
    (h1 : ‖a' x (y.1, y.2.1) - a x (y.1, y.2.1)‖ ≤ ε)
    (h2 : ‖fderiv ℝ (a' x) (y.1, y.2.1) - fderiv ℝ (a x) (y.1, y.2.1)‖ ≤ ε)
    (h3 : ‖fderiv ℝ (b' x) (y.1, y.2.1) - fderiv ℝ (b x) (y.1, y.2.1)‖ ≤ δ)
    {w : P × Jet d} {Γ : ℝ} (hw : ‖(w.1, w.2.1)‖ ≤ Γ) :
    ‖fderiv ℝ (jetExpr a' b' x) y w - fderiv ℝ (jetExpr a b x) y w‖ ≤
      ε * ‖w.2‖ + ε * Γ * ‖y.2‖ + δ * Γ := by
  obtain ⟨c, q⟩ := y
  obtain ⟨e, η⟩ := w
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hw
  rw [fderiv_jetExpr_apply ha' hb', fderiv_jetExpr_apply ha hb]
  calc _ = ‖(a' x (c, q.1) - a x (c, q.1)) η.2.2 +
        (fderiv ℝ (a' x) (c, q.1) - fderiv ℝ (a x) (c, q.1)) (e, η.1) q.2.2 +
          (fderiv ℝ (b' x) (c, q.1) - fderiv ℝ (b x) (c, q.1)) (e, η.1)‖ := by
        congr 1
        simp only [sub_apply]
        abel
    _ ≤ _ := by
      refine (norm_add₃_le ..).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans
          (mul_le_mul_of_nonneg_left ((norm_snd_le η.2).trans (norm_snd_le η)) hε)
      · refine (ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.le_of_opNorm_le _ h2
          _).trans (mul_le_mul_of_nonneg_left hw hε)) _).trans ?_
        exact mul_le_mul_of_nonneg_left ((norm_snd_le q.2).trans (norm_snd_le q))
          (mul_nonneg hε hΓ)
      · exact (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans
          (mul_le_mul_of_nonneg_left hw ((norm_nonneg _).trans h3))

/-- A slice of a map that is smooth up to the edges is differentiable. -/
theorem differentiableAt_slice {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → X → E} {O : Set X} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × X => f q.1 q.2) (strip ×ˢ O)) {x : ℝ × ℝ}
    (hx : x ∈ strip) {y : X} (hy : y ∈ O) : DifferentiableAt ℝ (f x) y :=
  ((hf.comp ((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn
    fun _ hy => ⟨hx, hy⟩).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)

/-- A number that bounds a difference and vanishes off a set is a bound by the indicator. -/
theorem le_mul_indicator {X : Type*} {S : Set X} {x : X} {t ε : ℝ} (h : t ≤ ε)
    (h' : x ∉ S → t = 0) : t ≤ ε * S.indicator (1 : X → ℝ) x := by
  by_cases hx : x ∈ S
  · rwa [indicator_of_mem hx, Pi.one_apply, mul_one]
  · rw [h' hx, indicator_of_notMem hx, mul_zero]

variable [FiniteDimensional ℝ P] {U : Set P} {ρ R R₁ R₂ : ℝ} {a a' : LeadCoeff d P}
  {b b' : ZeroCoeff d P} {z : P × StripSections d p} {r ε : ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The box beyond which two terms of order zero agree. -/
private theorem box_facts (hR : ∀ x ∈ strip, R ≤ |x.2| → ∀ y ∈ U ×ˢ ball 0 ρ, b' x y = b x y) :
    MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) ∧
      ((volume : Measure (ℝ × ℝ)).restrict strip) (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) ≠ ⊤ ∧
      ∀ x ∈ strip, x ∉ Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R| → ∀ y ∈ U ×ˢ ball 0 ρ, b' x y = b x y :=
  ⟨measurableSet_Icc.prod measurableSet_Icc, ((Measure.restrict_apply_le _ _).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne, fun x hx hxS => hR x hx <| by
      by_contra! hlt
      exact hxS ⟨hx.1, abs_le.1 (hlt.le.trans (le_abs_self R))⟩⟩

/-- The values of two equations. -/
private theorem norm_stripMap_sub_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsSmoothStripCoeff U ρ R₁ a b) (h' : IsSmoothStripCoeff U ρ R₂ a' b')
    (hR : ∀ x ∈ strip, R ≤ |x.2| → ∀ y ∈ U ×ˢ ball 0 ρ, b' x y = b x y)
    (hz : z.1 ∈ U) (hr : r < ρ) (hrep : ∀ x, ‖CR.rep z.2 x‖ ≤ r) (hε : 0 ≤ ε)
    (ha : ∀ x ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ‖a' x (z.1, v) - a x (z.1, v)‖ ≤ ε)
    (hb : ∀ x ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ‖b' x (z.1, v) - b x (z.1, v)‖ ≤ ε) :
    ‖stripMap a' b' z - stripMap a b z‖ ≤ ε * ‖z.2‖ +
      ε * ((volume : Measure (ℝ × ℝ)).restrict strip).real
        (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) ^ (1 / p.toReal) := by
  obtain ⟨hSm, hSμ, hout⟩ := box_facts hR
  have hdom : z ∈ stripDomain U ρ := ⟨hz, r, hr, hrep⟩
  refine (norm_le_of_ae_le_box hp' (stripMap a' b' z - stripMap a b z)
    (CR.jet z.2 : Lp (Jet d) p ((volume : Measure (ℝ × ℝ)).restrict strip))
    (CR.jet z.2 : Lp (Jet d) p ((volume : Measure (ℝ × ℝ)).restrict strip)) hSm hSμ
    (A := ε) (B := 0) (C := ε) hε le_rfl hε ?_).trans_eq (by rw [zero_mul, add_zero]; rfl)
  filter_upwards [Lp.coeFn_sub (stripMap a' b' z) (stripMap a b z),
    h'.stripMap_ae hp hp' hdom, h.stripMap_ae hp hp' hdom, CR.rep_ae_eq z.2,
    ae_restrict_mem CR.measurableSet_strip] with x h1 h2 h3 h4 hxs
  have hv : ‖(CR.jet z.2 x).1‖ ≤ r := h4 ▸ hrep x
  rw [h1, Pi.sub_apply, h2, h3, zero_mul, add_zero]
  set q := CR.jet z.2 x
  calc ‖jetExpr a' b' x (z.1, q) - jetExpr a b x (z.1, q)‖
      = ‖(a' x (z.1, q.1) - a x (z.1, q.1)) q.2.2 + (b' x (z.1, q.1) - b x (z.1, q.1))‖ := by
        congr 1
        simp only [jetExpr, sub_apply]
        abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_of_opNorm_le _ (ha x hxs _ hv) _).trans
          (mul_le_mul_of_nonneg_left ((norm_snd_le q.2).trans (norm_snd_le q)) hε))
        (le_mul_indicator (hb x hxs _ hv) fun hx => by
          rw [hout x hxs hx _ ⟨hz, mem_ball_zero_iff.2 (hv.trans_lt hr)⟩, sub_self, norm_zero]))

/-- The derivatives of two equations on a vector. -/
private theorem norm_fderiv_stripMap_sub_apply_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsSmoothStripCoeff U ρ R₁ a b) (h' : IsSmoothStripCoeff U ρ R₂ a' b')
    (hR : ∀ x ∈ strip, R ≤ |x.2| → ∀ y ∈ U ×ˢ ball 0 ρ, b' x y = b x y)
    (hz : z.1 ∈ U) (hr : r < ρ) (hrep : ∀ x, ‖CR.rep z.2 x‖ ≤ r) (hε : 0 ≤ ε)
    (ha : ∀ x ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ‖a' x (z.1, v) - a x (z.1, v)‖ ≤ ε)
    (hda : ∀ x ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      ‖fderiv ℝ (a' x) (z.1, v) - fderiv ℝ (a x) (z.1, v)‖ ≤ ε)
    (hdb : ∀ x ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      ‖fderiv ℝ (b' x) (z.1, v) - fderiv ℝ (b x) (z.1, v)‖ ≤ ε)
    (w : P × StripSections d p) {Γ : ℝ}
    (hw : ∀ x ∈ strip, ‖(w.1, CR.rep w.2 x)‖ ≤ Γ) :
    ‖fderiv ℝ (stripMap a' b') z w - fderiv ℝ (stripMap a b) z w‖ ≤ ε * ‖w.2‖ + ε * Γ * ‖z.2‖ +
      ε * Γ * ((volume : Measure (ℝ × ℝ)).restrict strip).real
        (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) ^ (1 / p.toReal) := by
  obtain ⟨hSm, hSμ, hout⟩ := box_facts hR
  have hdom : z ∈ stripDomain U ρ := ⟨hz, r, hr, hrep⟩
  have hU : IsOpen (U ×ˢ ball (0 : Fin d → ℂ) ρ) := h.isOpen.prod isOpen_ball
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (hw (0, 0) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩)
  refine norm_le_of_ae_le_box hp' (fderiv ℝ (stripMap a' b') z w - fderiv ℝ (stripMap a b) z w)
    (CR.jet w.2 : Lp (Jet d) p ((volume : Measure (ℝ × ℝ)).restrict strip))
    (CR.jet z.2 : Lp (Jet d) p ((volume : Measure (ℝ × ℝ)).restrict strip)) hSm hSμ
    (A := ε) (B := ε * Γ) (C := ε * Γ) hε (mul_nonneg hε hΓ) (mul_nonneg hε hΓ) ?_
  filter_upwards [Lp.coeFn_sub (fderiv ℝ (stripMap a' b') z w) (fderiv ℝ (stripMap a b) z w),
    h'.fderiv_stripMap_ae hp hp' hdom w, h.fderiv_stripMap_ae hp hp' hdom w, CR.rep_ae_eq z.2,
    CR.rep_ae_eq w.2, ae_restrict_mem CR.measurableSet_strip] with x h1 h2 h3 h4 h5 hxs
  have hv : ‖(CR.jet z.2 x).1‖ ≤ r := h4 ▸ hrep x
  have hy : (z.1, (CR.jet z.2 x).1) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨hz, mem_ball_zero_iff.2 (hv.trans_lt hr)⟩
  rw [h1, Pi.sub_apply, h2, h3]
  refine (norm_fderiv_jetExpr_sub_le (y := (z.1, CR.jet z.2 x)) (w := (w.1, CR.jet w.2 x))
    (differentiableAt_slice hU h.contDiffOn_lead hxs hy)
    (differentiableAt_slice hU h'.contDiffOn_lead hxs hy)
    (differentiableAt_slice hU h.contDiffOn_zero hxs hy)
    (differentiableAt_slice hU h'.contDiffOn_zero hxs hy) hε (ha x hxs _ hv) (hda x hxs _ hv)
    (le_mul_indicator (S := Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) (hdb x hxs _ hv) fun hx => ?_)
    (by show ‖(w.1, (CR.jet w.2 x).1)‖ ≤ Γ; rw [h5]; exact hw x hxs)).trans_eq
      (congrArg₂ (· + ·) rfl (mul_right_comm _ _ _))
  have he : b' x =ᶠ[𝓝 (z.1, (CR.jet z.2 x).1)] b x :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun y hy => hout x hxs hx y hy
  rw [he.fderiv_eq, sub_self, norm_zero]

/-- **The equation in its coefficients.** -/
theorem exists_norm_stripMap_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ {U : Set P} {ρ R₁ R₂ : ℝ} {a a' : LeadCoeff d P} {b b' : ZeroCoeff d P},
      IsSmoothStripCoeff U ρ R₁ a b → IsSmoothStripCoeff U ρ R₂ a' b' →
      (∀ x ∈ strip, R ≤ |x.2| → ∀ y ∈ U ×ˢ ball 0 ρ, b' x y = b x y) →
      ∀ (z : P × StripSections d p) (r : ℝ), z.1 ∈ U → r < ρ → (∀ x, ‖CR.rep z.2 x‖ ≤ r) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ x ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
        ‖a' x (z.1, v) - a x (z.1, v)‖ ≤ ε ∧ ‖b' x (z.1, v) - b x (z.1, v)‖ ≤ ε ∧
        ‖fderiv ℝ (a' x) (z.1, v) - fderiv ℝ (a x) (z.1, v)‖ ≤ ε ∧
        ‖fderiv ℝ (b' x) (z.1, v) - fderiv ℝ (b x) (z.1, v)‖ ≤ ε) →
      ‖stripMap a' b' z - stripMap a b z‖ ≤ K * ε * (1 + ‖z.2‖) ∧
        ‖fderiv ℝ (stripMap a' b') z - fderiv ℝ (stripMap a b) z‖ ≤ K * ε * (1 + ‖z.2‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_rep_le (d := d) (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp hp'
  set m := ((volume : Measure (ℝ × ℝ)).restrict strip).real
    (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) ^ (1 / p.toReal)
  have hm : 0 ≤ m := Real.rpow_nonneg measureReal_nonneg _
  refine ⟨(1 + C) * (1 + m) + 1, by positivity, fun h h' hout z r hz hr hrep ε hε hclose =>
    ⟨(norm_stripMap_sub_le hp hp' h h' hout hz hr hrep hε (fun x hx v hv => (hclose x hx v hv).1)
        fun x hx v hv => (hclose x hx v hv).2.1).trans ?_,
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩⟩
  · have hs := norm_nonneg z.2
    nlinarith [mul_nonneg hε hs, mul_nonneg hε hm, mul_nonneg (mul_nonneg hε hC0) hs,
      mul_nonneg (mul_nonneg hε hm) hs, mul_nonneg (mul_nonneg hε hC0) hm,
      mul_nonneg (mul_nonneg (mul_nonneg hε hC0) hm) hs, mul_nonneg hε hC0]
  · rw [sub_apply]
    refine (norm_fderiv_stripMap_sub_apply_le hp hp' h h' hout hz hr hrep hε
      (fun x hx v hv => (hclose x hx v hv).1) (fun x hx v hv => (hclose x hx v hv).2.2.1)
      (fun x hx v hv => (hclose x hx v hv).2.2.2) w (Γ := (1 + C) * ‖w‖) fun x hx => ?_).trans ?_
    · rw [Prod.norm_def]
      refine max_le ((norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg w) (by linarith)))
        ((hC w.2 x hx).trans ((mul_le_mul_of_nonneg_left (norm_snd_le w) hC0).trans ?_))
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
    · have hw := norm_nonneg w
      have hs := norm_nonneg z.2
      nlinarith [mul_le_mul_of_nonneg_left (norm_snd_le w) hε, mul_nonneg (mul_nonneg hε hw) hs,
        mul_nonneg (mul_nonneg hε hw) hm, mul_nonneg (mul_nonneg (mul_nonneg hε hw) hC0) hm,
        mul_nonneg (mul_nonneg (mul_nonneg hε hw) hC0) hs,
        mul_nonneg (mul_nonneg (mul_nonneg hε hw) hm) hs, mul_nonneg hε hw,
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε hw) hC0) hm) hs,
        mul_nonneg (mul_nonneg hε hw) hC0]

end FloerAnalysis.TR
