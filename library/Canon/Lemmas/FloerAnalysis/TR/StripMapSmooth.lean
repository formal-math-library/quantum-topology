/-
The equation of a strip in a chart is smooth in the parameters and the section.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.TR.Superposition

/-!
# Smoothness of the equation of a strip

For coefficients smooth up to the edges and static near the ends the map
`(c, ξ) ↦ ∂ξ/∂s + a (·, c, ξ) ∂ξ/∂t + b (·, c, ξ)` on the parameters and the sections with values
in the ball is smooth into `L^p`, `2 < p < ∞`, and its derivative is the pointwise one.  The term
of order zero is split as `b (x, c, 0) + B (x, c, v) v`: the first summand vanishes near the ends,
the second is a multiplication.

## Main results

* `FloerAnalysis.TR.stripEval`: the sections as bounded continuous maps.
* `FloerAnalysis.TR.isOpen_stripDomain`.
* `FloerAnalysis.TR.contDiffOn_stripMap`, `FloerAnalysis.TR.fderiv_stripMap_ae`: smoothness and
  derivative, and `FloerAnalysis.TR.stripMap_ae`: the value.
-/

open scoped ENNReal ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Metric HeegaardFloer Filter

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The nearest point of the strip. -/
def stripClamp (x : ℝ × ℝ) : ℝ × ℝ := (max 0 (min 1 x.1), x.2)

/-- The nearest point of the strip is continuous in the point. -/
theorem continuous_stripClamp : Continuous stripClamp :=
  (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd

/-- The nearest point lies in the strip. -/
theorem stripClamp_mem (x : ℝ × ℝ) : stripClamp x ∈ strip :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩

/-- A point of the strip is its own nearest point. -/
theorem stripClamp_of_mem {x : ℝ × ℝ} (hx : x ∈ strip) : stripClamp x = x := by
  have h : 0 ≤ x.1 ∧ x.1 ≤ 1 := hx.1
  simp [stripClamp, h.1, h.2]

/-- The strip with the preimage of the nearest point map is almost everywhere. -/
theorem ae_mem_stripSet : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ strip :=
  ae_restrict_mem (isClosed_Icc.prod isClosed_univ).measurableSet

/-- The sections as bounded continuous maps of the plane: the representative at the nearest point
of the strip. -/
def stripEval (hp : 2 < p) (hp' : p ≠ ⊤) : StripSections d p →L[ℝ] ℝ × ℝ →ᵇ (Fin d → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (repBounded hp hp' ξ).compContinuous
        ⟨fun x => (⟨stripClamp x, stripClamp_mem x⟩ : strip), continuous_stripClamp.subtype_mk _⟩
      map_add' := fun ξ η => by ext x k; simp
      map_smul' := fun c ξ => by ext x k; simp }
    ‖(repBounded hp hp' : StripSections d p →L[ℝ] strip →ᵇ (Fin d → ℂ))‖ fun ξ =>
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun _ =>
        ((repBounded hp hp' ξ).norm_coe_le_norm _).trans ((repBounded hp hp').le_opNorm ξ)

/-- The value of a section as a bounded continuous map. -/
theorem stripEval_apply (hp : 2 < p) (hp' : p ≠ ⊤) (ξ : StripSections d p) (x : ℝ × ℝ) :
    stripEval hp hp' ξ x = CR.rep ξ (stripClamp x) := rfl

/-- The bound of a section as a bounded continuous map bounds the representative. -/
theorem norm_rep_le_stripEval (hp : 2 < p) (hp' : p ≠ ⊤) (ξ : StripSections d p) (x : ℝ × ℝ) :
    ‖CR.rep ξ x‖ ≤ ‖stripEval hp hp' ξ‖ := by
  by_cases hx : x ∈ strip
  · have h := (stripEval hp hp' ξ).norm_coe_le_norm x
    rwa [stripEval_apply, stripClamp_of_mem hx] at h
  · rw [CR.rep_of_notMem ξ hx, norm_zero]
    exact norm_nonneg _

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The domain of the equation in terms of the supremum of the section. -/
theorem mem_stripDomain_iff (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ : ℝ}
    {z : P × StripSections d p} :
    z ∈ stripDomain U ρ ↔ z.1 ∈ U ∧ ‖stripEval hp hp' z.2‖ < ρ := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, norm_rep_le_stripEval hp hp' z.2⟩⟩
  rintro ⟨r, hr, hle⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
    ((norm_nonneg _).trans (hle (0, 0)))).2 fun x => hle _) hr

omit [NormedSpace ℝ P] in
/-- The domain of the equation is open. -/
theorem isOpen_stripDomain (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} (hU : IsOpen U) (ρ : ℝ) :
    IsOpen (stripDomain (d := d) (p := p) U ρ) := by
  have h : stripDomain (d := d) (p := p) U ρ =
      Prod.fst ⁻¹' U ∩ {z | ‖stripEval hp hp' z.2‖ < ρ} :=
    Set.ext fun z => mem_stripDomain_iff hp hp'
  rw [h]
  exact (hU.preimage continuous_fst).inter
    (isOpen_lt ((stripEval hp hp').continuous.comp continuous_snd).norm continuous_const)

/-- The jets of the second component, as elements of `L^p`. -/
def stripComponent (L : Jet d →L[ℝ] (Fin d → ℂ)) :
    P × StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  (L.compLpL p (volume.restrict strip)).comp
    ((stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p).subtypeL.comp
      (ContinuousLinearMap.snd ℝ P (StripSections d p)))

/-- The components of jets are pointwise. -/
theorem stripComponent_ae (L : Jet d →L[ℝ] (Fin d → ℂ)) (z : P × StripSections d p) :
    stripComponent L z =ᵐ[volume.restrict strip] fun x => L (CR.jet z.2 x) :=
  L.coeFn_compLpL (CR.jet z.2)

/-- The last two slots of a jet in reverse order: `(u, uₛ, uₜ) ↦ (uₜ, u)`. -/
def leadSlot : Jet d →L[ℝ] (Fin d → ℂ) × (Fin d → ℂ) :=
  ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).prod
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))


/-- The parameter together with the section, as bounded continuous maps. -/
def paramEval (hp : 2 < p) (hp' : p ≠ ⊤) :
    P × StripSections d p →L[ℝ] ℝ × ℝ →ᵇ P × (Fin d → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (z.1, stripEval hp hp' z.2 x))
        (continuous_const.prodMk (stripEval hp hp' z.2).continuous)
        (max ‖z.1‖ ‖stripEval hp hp' z.2‖)
        fun x => max_le_max le_rfl ((stripEval hp hp' z.2).norm_coe_le_norm x)
      map_add' := fun z w => by ext x <;> simp
      map_smul' := fun c z => by ext x <;> simp }
    (max 1 ‖(stripEval hp hp' : StripSections d p →L[ℝ] ℝ × ℝ →ᵇ (Fin d → ℂ))‖) fun z => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      refine max_le ?_ ?_
      · exact (norm_fst_le z).trans (le_mul_of_one_le_left (norm_nonneg z) (le_max_left _ _))
      · refine ((stripEval hp hp' z.2).norm_coe_le_norm x).trans ?_
        refine ((stripEval hp hp').le_opNorm z.2).trans ?_
        exact mul_le_mul (le_max_right _ _) (norm_snd_le z) (norm_nonneg _) (by positivity)

/-- The value of the parameter together with the section. -/
theorem paramEval_apply (hp : 2 < p) (hp' : p ≠ ⊤) (z : P × StripSections d p) (x : ℝ × ℝ) :
    paramEval hp hp' z x = (z.1, CR.rep z.2 (stripClamp x)) := rfl

/-- The part of the strip with times at most `T`. -/
def timeBox (T : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-T) T

/-- The part of the strip up to a time has finite measure. -/
theorem measure_timeBox_lt_top (T : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict strip (timeBox T) < ⊤ :=
  (Measure.restrict_apply_le _ _).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)

variable [FiniteDimensional ℝ P]

set_option maxSynthPendingDepth 3 in
/-- A parameter cut off at a time, together with a section, as elements of `L^p`. -/
theorem exists_paramLift (T : ℝ) :
    ∃ ℓ : P × StripSections d p →L[ℝ] Lp (P × (Fin d → ℂ)) p (volume.restrict strip),
      ∀ z, ℓ z =ᵐ[volume.restrict strip]
        fun x => ((timeBox T).indicator (fun _ => z.1) x, CR.rep z.2 x) := by
  set μ := (volume : Measure (ℝ × ℝ)).restrict strip with hμ
  have hm : MeasurableSet (timeBox T) := measurableSet_Icc.prod measurableSet_Icc
  have hf := (measure_timeBox_lt_top T).ne
  let ind : P →ₗ[ℝ] Lp P p μ :=
    { toFun := fun c => (memLp_indicator_const p hm c (Or.inr hf)).toLp _
      map_add' := fun c c' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ timeBox T <;> simp [hx])
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ timeBox T <;> simp [hx]) }
  refine ⟨((ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).compLpL p μ).comp
      (ind.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ P (StripSections d p))) +
    ((ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).compLpL p μ).comp
      (stripComponent (ContinuousLinearMap.fst ℝ _ _)), fun z => ?_⟩
  have e₁ : ind z.1 =ᵐ[μ] (timeBox T).indicator fun _ => z.1 :=
    MemLp.coeFn_toLp (memLp_indicator_const p hm z.1 (Or.inr hf))
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_fst']
  filter_upwards [Lp.coeFn_add ((ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).compLpL p μ (ind z.1))
      ((ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).compLpL p μ
        (stripComponent (ContinuousLinearMap.fst ℝ _ _) z)),
    (ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).coeFn_compLpL (ind z.1),
    (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).coeFn_compLpL
      (stripComponent (ContinuousLinearMap.fst ℝ _ _) z),
    e₁, stripComponent_ae (ContinuousLinearMap.fst ℝ _ _) z, CR.rep_ae_eq z.2]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅]
  simpa using h₆

/-- In the parameter shifted and scaled, the coefficients split into two families to which the
superposition theorems apply: one for the pair `(∂ξ/∂t, ξ)`, and one that vanishes near the
ends. -/
theorem exists_split_families {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}
    (hab : IsSmoothStripCoeff U ρ R a b) {c₀ : P} {k : ℝ}
    (hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (c₀ + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ) :
    ∃ (a₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)),
      IsSmoothFibreFamily a₁ ρ ∧ IsSmoothFibreFamily b₁ ρ ∧
      (∀ x ∈ strip, x ∉ timeBox |R| → ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0) ∧
      ∀ x ∈ strip, ∀ (w : P) (ju : Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
        jetExpr a b x (c₀ + k • w, ju) =
          ju.2.1 + a₁ x (w, ju.1) (leadSlot ju) + b₁ x (w, ju.1) := by
  have hρ := hab.radius_pos
  -- the coefficients in the shifted and scaled parameter
  set S : Set (ℝ × ℝ) := strip with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  set K : Set ((ℝ × ℝ) × (P × (Fin d → ℂ))) := S ×ˢ ball 0 ρ with hKdef
  have hKu : UniqueDiffOn ℝ K := hSu.prod isOpen_ball.uniqueDiffOn
  have hKc : Convex ℝ K := ((convex_Icc 0 1).prod convex_univ).prod (convex_ball _ _)
  set σ : (ℝ × ℝ) × (P × (Fin d → ℂ)) → (ℝ × ℝ) × P × (Fin d → ℂ) :=
    fun q => (q.1, c₀ + k • q.2.1, q.2.2) with hσ
  have hσd : ContDiff ℝ ∞ σ := by fun_prop
  have hσm : MapsTo σ K (strip ×ˢ U ×ˢ ball 0 ρ) := fun q hq => ⟨hq.1, hin _ hq.2⟩
  set A₁ : (ℝ × ℝ) × (P × (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => a q.1 (c₀ + k • q.2.1, q.2.2) with hA₁
  have hA₁d : ContDiffOn ℝ ∞ A₁ K := hab.contDiffOn_lead.comp hσd.contDiffOn hσm
  set B₁ : (ℝ × ℝ) × (P × (Fin d → ℂ)) → (Fin d → ℂ) :=
    fun q => b q.1 (c₀ + k • q.2.1, q.2.2) with hB₁
  have hB₁d : ContDiffOn ℝ ∞ B₁ K := hab.contDiffOn_zero.comp hσd.contDiffOn hσm
  set ψ : (ℝ × ℝ) × (P × (Fin d → ℂ)) → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q r =>
    (fderivWithin ℝ B₁ K (q.1, (q.2.1, r • q.2.2))).comp
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × (Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))) with hψ
  have hscale : ∀ q ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, (q.1, (q.2.1, r • q.2.2)) ∈ K := by
    intro q hq r hr
    refine ⟨hq.1, ?_⟩
    have h := hq.2
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h ⊢
    refine ⟨h.1, lt_of_le_of_lt ?_ h.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have hψd : ContDiffOn ℝ ∞ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ B₁ K) K := hB₁d.fderivWithin hKu (by simp)
    have h2 : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (P × (Fin d → ℂ))) × ℝ =>
        (q.1.1, (q.1.2.1, q.2 • q.1.2.2)) := by fun_prop
    exact (h1.comp h2.contDiffOn fun q hq => hscale q.1 hq.1 q.2 hq.2).clm_comp contDiffOn_const
  set B₂ : (ℝ × ℝ) × (P × (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => ∫ r in (0 : ℝ)..1, ψ q r with hB₂
  have hB₂d : ContDiffOn ℝ ∞ B₂ K := contDiffOn_intervalIntegral_of_convex hKc hKu hψd
  have hsplit : ∀ q ∈ K, B₁ q = B₁ (q.1, (q.2.1, 0)) + B₂ q q.2.2 := by
    intro q hq
    have hsec : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ => B₁ (q.1, (q.2.1, r • q.2.2)))
        (ψ q r q.2.2) (Icc 0 1) r := by
      intro r hr
      have h1 := ((hB₁d.differentiableOn (by simp)) _ (hscale q hq r hr)).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun r : ℝ => (q.1, (q.2.1, r • q.2.2)))
          ((0 : ℝ × ℝ), ((0 : P), q.2.2)) (Icc 0 1) r :=
        (hasDerivWithinAt_const r _ q.1).prodMk ((hasDerivWithinAt_const r _ q.2.1).prodMk
          (by simpa using ((hasDerivWithinAt_id r (Icc 0 1)).smul_const q.2.2)))
      exact h1.comp_hasDerivWithinAt r h2 fun r hr => hscale q hq r hr
    have hc : ContinuousOn (ψ q) (Icc (0 : ℝ) 1) :=
      hψd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨hq, hr⟩
    have hint : IntervalIntegrable (ψ q) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
    have hint' : IntervalIntegrable (fun r => ψ q r q.2.2) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact hc.clm_apply continuousOn_const)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun r hr => (hsec r hr).continuousWithinAt)
      (fun r hr => (hsec r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)) hint'
    rw [hB₂, ContinuousLinearMap.intervalIntegral_apply hint, h]
    simp
  -- the families
  set T := |R| with hT
  set κ : ℝ × ℝ → ℝ × ℝ := fun x => (max 0 (min 1 x.1), max (-T) (min T x.2)) with hκ
  have hκc : Continuous κ := (continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))
  have hκS : ∀ x, κ x ∈ S := fun x =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩
  set box : Set (ℝ × ℝ) := timeBox T with hbox
  have hTT : -T ≤ T := neg_le_self (abs_nonneg R)
  have hκbox : ∀ x, κ x ∈ box := fun x =>
    ⟨(hκS x).1, le_max_left _ _, max_le hTT (min_le_left _ _)⟩
  have hκfix : ∀ x ∈ box, κ x = x := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp [hκ, hs.1, hs.2, ht.1, ht.2]
  have hκstat : ∀ x, ∃ y ∈ box, κ x = κ y := fun x =>
    ⟨κ x, hκbox x, (hκfix _ (hκbox x)).symm⟩
  have hκeq : ∀ x ∈ S, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      a (κ x) z = a x z ∧ b (κ x) z = b x z := by
    rintro ⟨s, t⟩ ⟨hs, -⟩ z hz
    rcases lt_or_ge T t with ht | ht
    · have e : κ (s, t) = (s, T) := by simp [hκ, hs.1, hs.2, min_eq_left ht.le, hTT]
      have h1 := hab.static_pos s hs t ((le_abs_self R).trans ht.le) z hz
      have h2 := hab.static_pos s hs T (le_abs_self R) z hz
      rw [e]
      exact ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
    rcases lt_or_ge t (-T) with ht' | ht'
    · have e : κ (s, t) = (s, -T) := by
        simp [hκ, hs.1, hs.2, min_eq_right ht, max_eq_left ht'.le]
      have h1 := hab.static_neg s hs t (ht'.le.trans (neg_le_neg (le_abs_self R))) z hz
      have h2 := hab.static_neg s hs (-T) (neg_le_neg (le_abs_self R)) z hz
      rw [e]
      exact ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
    · rw [hκfix _ ⟨hs, ht', ht⟩]
      exact ⟨rfl, rfl⟩
  set a₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x w =>
    (A₁ (κ x, w)).comp (ContinuousLinearMap.fst ℝ _ _) +
      (B₂ (κ x, w)).comp (ContinuousLinearMap.snd ℝ _ _) with ha₁
  set b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) := fun x w => B₁ (κ x, (w.1, 0)) with hb₁
  have hK0 : ∀ q ∈ K, (q.1, (q.2.1, (0 : Fin d → ℂ))) ∈ K := fun q hq => by
    simpa using hscale q hq 0 (left_mem_Icc.2 zero_le_one)
  have ha : IsSmoothFibreFamily a₁ ρ :=
    isSmoothFibreFamily_of_contDiffOn hSu (f := fun q w =>
      (A₁ (q, w)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (B₂ (q, w)).comp (ContinuousLinearMap.snd ℝ _ _))
      ((hA₁d.clm_comp contDiffOn_const).add (hB₂d.clm_comp contDiffOn_const))
      hκc hκS (isCompact_Icc.prod isCompact_Icc) hκstat
  have hb : IsSmoothFibreFamily b₁ ρ :=
    isSmoothFibreFamily_of_contDiffOn hSu
      (f := fun (q : ℝ × ℝ) (w : P × (Fin d → ℂ)) => B₁ (q, (w.1, 0)))
      (hB₁d.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)).contDiffOn hK0)
      hκc hκS (isCompact_Icc.prod isCompact_Icc) hκstat
  have hfar : ∀ x ∈ S, x ∉ box → ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0 := by
    intro x hx hxb w hw
    have hmem := hin _ (hK0 (x, w) ⟨hx, hw⟩).2
    refine (hκeq x hx _ hmem).2.trans (hab.end_zero x hx ?_ _ hmem.1)
    by_contra hlt
    have h2 : |x.2| ≤ T := (lt_of_not_ge hlt).le.trans (le_abs_self R)
    exact hxb ⟨hx.1, abs_le.1 h2⟩
  refine ⟨a₁, b₁, ha, hb, hfar, ?_⟩
  intro x hx w ju hw
  have hq : ((κ x), (w, ju.1)) ∈ K := ⟨hκS x, hw⟩
  have e := hκeq x hx _ (hin _ hw)
  have e2 := hsplit _ hq
  simp only [jetExpr, ha₁, hb₁, hA₁, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', leadSlot,
    ContinuousLinearMap.prod_apply]
  rw [← e.1, ← e.2, show b (κ x) (c₀ + k • w, ju.1) = B₁ (κ x, (w, ju.1)) from rfl, e2]
  abel

omit [FiniteDimensional ℝ P] in
/-- A family that vanishes near the ends sees only the cut off parameter. -/
theorem fderiv_paramEval_eq (hp : 2 < p) (hp' : p ≠ ⊤) {ρ T : ℝ}
    {b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)}
    (hfar : ∀ x ∈ strip, x ∉ timeBox T → ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    {ℓ : P × StripSections d p →L[ℝ] Lp (P × (Fin d → ℂ)) p (volume.restrict strip)}
    (hℓv : ∀ z, ℓ z =ᵐ[volume.restrict strip]
      fun x => ((timeBox T).indicator (fun _ => z.1) x, CR.rep z.2 x))
    (h : P × StripSections d p) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      fderiv ℝ (b₁ x) w (paramEval hp hp' h x) = fderiv ℝ (b₁ x) w (ℓ h x) := by
  filter_upwards [ae_mem_stripSet, hℓv h] with x hx hxl w hw
  by_cases hxb : x ∈ timeBox T
  · rw [hxl, paramEval_apply, stripClamp_of_mem hx, indicator_of_mem hxb]
  · have h0 : b₁ x =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hw) (hfar x hx hxb)
    simp [h0.fderiv_eq]

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
/-- A family that vanishes near the ends has its values at zero in `L^p`. -/
theorem memLp_zero_value [FiniteDimensional ℝ P] {ρ T : ℝ} (hρ : 0 < ρ)
    {b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)} (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x ∈ strip, x ∉ timeBox T → ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0) :
    MemLp (fun x => b₁ x 0) p ((volume : Measure (ℝ × ℝ)).restrict strip) := by
  have hm : MeasurableSet (timeBox T) := measurableSet_Icc.prod measurableSet_Icc
  have hcont : Continuous fun x => b₁ x 0 :=
    hb.continuousOn_apply.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => ⟨mem_univ _, mem_ball_self hρ⟩
  obtain ⟨C, -, hC⟩ := hb.exists_bound hρ
  set μ := (volume : Measure (ℝ × ℝ)).restrict strip with hμ
  have : IsFiniteMeasure (μ.restrict (timeBox T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_timeBox_lt_top T⟩
  have hon : MemLp (fun x => b₁ x 0) p (μ.restrict (timeBox T)) :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      (Eventually.of_forall fun x => hC x 0 (mem_closedBall_self le_rfl))
  have hm' : MemLp ((timeBox T).indicator fun x => b₁ x 0) p μ :=
    (memLp_indicator_iff_restrict (f := fun x => b₁ x 0) hm).2 hon
  refine hm'.ae_eq ?_
  filter_upwards [ae_mem_stripSet] with x hx
  by_cases hxb : x ∈ timeBox T
  · exact indicator_of_mem hxb _
  · rw [indicator_of_notMem hxb, hfar x hx hxb 0 (mem_ball_self hρ)]

omit [FiniteDimensional ℝ P] in
/-- The derivative at a jet of the expression, through its split form. -/
theorem fderiv_jetExpr_split {a : LeadCoeff d P} {b : ZeroCoeff d P} {ρ k : ℝ} (hk : k ≠ 0)
    {c₀ : P} {x : ℝ × ℝ}
    {a₁ : P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b₁ : P × (Fin d → ℂ) → (Fin d → ℂ)}
    (hpt : ∀ (w : P) (ju : Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      jetExpr a b x (c₀ + k • w, ju) = ju.2.1 + a₁ (w, ju.1) (leadSlot ju) + b₁ (w, ju.1))
    {c : P} {u : Jet d} (hw : (k⁻¹ • (c - c₀), u.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ)
    (ha : DifferentiableAt ℝ a₁ (k⁻¹ • (c - c₀), u.1))
    (hb : DifferentiableAt ℝ b₁ (k⁻¹ • (c - c₀), u.1)) (e : P) (v : Jet d) :
    fderiv ℝ (jetExpr a b x) (c, u) (e, v) = v.2.1 + a₁ (k⁻¹ • (c - c₀), u.1) (leadSlot v) +
      fderiv ℝ a₁ (k⁻¹ • (c - c₀), u.1) (k⁻¹ • e, v.1) (leadSlot u) +
      fderiv ℝ b₁ (k⁻¹ • (c - c₀), u.1) (k⁻¹ • e, v.1) := by
  have hM : HasFDerivAt (fun q : P × Jet d => (k⁻¹ • (q.1 - c₀), q.2.1))
      ((k⁻¹ • ContinuousLinearMap.fst ℝ P (Jet d)).prod
        ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
          (ContinuousLinearMap.snd ℝ P (Jet d)))) (c, u) :=
    (((hasFDerivAt_fst).sub_const c₀).const_smul k⁻¹).prodMk
      (((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
        (ContinuousLinearMap.snd ℝ P (Jet d))).hasFDerivAt)
  have hA := ha.hasFDerivAt.comp (f := fun q : P × Jet d => (k⁻¹ • (q.1 - c₀), q.2.1)) (c, u) hM
  have hB := hb.hasFDerivAt.comp (f := fun q : P × Jet d => (k⁻¹ • (q.1 - c₀), q.2.1)) (c, u) hM
  have hslot := (leadSlot.comp (ContinuousLinearMap.snd ℝ P (Jet d))).hasFDerivAt (x := (c, u))
  have hus := ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
      (ContinuousLinearMap.snd ℝ P (Jet d)))).hasFDerivAt (x := (c, u))
  have hE := (hus.add (hA.clm_apply hslot)).add hB
  have hev : (fun q : P × Jet d => jetExpr a b x q) =ᶠ[𝓝 (c, u)] fun q =>
      q.2.2.1 + a₁ (k⁻¹ • (q.1 - c₀), q.2.1) (leadSlot q.2) +
        b₁ (k⁻¹ • (q.1 - c₀), q.2.1) := by
    filter_upwards [hM.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw)] with q hq
    rw [show q = (c₀ + k • (k⁻¹ • (q.1 - c₀)), q.2) by simp [smul_inv_smul₀ hk]]
    exact (hpt _ _ hq).trans (by simp [smul_inv_smul₀ hk])
  rw [(hE.congr_of_eventuallyEq hev).fderiv]
  simp [ContinuousLinearMap.flip_apply]
  abel

/-- The derivative along `s` of the section, as an element of `L^p`. -/
def stripDs : P × StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  stripComponent ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))

omit [FiniteDimensional ℝ P] in
/-- The derivative along `s` is the second slot of the jet. -/
theorem stripDs_ae (z : P × StripSections d p) :
    stripDs z =ᵐ[volume.restrict strip] fun x => (CR.jet z.2 x).2.1 :=
  stripComponent_ae _ z

/-- The derivative along `t` and the value of the section, as an element of `L^p`. -/
def stripLeadSlot :
    P × StripSections d p →L[ℝ] Lp ((Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip) :=
  (leadSlot.compLpL p (volume.restrict strip)).comp
    ((stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p).subtypeL.comp
      (ContinuousLinearMap.snd ℝ P (StripSections d p)))

omit [FiniteDimensional ℝ P] in
/-- The derivative along `t` and the value are slots of the jet. -/
theorem stripLeadSlot_ae (z : P × StripSections d p) :
    stripLeadSlot z =ᵐ[volume.restrict strip] fun x => leadSlot (CR.jet z.2 x) :=
  leadSlot.coeFn_compLpL (CR.jet z.2)

/-- The parameter shifted and scaled, with the section. -/
def rescale (c₀ : P) (k : ℝ) (z : P × StripSections d p) : P × StripSections d p :=
  (k⁻¹ • (z.1 - c₀), z.2)

/-- The derivative of the shift and scaling. -/
def rescaleDeriv (k : ℝ) : P × StripSections d p →L[ℝ] P × StripSections d p :=
  (k⁻¹ • ContinuousLinearMap.fst ℝ P (StripSections d p)).prod
    (ContinuousLinearMap.snd ℝ P (StripSections d p))

omit [FiniteDimensional ℝ P] in
/-- The shift and scaling is affine. -/
theorem hasFDerivAt_rescale (c₀ : P) (k : ℝ) (z : P × StripSections d p) :
    HasFDerivAt (rescale c₀ k) (rescaleDeriv k) z :=
  (((hasFDerivAt_fst).sub_const c₀).const_smul k⁻¹).prodMk hasFDerivAt_snd

omit [FiniteDimensional ℝ P] in
/-- The shift and scaling is smooth. -/
theorem contDiff_rescale (c₀ : P) (k : ℝ) :
    ContDiff ℝ ∞ (rescale (d := d) (p := p) c₀ k) :=
  ((contDiff_fst.sub contDiff_const).const_smul k⁻¹).prodMk contDiff_snd

omit [FiniteDimensional ℝ P] in
/-- Values of a section in the ball, with the parameter, at almost every point of the strip. -/
theorem ae_jet_mem_ball (hp : 2 < p) (hp' : p ≠ ⊤) {z : P × StripSections d p} {ρ : ℝ}
    (hz : ‖paramEval hp hp' z‖ < ρ) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ strip ∧
      paramEval hp hp' z x = (z.1, (CR.jet z.2 x).1) ∧
      (z.1, (CR.jet z.2 x).1) ∈ ball (0 : P × (Fin d → ℂ)) ρ := by
  filter_upwards [ae_mem_stripSet, CR.rep_ae_eq z.2] with x hx hr
  have h : paramEval hp hp' z x = (z.1, (CR.jet z.2 x).1) := by
    rw [paramEval_apply, stripClamp_of_mem hx, ← hr]
  exact ⟨hx, h, mem_ball_zero_iff.2 (h ▸ ((paramEval hp hp' z).norm_coe_le_norm x).trans_lt hz)⟩

/-- The quasilinear form of the equation on a domain where the coefficients split. -/
theorem stripMap_quasilinear_facts (hp : 2 < p) (hp' : p ≠ ⊤) {ρ k T : ℝ} (hk : k ≠ 0) (hρ : 0 < ρ)
    {c₀ : P} {a : LeadCoeff d P} {b : ZeroCoeff d P}
    {a₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)}
    (ha : IsSmoothFibreFamily a₁ ρ) (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x ∈ strip, x ∉ timeBox T → ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    (hpt : ∀ x ∈ strip, ∀ (w : P) (ju : Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      jetExpr a b x (c₀ + k • w, ju) =
        ju.2.1 + a₁ x (w, ju.1) (leadSlot ju) + b₁ x (w, ju.1)) :
    ∃ N : P × StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip),
      ContDiffOn ℝ ∞ N (paramEval hp hp' ⁻¹' ball 0 ρ) ∧
      (∀ z, ‖paramEval hp hp' z‖ < ρ → N z =ᵐ[volume.restrict strip]
        fun x => jetExpr a b x (c₀ + k • z.1, CR.jet z.2 x)) ∧
      ∀ z h, ‖paramEval hp hp' z‖ < ρ → fderiv ℝ N z h =ᵐ[volume.restrict strip]
        fun x => fderiv ℝ (jetExpr a b x) (c₀ + k • z.1, CR.jet z.2 x)
          (k • h.1, CR.jet h.2 x) := by
  obtain ⟨ℓ, hℓv⟩ := exists_paramLift (P := P) (d := d) (p := p) T
  have hcompat := fderiv_paramEval_eq hp hp' hfar hℓv
  have hzero : ‖paramEval (P := P) (d := d) hp hp' 0‖ < ρ := by rwa [map_zero, norm_zero]
  have h₀ : MemLp (fun x => b₁ x (paramEval (P := P) (d := d) hp hp' 0 x)) p
      (volume.restrict strip) := by
    have hG0 : ∀ x, paramEval (P := P) (d := d) hp hp' 0 x = 0 := fun x => by rw [map_zero]; rfl
    simp only [hG0]
    exact memLp_zero_value hρ hb hfar
  refine ⟨quasilinear (volume.restrict strip) p a₁ b₁ (paramEval (P := P) (d := d) hp hp')
    stripDs stripLeadSlot, contDiffOn_quasilinear ha hb hcompat hzero h₀, fun z hz => ?_,
    fun z h hz => ?_⟩
  · filter_upwards [coeFn_quasilinear (ds := stripDs) (dt := stripLeadSlot) ha hb hcompat hzero h₀
      hz, stripDs_ae z, stripLeadSlot_ae z, ae_jet_mem_ball hp hp' hz] with x h₁ h₂ h₃ hx
    rw [h₁, h₂, h₃, hx.2.1, hpt x hx.1 _ _ hx.2.2]
  · filter_upwards [coeFn_fderiv_quasilinear (ds := stripDs) (dt := stripLeadSlot) ha hb hcompat
        hzero h₀ hz h, stripDs_ae h, stripLeadSlot_ae h, stripLeadSlot_ae z,
      hcompat h, ae_jet_mem_ball hp hp' hz, CR.rep_ae_eq h.2]
      with x h₁ h₂ h₃ h₄ hc hx h₇
    have hw : paramEval hp hp' z x ∈ ball (0 : P × (Fin d → ℂ)) ρ := by
      rw [hx.2.1]
      exact hx.2.2
    have hv : paramEval hp hp' h x = (h.1, (CR.jet h.2 x).1) := by
      rw [paramEval_apply, stripClamp_of_mem hx.1, ← h₇]
    refine h₁.trans ?_
    have hb' := hc _ hw
    simp only [hv, hx.2.1] at hb'
    simp only [h₂, h₃, h₄, hv, hx.2.1, ← hb']
    have e1 : k⁻¹ • (c₀ + k • z.1 - c₀) = z.1 := by rw [add_sub_cancel_left, inv_smul_smul₀ hk]
    have e := fderiv_jetExpr_split hk (hpt x hx.1) (c := c₀ + k • z.1) (u := CR.jet z.2 x)
      (by rw [e1]; exact hx.2.2) (by rw [e1]; exact (ha.hasFDerivAt x hx.2.2).differentiableAt)
      (by rw [e1]; exact (hb.hasFDerivAt x hx.2.2).differentiableAt) (k • h.1) (CR.jet h.2 x)
    rw [e1, inv_smul_smul₀ hk] at e
    exact e.symm

/-- Near every point of the domain the equation is smooth with the pointwise value and
derivative. -/
theorem exists_nhds_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : LeadCoeff d P} {b : ZeroCoeff d P} (hab : IsSmoothStripCoeff U ρ R a b)
    {z₀ : P × StripSections d p} (hz₀ : z₀ ∈ stripDomain U ρ) :
    ∃ O : Set (P × StripSections d p), IsOpen O ∧ z₀ ∈ O ∧
      ContDiffOn ℝ ∞ (stripMap a b) O ∧
      (∀ z ∈ O, stripMap a b z =ᵐ[volume.restrict strip]
        fun x => jetExpr a b x (z.1, CR.jet z.2 x)) ∧
      ∀ z ∈ O, ∀ h : P × StripSections d p, fderiv ℝ (stripMap a b) z h =ᵐ[volume.restrict strip]
        fun x => fderiv ℝ (jetExpr a b x) (z.1, CR.jet z.2 x) (h.1, CR.jet h.2 x) := by
  obtain ⟨hc₀, hξ₀⟩ := (mem_stripDomain_iff hp hp').1 hz₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hab.isOpen z₀.1 hc₀
  have hρ := hab.radius_pos
  obtain ⟨k, hk0, hkρ⟩ : ∃ k, 0 < k ∧ k * ρ = δ :=
    ⟨δ / ρ, div_pos hδ hρ, div_mul_cancel₀ δ hρ.ne'⟩
  have hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (z₀.1 + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ := by
    intro w hw
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    refine ⟨hδU ?_, mem_ball_zero_iff.2 hw.2⟩
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, ← hkρ]
    exact mul_lt_mul_of_pos_left hw.1 hk0
  obtain ⟨a₁, b₁, ha, hb, hfar, hpt⟩ := exists_split_families hab hin
  obtain ⟨N, hN, hNv, hNd⟩ := stripMap_quasilinear_facts hp hp' hk0.ne' hρ ha hb hfar hpt
  let Λ := rescale (d := d) (p := p) z₀.1 k
  let O : Set (P × StripSections d p) := Λ ⁻¹' (paramEval hp hp' ⁻¹' ball 0 ρ)
  have hback : ∀ z, z₀.1 + k • (Λ z).1 = z.1 := fun z => by
    show z₀.1 + k • (k⁻¹ • (z.1 - z₀.1)) = z.1
    rw [smul_inv_smul₀ hk0.ne', add_sub_cancel]
  have hOo : IsOpen O :=
    (isOpen_ball.preimage (paramEval hp hp').continuous).preimage (contDiff_rescale _ _).continuous
  have hz₀O : z₀ ∈ O := by
    refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hξ₀)
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
    rw [paramEval_apply]
    refine max_le ?_ (norm_rep_le_stripEval hp hp' _ _)
    simp [Λ, rescale]
  have hval : ∀ z ∈ O, (N (Λ z) : ℝ × ℝ → Fin d → ℂ) =ᵐ[volume.restrict strip]
      fun x => jetExpr a b x (z.1, CR.jet z.2 x) := fun z hz => by
    have h := hNv (Λ z) (mem_ball_zero_iff.1 hz)
    rw [hback] at h
    exact h
  have heq : ∀ z ∈ O, stripMap a b z = N (Λ z) := fun z hz => by
    have hm : MemLp (fun x => jetExpr a b x (z.1, CR.jet z.2 x)) p (volume.restrict strip) :=
      (Lp.memLp (N (Λ z))).ae_eq (hval z hz)
    rw [stripMap, dif_pos hm]
    exact Lp.ext ((MemLp.coeFn_toLp hm).trans (hval z hz).symm)
  have hmap : MapsTo Λ O (paramEval hp hp' ⁻¹' ball 0 ρ) := fun z hz => hz
  have hΛ : ContDiffOn ℝ ∞ Λ O := (contDiff_rescale (d := d) (p := p) z₀.1 k).contDiffOn
  have hsmooth : ContDiffOn ℝ ∞ (N ∘ Λ) O := hN.comp hΛ hmap
  have heq' : EqOn (stripMap a b) (N ∘ Λ) O := heq
  refine ⟨O, hOo, hz₀O, hsmooth.congr heq', ?_, fun z hz h => ?_⟩
  · intro z hz
    rw [heq z hz]
    exact hval z hz
  have hN' : DifferentiableAt ℝ N (Λ z) :=
    (hN.contDiffAt ((isOpen_ball.preimage (paramEval hp hp').continuous).mem_nhds hz))
      |>.differentiableAt (by simp)
  have hd : HasFDerivAt (stripMap a b) ((fderiv ℝ N (Λ z)).comp (rescaleDeriv k)) z :=
    (hN'.hasFDerivAt.comp z (hasFDerivAt_rescale _ _ _)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hOo.mem_nhds hz) heq)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have h' := hNd (Λ z) (rescaleDeriv k h) (mem_ball_zero_iff.1 hz)
  have e : k • (rescaleDeriv k h).1 = h.1 := smul_inv_smul₀ hk0.ne' h.1
  rw [hback, e] at h'
  exact h'

namespace IsSmoothStripCoeff

variable {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}

/-- The equation of smooth coefficients is smooth on its domain. -/
theorem contDiffOn_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsSmoothStripCoeff U ρ R a b) :
    ContDiffOn ℝ ∞ (stripMap a b) (stripDomain (d := d) (p := p) U ρ) := fun z hz => by
  obtain ⟨O, hO, hzO, hd, -⟩ := exists_nhds_stripMap hp hp' hab hz
  exact ((hd z hzO).contDiffAt (hO.mem_nhds hzO)).contDiffWithinAt

/-- The value of the equation of smooth coefficients is the pointwise one. -/
theorem stripMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsSmoothStripCoeff U ρ R a b)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) :
    stripMap a b z =ᵐ[volume.restrict strip] fun x => jetExpr a b x (z.1, CR.jet z.2 x) := by
  obtain ⟨O, -, hzO, -, hv, -⟩ := exists_nhds_stripMap hp hp' hab hz
  exact hv z hzO

/-- The derivative of the equation of smooth coefficients is the pointwise one. -/
theorem fderiv_stripMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsSmoothStripCoeff U ρ R a b)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) (h : P × StripSections d p) :
    fderiv ℝ (stripMap a b) z h =ᵐ[volume.restrict strip]
      fun x => fderiv ℝ (jetExpr a b x) (z.1, CR.jet z.2 x) (h.1, CR.jet h.2 x) := by
  obtain ⟨O, -, hzO, -, -, hd⟩ := exists_nhds_stripMap hp hp' hab hz
  exact hd z hzO h

end IsSmoothStripCoeff

/-- The equation is smooth on its domain. -/
theorem contDiffOn_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : LeadCoeff d P} {b : ZeroCoeff d P} (hab : IsStripCoeff U ρ R a b) :
    ContDiffOn ℝ ∞ (stripMap a b) (stripDomain (d := d) (p := p) U ρ) :=
  hab.toIsSmoothStripCoeff.contDiffOn_stripMap hp hp'

/-- The value of the equation is the pointwise one. -/
theorem stripMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : LeadCoeff d P} {b : ZeroCoeff d P} (hab : IsStripCoeff U ρ R a b)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) :
    stripMap a b z =ᵐ[volume.restrict strip] fun x => jetExpr a b x (z.1, CR.jet z.2 x) :=
  hab.toIsSmoothStripCoeff.stripMap_ae hp hp' hz

/-- The derivative of the equation is the pointwise one. -/
theorem fderiv_stripMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : LeadCoeff d P} {b : ZeroCoeff d P} (hab : IsStripCoeff U ρ R a b)
    {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ) (h : P × StripSections d p) :
    fderiv ℝ (stripMap a b) z h =ᵐ[volume.restrict strip]
      fun x => fderiv ℝ (jetExpr a b x) (z.1, CR.jet z.2 x) (h.1, CR.jet h.2 x) :=
  hab.toIsSmoothStripCoeff.fderiv_stripMap_ae hp hp' hz h

end FloerAnalysis.TR
