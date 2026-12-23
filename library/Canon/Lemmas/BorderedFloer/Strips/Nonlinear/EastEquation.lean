/-
The coefficients of the equation of nearby maps in a chart at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ChartEquation

/-!
# The equation at east infinity

Near the puncture of the surface the structures are standard, and a map near a map `A` into the
chart there is `A exp η` with `η` real on the edge.  So the equation of a curve on a deformed
source becomes linear in `η`, with the coefficient of the deformed source and a term of order zero
that vanishes near east infinity, where `A` is holomorphic and nothing is deformed.

## Main definitions

* `BorderedFloer.Strips.eastLead`, `BorderedFloer.Strips.eastZero`: the coefficients, cut off.

## Main results

* `BorderedFloer.Strips.EastChartData.isSmoothStripCoeff`: smooth static coefficients.
* `BorderedFloer.Strips.EastChartData.eastLead_sq`: at the undeformed parameter.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedRiemannSurface
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {P B : Type*}

/-- The coefficient of a deformed source where the structures are standard. -/
def standardLead (F : B → ℂ → ℂ) (b : B) (x : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  deformedLead mulI (pulledStructure (F b) (toC x))

/-- It commutes with the multiplications. -/
theorem standardLead_mul (F : B → ℂ → ℂ) (b : B) (x : ℝ × ℝ) (v w : ℂ) :
    standardLead F b x (v * w) = v * standardLead F b x w := by
  simp only [standardLead, deformedLead, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul, smul_eq_mul]
  ring

/-- Where the projection is holomorphic it is `i`. -/
theorem standardLead_of_holomorphic {F : B → ℂ → ℂ} {b : B} {x : ℝ × ℝ}
    (h : wirtingerBar (F b) (toC x) = 0) : standardLead F b x = mulI :=
  deformedLead_of_standard _ (by simp [pulledStructure_of_wirtingerBar_eq_zero h])

/-- The leading coefficient at east infinity before the cut-off. -/
def eastRaw (F : B → ℂ → ℂ) : TR.LeadCoeff 1 (P × B) := fun x z =>
  scalarEquiv.symm.toContinuousLinearMap.comp
    ((standardLead F z.1.2 x).comp scalarEquiv.toContinuousLinearMap)

/-- The leading coefficient at east infinity, cut off. -/
def eastLead (F : B → ℂ → ℂ) (χ : ℝ × ℝ → ℝ) (c₀ : P × B) : TR.LeadCoeff 1 (P × B) :=
  extendLead χ c₀ (eastRaw F)

/-- The logarithmic derivative of `A` in the equation, zero at the zeros of `A`. -/
def eastTerm (F : B → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (b : B) (x : ℝ × ℝ) : ℂ :=
  open Classical in if A x = 0 then 0 else
    (A x)⁻¹ * (fderivWithin ℝ A (strip ∩ W) x (1, 0) +
      standardLead F b x (fderivWithin ℝ A (strip ∩ W) x (0, 1)))

/-- The term of order zero at east infinity, cut off. -/
def eastZero (F : B → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ) :
    TR.ZeroCoeff 1 (P × B) :=
  extendZero χ fun x z => scalarEquiv.symm (eastTerm F A W z.1.2 x)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A chart of the source at east infinity: the map `A` into the chart at the puncture of the
surface, the part `W` of the plane, the cut-off `χ` of bounded support, the model `F` of the
projection with the domain `U₁` of its parameters, of which `b₀` does not deform. -/
structure EastChartData (F : B → ℂ → ℂ) (U₁ : Set B) (b₀ : B) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ))
    (χ : ℝ × ℝ → ℝ) (R : ℝ) : Prop where
  /-- The domain is open. -/
  isOpen_param : IsOpen U₁ ∧ b₀ ∈ U₁
  /-- The induced structure is smooth. -/
  smooth_structure : ∀ b ∈ U₁, ∀ x ∈ strip ∩ W,
    ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (F q.1) q.2) (b, toC x)
  /-- The first projection is holomorphic. -/
  holomorphic : ∀ x ∈ strip ∩ W, wirtingerBar (F b₀) (toC x) = 0
  /-- The part of the plane is open. -/
  isOpen_part : IsOpen W
  /-- The map is continuous, and smooth off its zeros. -/
  smooth_map : ContinuousOn A (strip ∩ W) ∧ ContDiffOn ℝ ∞ A (strip ∩ W ∩ {x | A x ≠ 0})
  /-- Near its zeros it is holomorphic and nothing is deformed. -/
  near_zero : ∀ x ∈ strip ∩ W, A x = 0 → ∀ᶠ y in 𝓝[strip ∩ W] x,
    (∀ b ∈ U₁, wirtingerBar (F b) (toC y) = 0) ∧ (A y ≠ 0 →
      fderivWithin ℝ A (strip ∩ W) y (1, 0) +
        Complex.I * fderivWithin ℝ A (strip ∩ W) y (0, 1) = 0)
  /-- The cut-off is smooth with values between zero and one and carried by the part. -/
  cutoff : ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ∩ strip ⊆ W
  /-- It is zero beyond `R`. -/
  cutoff_bounded : ∀ x : ℝ × ℝ, R ≤ |x.2| → χ x = 0
  /-- And `R` is not negative. -/
  nonneg : 0 ≤ R

namespace EastChartData

variable {F : B → ℂ → ℂ} {U₁ : Set B} {b₀ : B} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)}
  {χ : ℝ × ℝ → ℝ} {R : ℝ} (h : EastChartData F U₁ b₀ A W χ R) {U₀ : Set P}
include h

/-- The coefficient of the deformed source is smooth. -/
theorem contDiffOn_standardLead : ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × B => standardLead F q.2 q.1) ((strip ∩ W) ×ˢ U₁) := fun q hq => by
  have hs : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × B => pulledStructure (F q.2) (toC q.1)) q :=
    (h.smooth_structure _ hq.2 _ hq.1).comp (f := fun q : (ℝ × ℝ) × B => (q.2, toC q.1)) q
      (contDiff_snd.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst)).contDiffAt
  exact (contDiff_deformedLead.contDiffAt.comp q
    ((contDiffAt_const (c := mulI)).prodMk hs)).contDiffWithinAt

/-- The term of order zero is smooth. -/
theorem contDiffOn_eastTerm : ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × B => eastTerm F A W q.2 q.1) ((strip ∩ W) ×ˢ U₁) := by
  have hS : UniqueDiffOn ℝ (strip ∩ W) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter h.isOpen_part
  intro q hq
  by_cases h0 : A q.1 = 0
  · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      (by simp [eastTerm, h0])
    have hev : ∀ᶠ y in 𝓝[(strip ∩ W) ×ˢ U₁] q, (∀ b ∈ U₁, wirtingerBar (F b) (toC y.1) = 0) ∧
        (A y.1 ≠ 0 → fderivWithin ℝ A (strip ∩ W) y.1 (1, 0) +
          Complex.I * fderivWithin ℝ A (strip ∩ W) y.1 (0, 1) = 0) :=
      (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun y hy => hy.1).eventually
        (h.near_zero _ hq.1 h0)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hy'
    unfold eastTerm
    split_ifs with hA
    · rfl
    · rw [standardLead_of_holomorphic (hy.1 _ hy'.2)]
      exact mul_eq_zero_of_right _ (by simpa using hy.2 hA)
  · set T : Set (ℝ × ℝ) := strip ∩ W ∩ {x | A x ≠ 0}
    have hT : T ∈ 𝓝[strip ∩ W] q.1 :=
      inter_mem self_mem_nhdsWithin ((h.smooth_map.1 q.1 hq.1).eventually_ne h0)
    obtain ⟨O, hO, hqO, hOT⟩ := mem_nhdsWithin.1 hT
    have hA : ContDiffOn ℝ ∞ A (strip ∩ W ∩ O) :=
      h.smooth_map.2.mono fun y hy => hOT ⟨hy.2, hy.1⟩
    have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ A (strip ∩ W)) (strip ∩ W ∩ O) :=
      ((hA.fderivWithin (hS.inter hO) (by simp))).congr fun y hy =>
        (fderivWithin_inter (hO.mem_nhds hy.2)).symm
    set S : Set ((ℝ × ℝ) × B) := (strip ∩ W ∩ O) ×ˢ U₁
    have hval : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × B => (A q.1)⁻¹ *
        (fderivWithin ℝ A (strip ∩ W) q.1 (1, 0) +
          standardLead F q.2 q.1 (fderivWithin ℝ A (strip ∩ W) q.1 (0, 1)))) S := by
      refine ContDiffOn.mul ?_ (ContDiffOn.add ?_ ?_)
      · exact (hA.comp contDiffOn_fst fun y hy => hy.1).inv fun y hy =>
          (hOT ⟨hy.1.2, hy.1.1⟩).2
      · exact (hD.clm_apply contDiffOn_const).comp contDiffOn_fst fun y hy => hy.1
      · exact (h.contDiffOn_standardLead.mono (prod_mono inter_subset_left Subset.rfl)).clm_apply
          ((hD.clm_apply contDiffOn_const).comp contDiffOn_fst fun y hy => hy.1)
    refine ((hval.congr fun y hy => if_neg (hOT ⟨hy.1.2, hy.1.1⟩).2) q
      ⟨⟨hq.1, hqO⟩, hq.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hO.preimage continuous_fst).mem_nhds hqO)] with y hy hy'
    exact ⟨⟨hy.1, hy'⟩, hy.2⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The reference parameter gives a complex structure turning one upwards. -/
theorem eastRaw_facts {p₀ : P} {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) (v : Fin 1 → ℂ) :
    (∀ w, eastRaw F x ((p₀, b₀), v) (eastRaw F x ((p₀, b₀), v) w) = -w) ∧
      0 < (eastRaw F x ((p₀, b₀), v) (fun _ => 1) 0).im := by
  simp only [eastRaw, standardLead_of_holomorphic (h.holomorphic x hx)]
  refine ⟨fun w => ?_, ?_⟩
  · simp [← mul_assoc]
  · simp [scalarEquiv_apply, scalarEquiv_symm_apply]

/-- **The coefficients are smooth and static.** -/
theorem isSmoothStripCoeff {p₀ : P} (hU₀ : IsOpen U₀) (hp₀ : p₀ ∈ U₀) {ρ : ℝ} (hρ : 0 < ρ) :
    TR.IsSmoothStripCoeff (U₀ ×ˢ U₁) ρ R (eastLead F χ (p₀, b₀)) (eastZero F A W χ) := by
  refine isSmoothStripCoeff_extend h.isOpen_part h.cutoff.1 h.cutoff.2.1 h.cutoff.2.2
    (show (p₀, b₀) ∈ U₀ ×ˢ U₁ from ⟨hp₀, h.isOpen_param.2⟩)
    (fun x hx v _ => (h.eastRaw_facts hx v).1) (fun x hx v _ => (h.eastRaw_facts hx v).2)
    (hU₀.prod h.isOpen_param.1) hρ ?_ ?_ (fun s _ t ht => ?_) (fun s _ t ht => ?_)
    fun x _ hR hne => absurd (h.cutoff_bounded x hR) hne
  · exact (contDiffOn_const (c := scalarEquiv.symm.toContinuousLinearMap)).clm_comp
      ((h.contDiffOn_standardLead.comp (contDiffOn_fst.prodMk
        ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn))
          fun q hq => ⟨hq.1, hq.2.1.2⟩).clm_comp contDiffOn_const)
  · exact scalarEquiv.symm.contDiff.comp_contDiffOn (h.contDiffOn_eastTerm.comp
      (contDiffOn_fst.prodMk ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn))
        fun q hq => ⟨hq.1, hq.2.1.2⟩)
  all_goals
    have hR := h.nonneg
    refine ⟨?_, fun hne => absurd (h.cutoff_bounded _ ?_) hne⟩
    · rw [h.cutoff_bounded (s, t) ?_, h.cutoff_bounded _ ?_]
      all_goals simp only [abs_neg, abs_of_nonneg hR, le_refl]
      · exact le_abs.2 (by first | exact .inl ht | exact .inr (by linarith))
    · simp [abs_of_nonneg hR]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- At the reference parameter the leading coefficient is a complex structure that turns one
upwards. -/
theorem eastLead_sq {p₀ : P} {x : ℝ × ℝ} (hx : x ∈ strip) (v : Fin 1 → ℂ) :
    (∀ w, eastLead F χ (p₀, b₀) x ((p₀, b₀), v) (eastLead F χ (p₀, b₀) x ((p₀, b₀), v) w) = -w) ∧
      0 < (eastLead F χ (p₀, b₀) x ((p₀, b₀), v) (fun _ => 1) 0).im := by
  have hmem : v ∈ ball (0 : Fin 1 → ℂ) (‖v‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
  have hsq : ∀ y ∈ strip ∩ W, ∀ w ∈ ball (0 : Fin 1 → ℂ) (‖v‖ + 1), ∀ u,
      eastRaw F y ((p₀, b₀), w) (eastRaw F y ((p₀, b₀), w) u) = -u :=
    fun y hy w _ => (h.eastRaw_facts hy w).1
  have hpos : ∀ y ∈ strip ∩ W, ∀ w ∈ ball (0 : Fin 1 → ℂ) (‖v‖ + 1),
      0 < (eastRaw F y ((p₀, b₀), w) (fun _ => 1) 0).im :=
    fun y hy w _ => (h.eastRaw_facts hy w).2
  exact extendLead_sq h.cutoff.2.1 h.cutoff.2.2 hsq hpos hx hmem

end EastChartData

end BorderedFloer.Strips
