/-
Exponentially decaying maps of class C¹ as sections of the strip.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decaying `C¹` maps as sections

A map of class `C¹` up to the edges of the strip that meets the boundary conditions and decays
exponentially together with its differential at both ends is a section of class `W^{1,p}`, with
jet given by the classical derivatives.  A pointwise convergent family of such maps with uniform
decay converges as sections, by dominated convergence.

## Main results

* `FloerAnalysis.TR.exists_section_of_decay`: the section of a decaying map.
* `FloerAnalysis.TR.jet_ae_eq`: the jet of a section with a representative of class `C¹`.
* `FloerAnalysis.TR.tendsto_section_of_dominated`: dominated convergence in the section space.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.TR

variable {p : ℝ≥0∞}

/-- An exponentially decaying function of the time is in `L^p` on the strip. -/
theorem memLp_exp_decay (hp : p ≠ 0) (hp' : p ≠ ∞) (K : ℝ) {k : ℝ} (hk : 0 < k) :
    MemLp (fun x : ℝ × ℝ => K * Real.exp (-k * |x.2|)) p (volume.restrict strip) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hline : Integrable (fun t : ℝ => |K| ^ p.toReal * Real.exp (-(k * p.toReal) * |t|)) := by
    refine Integrable.const_mul ?_ _
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_exp_mul_Iic (mul_pos hk hq) 0).congr_fun
        (fun t ht => by simp [abs_of_nonpos (show t ≤ 0 from ht)]) measurableSet_Iic
    · exact (exp_neg_integrableOn_Ioi 0 (mul_pos hk hq)).congr_fun
        (fun t ht => by simp [abs_of_pos (show (0 : ℝ) < t from ht)]) measurableSet_Ioi
  refine (integrable_norm_rpow_iff ?_ hp hp').1 ?_
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ => K * Real.exp (-k * |x.2|)).aestronglyMeasurable
  · have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
      isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
    have hμ : (volume : Measure (ℝ × ℝ)).restrict strip
        = ((volume : Measure ℝ).restrict (Icc 0 1)).prod volume := by
      rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ]
    refine (hline.comp_snd (μ := (volume : Measure ℝ).restrict (Icc 0 1))).congr
      (Eventually.of_forall fun x => ?_)
    show _ = ‖K * Real.exp (-k * |x.2|)‖ ^ p.toReal
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, Real.mul_rpow (abs_nonneg K) (Real.exp_pos _).le,
      ← Real.exp_mul]
    ring_nf

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The closed strip has unique derivatives. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

omit [FiniteDimensional ℝ V] in
/-- The two edges are null. -/
theorem restrict_interior_strip :
    (volume : Measure (ℝ × ℝ)).restrict (interior strip) = volume.restrict strip :=
  LP.restrict_interior_strip

/-- The classical jet of a map of class `C¹` up to the edges. -/
def classicalJet (f : ℝ × ℝ → V) (x : ℝ × ℝ) : V × V × V :=
  (f x, fderivWithin ℝ f strip x (1, 0), fderivWithin ℝ f strip x (0, 1))

omit [FiniteDimensional ℝ V] in
/-- The classical jet is continuous up to the edges. -/
theorem continuousOn_classicalJet {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f strip) :
    ContinuousOn (classicalJet f) strip :=
  have hd := hf.continuousOn_fderivWithin uniqueDiffOn_strip le_rfl
  hf.continuousOn.prodMk
    ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const))

/-- The classical derivatives are weak derivatives on the strip. -/
theorem hasWeakPartial_classical {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f strip) (v : ℝ × ℝ) :
    HasWeakPartial strip v f fun x => fderivWithin ℝ f strip x v := by
  refine (hasWeakPartial_fderiv (hf.mono interior_subset)).congr (EventuallyEq.refl _ _) ?_
  rw [← restrict_interior_strip]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)]

omit [FiniteDimensional ℝ V] in
/-- A bound on a map and its differential bounds the classical jet. -/
theorem norm_classicalJet_le {f : ℝ × ℝ → V} {x : ℝ × ℝ} {B : ℝ} (h₀ : ‖f x‖ ≤ B)
    (h₁ : ‖fderivWithin ℝ f strip x‖ ≤ B) : ‖classicalJet f x‖ ≤ B := by
  have h : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderivWithin ℝ f strip x v‖ ≤ B := fun v hv =>
    ((fderivWithin ℝ f strip x).le_of_opNorm_le h₁ v).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans h₁) hv)
  exact max_le h₀ (max_le (h (1, 0) (by simp [Prod.norm_def])) (h (0, 1) (by simp [Prod.norm_def])))

/-- The classical jet of a decaying map is in `L^p`. -/
theorem memLp_classicalJet (hp : p ≠ 0) (hp' : p ≠ ∞) {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f strip) {K k : ℝ} (hk : 0 < k)
    (hbd : ∀ x ∈ strip, ‖f x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ f strip x‖ ≤ K * Real.exp (-k * |x.2|)) :
    MemLp (classicalJet f) p (volume.restrict strip) := by
  have hm : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  refine (memLp_exp_decay hp hp' K hk).mono
    ((continuousOn_classicalJet hf).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  exact (norm_classicalJet_le (hbd x hx).1 (hbd x hx).2).trans (le_abs_self _)

variable {F₀ F₁ : ℝ → Submodule ℝ V}

/-- A map of class `C¹` on the closed strip with exponentially decaying jet and the right boundary
values is a section of class `W^{1,p}` with the classical jet. -/
theorem exists_section_of_decay [Fact (1 ≤ p)] (hp' : p ≠ ∞) {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f strip) (hb : ∀ t : ℝ, f (0, t) ∈ F₀ t ∧ f (1, t) ∈ F₁ t) {K k : ℝ}
    (hk : 0 < k) (hbd : ∀ x ∈ strip, ‖f x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ f strip x‖ ≤ K * Real.exp (-k * |x.2|)) :
    ∃ ξ : stripBoundarySpace F₀ F₁ p,
      ⇑(ξ.1 : Lp (V × V × V) p (volume.restrict strip)) =ᵐ[volume.restrict strip]
        classicalJet f := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hj := memLp_classicalJet hp hp' hf hk hbd
  have he := hj.coeFn_toLp
  refine ⟨⟨hj.toLp _, ⟨?_, ?_⟩, f, hf.continuousOn, he.mono fun x hx => congrArg Prod.fst hx, hb⟩,
    he⟩
  · exact (hasWeakPartial_classical hf (1, 0)).congr
      (he.mono fun x hx => (congrArg Prod.fst hx).symm)
      (he.mono fun x hx => (congrArg (fun j => j.2.1) hx).symm)
  · exact (hasWeakPartial_classical hf (0, 1)).congr
      (he.mono fun x hx => (congrArg Prod.fst hx).symm)
      (he.mono fun x hx => (congrArg (fun j => j.2.2) hx).symm)

/-- A section with a representative of class `C¹` and classical derivatives in `L^p` has the
classical jet: weak derivatives are unique. -/
theorem jet_ae_eq [Fact (1 ≤ p)] {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f strip)
    (hj : MemLp (classicalJet f) p (volume.restrict strip)) (ξ : stripBoundarySpace F₀ F₁ p)
    (he : (fun x => ((ξ.1 : Lp (V × V × V) p (volume.restrict strip)) x).1)
      =ᵐ[volume.restrict strip] f) :
    ⇑(ξ.1 : Lp (V × V × V) p (volume.restrict strip)) =ᵐ[volume.restrict strip] classicalJet f := by
  have hm := Lp.memLp (ξ.1 : Lp (V × V × V) p (volume.restrict strip))
  obtain ⟨⟨hs, ht⟩, -⟩ := ξ.2
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  have e₁ := (hs.congr he EventuallyEq.rfl).ae_eq (hasWeakPartial_classical hf (1, 0))
    (P₁.comp_memLp' hm) (P₁.comp_memLp' hj)
  have e₂ := (ht.congr he EventuallyEq.rfl).ae_eq (hasWeakPartial_classical hf (0, 1))
    (P₂.comp_memLp' hm) (P₂.comp_memLp' hj)
  change _ =ᵐ[volume.restrict (interior strip)] _ at e₁ e₂
  rw [restrict_interior_strip] at e₁ e₂
  filter_upwards [he, e₁, e₂] with x h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

/-- Sections given by decaying maps, with uniform decay, converge in `W^{1,p}` when the maps and
their differentials converge pointwise inside the strip. -/
theorem tendsto_section_of_dominated [Fact (1 ≤ p)] (hp' : p ≠ ∞) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → ℝ × ℝ → V} {g : ℝ × ℝ → V}
    (hg : ContDiffOn ℝ 1 g strip) {K k : ℝ} (hk : 0 < k)
    (hgbd : ∀ x ∈ strip, ‖g x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ g strip x‖ ≤ K * Real.exp (-k * |x.2|))
    (hf : ∀ᶠ i in l, ContDiffOn ℝ 1 (f i) strip ∧ ∀ x ∈ strip, ‖f i x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ (f i) strip x‖ ≤ K * Real.exp (-k * |x.2|))
    (hlim : ∀ x ∈ interior strip, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hlim' : ∀ x ∈ interior strip, Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (fderiv ℝ g x)))
    {ξ : ι → stripBoundarySpace F₀ F₁ p} {η : stripBoundarySpace F₀ F₁ p}
    (hξ : ∀ᶠ i in l, (fun x => (((ξ i).1 : Lp (V × V × V) p (volume.restrict strip)) x).1)
      =ᵐ[volume.restrict strip] f i)
    (hη : (fun x => ((η.1 : Lp (V × V × V) p (volume.restrict strip)) x).1)
      =ᵐ[volume.restrict strip] g) : Tendsto ξ l (𝓝 η) := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  have hgj := memLp_classicalJet hp hp' hg hk hgbd
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  set μ := (volume : Measure (ℝ × ℝ)).restrict strip
  refine Tendsto.congr' (f₁ := fun i => eLpNorm (classicalJet (f i) - classicalJet g) p μ) ?_ ?_
  · filter_upwards [hf, hξ] with i hi hξi
    exact eLpNorm_congr_ae ((jet_ae_eq hi.1 (memLp_classicalJet hp hp' hi.1 hk hi.2) _ hξi).sub
      (jet_ae_eq hg hgj _ hη)).symm
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  have h0 : Tendsto
      (fun i => ∫⁻ x, ‖(classicalJet (f i) - classicalJet g) x‖ₑ ^ p.toReal ∂μ) l (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂μ by simp]
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x => ‖2 * (K * Real.exp (-k * |x.2|))‖ₑ ^ p.toReal) ?_ ?_ ?_ ?_
    · filter_upwards [hf] with i hi
      exact (((continuousOn_classicalJet hi.1).sub
        (continuousOn_classicalJet hg)).aestronglyMeasurable hm).enorm.pow_const _
    · filter_upwards [hf] with i hi
      filter_upwards [ae_restrict_mem hm] with x hx
      refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
      calc ‖classicalJet (f i) x - classicalJet g x‖
          ≤ ‖classicalJet (f i) x‖ + ‖classicalJet g x‖ := norm_sub_le _ _
        _ ≤ K * Real.exp (-k * |x.2|) + K * Real.exp (-k * |x.2|) :=
            add_le_add (norm_classicalJet_le (hi.2 x hx).1 (hi.2 x hx).2)
              (norm_classicalJet_le (hgbd x hx).1 (hgbd x hx).2)
        _ = _ := by ring
    · have h := memLp_exp_decay hp hp' (2 * K) hk
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp' h.2
      refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) this)
      rw [mul_assoc]
    · rw [show μ = volume.restrict (interior strip) from restrict_interior_strip.symm]
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      have hn : strip ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
      have hj : Tendsto (fun i => classicalJet (f i) x) l (𝓝 (classicalJet g x)) := by
        simp only [classicalJet, fderivWithin_of_mem_nhds hn]
        have happ : ∀ v : ℝ × ℝ,
            Tendsto (fun i => fderiv ℝ (f i) x v) l (𝓝 (fderiv ℝ g x v)) := fun v =>
          ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp (hlim' x hx)
        exact (hlim x hx).prodMk_nhds ((happ _).prodMk_nhds (happ _))
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 hj).congr' EventuallyEq.rfl)
      have h2 : Tendsto (fun i => ‖(classicalJet (f i) - classicalJet g) x‖ₑ) l (𝓝 0) := by
        simpa [← ofReal_norm] using ENNReal.tendsto_ofReal this
      simpa [ENNReal.zero_rpow_of_pos hq, Function.comp_def] using
        ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp h2
  simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hq), one_div, Function.comp_def] using
    ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h0

end FloerAnalysis.TR
