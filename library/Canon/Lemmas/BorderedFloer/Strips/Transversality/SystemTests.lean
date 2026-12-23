/-
Test maps of one chart as classes of a system of transfers.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.Operator
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing

/-!
# Test maps in a system

A test map of one chart gives a class of the glued space, and where two charts overlap the class
of a test map of one is that of its transport to the other.  So a functional on the glued space
gives functionals on the test maps of the charts that have the same zeros at corresponding points.

## Main definitions

* `BorderedFloer.Strips.Linear.testValue`: the class of a test map.

## Main results

* `BorderedFloer.Strips.Linear.GluingSystem.vanishesNear_of_field`: corresponding zeros.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- A test map read on the strip is in every `L^p`. -/
theorem memLp_testValue {Ω : Set ℂ} (f : continuousTests (Fin d → ℂ) Ω) :
    MemLp (fun x => (f : ℂ → Fin d → ℂ) (Complex.equivRealProdCLM.symm x)) p
        (volume.restrict strip) :=
  (f.2.1.comp Complex.equivRealProdCLM.symm.continuous).memLp_of_hasCompactSupport
    (f.2.2.1.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph)

variable (p) in
/-- The class on the strip of a test map of the plane. -/
def testValue (Ω : Set ℂ) :
    continuousTests (Fin d → ℂ) Ω →ₗ[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) where
  toFun f := (memLp_testValue f).toLp _
  map_add' f g := MemLp.toLp_add (memLp_testValue f) (memLp_testValue g)
  map_smul' c f := MemLp.toLp_const_smul c (memLp_testValue f)

omit [Fact (1 ≤ p)] in
/-- The values of the class. -/
theorem coeFn_testValue {Ω : Set ℂ} (f : continuousTests (Fin d → ℂ) Ω) :
    testValue p Ω f =ᵐ[volume.restrict strip] fun x => (f : ℂ → Fin d → ℂ)
        (Complex.equivRealProdCLM.symm x) :=
  MemLp.coeFn_toLp (memLp_testValue f)

omit [Fact (1 ≤ p)] in
/-- The class is bounded by the norm of the test map in the plane. -/
theorem norm_testValue_le {Ω : Set ℂ} (f : continuousTests (Fin d → ℂ) Ω) :
    ‖testValue p Ω f‖ ≤ (eLpNorm (f : ℂ → Fin d → ℂ) p volume).toReal := by
  have hfin : eLpNorm (f : ℂ → Fin d → ℂ) p volume < ⊤ :=
    (f.2.1.memLp_of_hasCompactSupport (μ := volume) f.2.2.1).eLpNorm_lt_top
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_testValue f)]
  refine ENNReal.toReal_mono hfin.ne ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
  exact (eLpNorm_comp_measurePreserving (μ := (volume : Measure (ℝ × ℝ)))
    f.2.1.aestronglyMeasurable (Complex.volume_preserving_equiv_real_prod.symm _)).le

namespace GluingSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S' : GluingSystem ι d}

/-- **Corresponding zeros.**  Where a field `M` along a change of coordinates `T` to the chart `j`
makes the gluing from `j` that from `i`, a functional on the glued classes that kills the test maps
near a point of the chart `i` kills those near its image. -/
theorem vanishesNear_of_field (hp : p ≠ ⊤)
    (Λ : (ι → Lp (Fin d → ℂ) p (volume.restrict strip)) →ₗ[ℝ] ℝ) {Ω : ι → Set ℂ}
    {l : ∀ i, continuousTests (Fin d → ℂ) (Ω i) →ₗ[ℝ] ℝ}
    (hl : ∀ i f, l i f = Λ (combineValue S'.glue p (Pi.single i (testValue p (Ω i) f))))
    {i j : ι} {T : OpenPartialHomeomorph ℂ ℂ} (hT : T.source ⊆ Ω i)
    {M : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : ContinuousOn M T.source)
    (hfield : ∀ k, ∀ x ∈ strip, ∀ η : ℂ → Fin d → ℂ, (∀ w, w ∉ T.target → η w = 0) →
      (S'.glue k j).mult x (η (Complex.equivRealProdCLM.symm (holoMap (S'.glue k j).map x))) =
        (S'.glue k i).mult x
          (T.source.indicator (fun w => M w (η (T w)))
              (Complex.equivRealProdCLM.symm (holoMap (S'.glue k i).map x))))
    {z : ℂ} (hz : z ∈ T.source) (h : VanishesNear (l i) z) : VanishesNear (l j) (T z) := by
  obtain ⟨δ, hδ, hzero⟩ := h
  have hpre : T '' (Metric.ball z δ ∩ T.source) ∈ 𝓝 (T z) := by
    rw [← T.map_nhds_eq hz]
    exact image_mem_map (inter_mem (Metric.ball_mem_nhds z hδ) (T.open_source.mem_nhds hz))
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
  refine ⟨ε, hε, fun f hf => ?_⟩
  set η := (f : ℂ → Fin d → ℂ)
  have hη : ∀ w, w ∉ T.target → η w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport fun h' => by
    obtain ⟨w', hw', rfl⟩ := hsub (hf h')
    exact hw (T.map_source hw'.2)
  set g := T.source.indicator fun w => M w (η (T w))
  have hgs : Function.support g ⊆ T.symm '' tsupport η := fun w hw => by
    have hwT : w ∈ T.source := mem_of_indicator_ne_zero hw
    refine ⟨T w, subset_closure fun h0 => hw ?_, T.left_inv hwT⟩
    simp [g, indicator_of_mem hwT, h0]
  have htgt : tsupport η ⊆ T.target := fun w hw => by
    obtain ⟨w', hw', rfl⟩ := hsub (hf hw)
    exact T.map_source hw'.2
  have hK : IsCompact (T.symm '' tsupport η) :=
    f.2.2.1.image_of_continuousOn (T.continuousOn_symm.mono htgt)
  have hts : tsupport g ⊆ T.symm '' tsupport η := closure_minimal hgs hK.isClosed
  have hKs : T.symm '' tsupport η ⊆ T.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact T.map_target (htgt hw)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w ∈ T.source
    · refine ((hM.continuousAt (T.open_source.mem_nhds hw)).clm_apply
        (f.2.1.continuousAt.comp (T.continuousAt hw))).congr ?_
      filter_upwards [T.open_source.mem_nhds hw] with y hy
      simp [g, η, indicator_of_mem hy]
    · exact continuousAt_const.congr ((notMem_tsupport_iff_eventuallyEq.1
        fun h' => hw (hKs (hts h'))).symm)
  let f' : continuousTests (Fin d → ℂ) (Ω i) :=
    ⟨g, hgc, hK.of_isClosed_subset (isClosed_tsupport _) hts, (hts.trans hKs).trans hT⟩
  have hf' : l i f' = 0 := by
    refine hzero f' (hts.trans ?_)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', rfl⟩ := hsub (hf hw)
    rw [T.left_inv hw'.2]
    exact Metric.ball_subset_closedBall hw'.1
  rw [← hf', hl, hl]
  refine congrArg Λ (funext fun k => Lp.ext ?_)
  filter_upwards [coeFn_combineValue hp S'.glue (Pi.single j (testValue p (Ω j) f)) k,
    coeFn_combineValue hp S'.glue (Pi.single i (testValue p (Ω i) f')) k,
    (S'.glue k j).ae_mult_comp (coeFn_testValue f),
    (S'.glue k i).ae_mult_comp (coeFn_testValue f'),
    ae_all_iff.2 fun i => (S'.glue k i).ae_mult_comp
      (Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)),
    ae_restrict_mem CR.measurableSet_strip] with x h1 h2 h3 h4 h5 hx
  rw [h1, h2, Finset.sum_eq_single j, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Pi.single_eq_same, h3, h4]
    exact hfield k x hx η hη
  all_goals first
    | (intro i' _ hi'; rw [Pi.single_eq_of_ne hi', h5 i']; exact map_zero _)
    | simp

end GluingSystem

end BorderedFloer.Strips.Linear
