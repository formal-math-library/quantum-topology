import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The coefficients of a chart family as coefficients of a quasilinear map

A chart family along the strip that is exactly translation invariant beyond `R` at both ends and
constant there on the zero section gives coefficients in the sense of the quasilinear maps to
`L^p` on the strip.

## Main statements

* `FloerAnalysis.GLUB.exists_coefficients_of_chart`: those coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric MeasureTheory

noncomputable section

namespace FloerAnalysis.GLUB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G]

omit [FiniteDimensional ℝ E] in
/-- A function continuous on the closed strip times the closed ball, composed with a measurable
section with values in the ball, is measurable. -/
theorem aestronglyMeasurable_comp_strip {f : (ℝ × ℝ) × E → G} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall 0 r)) {x : ℝ × ℝ → E}
    (hx : AEStronglyMeasurable x (volume.restrict HeegaardFloer.strip))
    (hmem : ∀ᵐ q ∂volume.restrict HeegaardFloer.strip, x q ∈ closedBall (0 : E) r) :
    AEStronglyMeasurable (fun q => f (q, x q)) (volume.restrict HeegaardFloer.strip) := by
  set ret : (ℝ × ℝ) × E → (ℝ × ℝ) × E := fun q =>
    (((max 0 (min 1 q.1.1)), q.1.2), (r / max r ‖q.2‖) • q.2)
  have hne : ∀ v : E, max r ‖v‖ ≠ 0 := fun v => (hr.trans_le (le_max_left _ _)).ne'
  have hretc : Continuous ret := by
    refine (by fun_prop : Continuous fun q : (ℝ × ℝ) × E => ((max 0 (min 1 q.1.1)), q.1.2)).prodMk
      ((continuous_const.div (by fun_prop) fun q => hne _).smul continuous_snd)
  have hret : ∀ q, ret q ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r := fun q => by
    refine ⟨⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (hr.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  refine ((hf.comp_continuous hretc hret).comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk hx)).congr ?_
  filter_upwards [hmem, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ :
    MeasurableSet HeegaardFloer.strip)] with q hq hs
  rw [mem_closedBall_zero_iff] at hq
  simp only [ret, id_eq, Function.comp_apply]
  rw [min_eq_right hs.1.2, max_eq_right hs.1.1, max_eq_left hq, div_self hr.ne', one_smul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Φ : (ℝ × ℝ) × E → X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The coefficients of the equation in a chart family that is translation invariant beyond `R`
and whose zero section is constant there, as coefficients of a quasilinear map on the strip. -/
theorem exists_coefficients_of_chart (p : ℝ≥0∞) (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hsub : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r ⊆ V)
    (hpos : ∀ (q : (ℝ × ℝ) × E) (t : ℝ), q ∈ V → R < q.1.2 → R < t →
      ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2))
    (hneg : ∀ (q : (ℝ × ℝ) × E) (t : ℝ), q ∈ V → q.1.2 < -R → t < -R →
      ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)) {x y : X}
    (htop : ∀ q : ℝ × ℝ, (q, (0 : E)) ∈ V → R < q.2 → Φ (q, 0) = y)
    (hbot : ∀ q : ℝ × ℝ, (q, (0 : E)) ∈ V → q.2 < -R → Φ (q, 0) = x) :
    ∃ c : Coefficients (volume.restrict HeegaardFloer.strip) p E,
      c.radius = r ∧ (∀ q v, c.a q v = chartA Φ J (q, v)) ∧ (∀ q v, c.b q v = chartB Φ J (q, v)) ∧
      ContinuousOn (fun q : (ℝ × ℝ) × E => c.Da q.1 q.2)
        ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall 0 r) ∧
      ContinuousOn (fun q : (ℝ × ℝ) × E => c.Db q.1 q.2)
        ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall 0 r) := by
  have hset : V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ (univ : Set E) =
      V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} := by ext q; simp
  obtain ⟨ha, hb⟩ := contDiffOn_chartA_and_chartB hV hΦ hinv hJ
  rw [← hset] at ha hb
  have hR1 : 0 ≤ R + 1 := by linarith
  have hend : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → ∀ v ∈ closedBall (0 : E) r,
      chartA Φ J (q, v) = chartA Φ J (clampTime (R + 1) q, v) ∧
        chartB Φ J (q, v) = chartB Φ J (clampTime (R + 1) q, v) := fun q hq v hv =>
    chart_coefficients_eq_clamp_of_ends hR hV hΦ hpos hneg (hsub ⟨⟨hq, mem_univ _⟩, hv⟩)
  obtain ⟨Da, Ca, hCa, hDac, hDa⟩ :=
    exists_fibre_bounds hV ha hR1 hsub fun q hq v hv => (hend q hq v hv).1
  obtain ⟨Db, Cb, hCb, hDbc, hDb⟩ :=
    exists_fibre_bounds hV hb hR1 hsub fun q hq v hv => (hend q hq v hv).2
  have hstrip : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip,
      q.1 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ :
      MeasurableSet HeegaardFloer.strip)] with q hq using hq.1
  have hB : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r ⊆
      V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ := fun q hq => ⟨hsub hq, hq.1, mem_univ _⟩
  refine ⟨{
    a := fun q v => chartA Φ J (q, v)
    b := fun q v => chartB Φ J (q, v)
    Da := Da
    Db := Db
    radius := r
    bound := max Ca Cb
    radius_pos := hr
    bound_nonneg := le_max_of_le_left hCa
    ae_hasFDeriv_a := ?_
    ae_hasFDeriv_b := ?_
    ae_bound := ?_
    ae_lipschitz := ?_
    aestronglyMeasurable_comp := ?_
    memLp_b_zero := ?_ }, rfl, fun _ _ => rfl, fun _ _ => rfl, hDac, hDbc⟩
  · filter_upwards [hstrip] with q hq z hz using (hDa q hq z hz).1
  · filter_upwards [hstrip] with q hq z hz using (hDb q hq z hz).1
  · filter_upwards [hstrip] with q hq z hz
    exact ⟨(hDa q hq z hz).2.1.trans (le_max_left _ _),
      (hDa q hq z hz).2.2.1.trans (le_max_left _ _),
      (hDb q hq z hz).2.2.1.trans (le_max_right _ _)⟩
  · filter_upwards [hstrip] with q hq z hz z' hz'
    exact ⟨((hDa q hq z hz).2.2.2 z' hz').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      ((hDb q hq z hz).2.2.2 z' hz').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · intro x hx hmem
    exact ⟨aestronglyMeasurable_comp_strip hr (ha.continuousOn.mono hB) hx hmem,
      aestronglyMeasurable_comp_strip hr (hb.continuousOn.mono hB) hx hmem,
      aestronglyMeasurable_comp_strip (f := fun q => Da q.1 q.2) hr hDac hx hmem,
      aestronglyMeasurable_comp_strip (f := fun q => Db q.1 q.2) hr hDbc hx hmem⟩
  · set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)
    have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
    have hzero : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip,
        chartB Φ J (q, 0) = K.indicator (fun q => chartB Φ J (q, 0)) q := by
      filter_upwards [hstrip] with q hq
      by_cases hqK : q ∈ K
      · rw [indicator_of_mem hqK]
      rw [indicator_of_notMem hqK]
      have hq0 : (q, (0 : E)) ∈ V := hsub ⟨⟨hq, mem_univ _⟩, mem_closedBall_self hr.le⟩
      have hV₀ : IsOpen {q' : ℝ × ℝ | (q', (0 : E)) ∈ V} := hV.preimage (by fun_prop)
      have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q, 0) :=
        (hΦ.contMDiffAt (hV.mem_nhds
          (hsub ⟨⟨hq, mem_univ _⟩, mem_closedBall_self hr.le⟩))).mdifferentiableAt (by simp)
      rcases lt_or_ge R q.2 with h | h
      · exact chartB_eq_zero hmd <| Filter.mem_of_superset
          (((isOpen_lt continuous_const continuous_snd).inter hV₀).mem_nhds ⟨h, hq0⟩)
          fun q' hq' => htop q' hq'.2 hq'.1
      have hlt : q.2 < -(R + 1) := lt_of_not_ge fun hge => hqK ⟨hq, hge, by linarith⟩
      exact chartB_eq_zero hmd <| Filter.mem_of_superset
        (((isOpen_lt continuous_snd continuous_const).inter hV₀).mem_nhds
          ⟨show q.2 < -R by linarith, hq0⟩) fun q' hq' => hbot q' hq'.2 hq'.1
    refine (memLp_indicator_iff_restrict hK).2 ?_ |>.ae_eq (hzero.mono fun q h => h.symm)
    have hKvol : (volume : Measure (ℝ × ℝ)) K < ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have : IsFiniteMeasure
        (((volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip).restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt hKvol⟩
    refine MemLp.of_bound ((aestronglyMeasurable_comp_strip hr (hb.continuousOn.mono hB)
      (x := fun _ => (0 : E)) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => mem_closedBall_self hr.le)).restrict) Cb ?_
    filter_upwards [ae_restrict_of_ae hstrip] with q hq
    exact (hDb q hq 0 (mem_closedBall_self hr.le)).2.1

end FloerAnalysis.GLUB
