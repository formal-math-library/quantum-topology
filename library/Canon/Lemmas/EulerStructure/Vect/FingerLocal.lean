/-
The change of the degree of a field when a zero is pushed across a disc.
-/
import Canon.Lemmas.EulerStructure.Vect.ChartPush
import Canon.Lemmas.EulerStructure.Vect.FramedDisc
import Canon.Lemmas.EulerStructure.Vect.Radial

/-!
# Pushing a radial zero across a disc

Near a radial zero `q` a field read in a chart is joined, by scaling, to `y ↦ y - q`.
This is what is needed to follow the pole degree of the field on an embedded disc while `q` is
pushed across it.

## Main results

* `EulerVect.continuousOn_chartField`, `EulerVect.exists_scaling`: the field read in a chart.
-/

open Set Metric Function Filter Asymptotics PoleDegree
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

/-- The differential of the chart turns a continuous family of tangent vectors into a continuous
family. -/
theorem continuousOn_chartDeriv_apply (hι : IsImmersion E3 ι) {X : Type*} [TopologicalSpace X]
    {S : Set X} {a : M} {p : X → M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : X → V →L[ℝ] E3} (hp : ContinuousOn p S) (hpS : MapsTo p S (extChartAt 𝓘(ℝ, E3) a).source)
    (hA : ContinuousOn (fun q => ambient ι (p q) ∘L A q) S) :
    ContinuousOn (fun q => chartDeriv a (p q) ∘L A q) S := by
  set c := extChartAt 𝓘(ℝ, E3) a
  set D : X → E3 →L[ℝ] W := fun q => fderiv ℝ (ι ∘ c.symm) (c (p q))
  have hD : ContinuousOn D S := (continuousOn_fderiv_chart hι.1 a).comp
    ((continuousOn_extChartAt a).comp hp hpS) fun q hq => c.map_source (hpS hq)
  have hfac : ∀ q ∈ S, ∀ v, ambient ι (p q) v = D q (chartDeriv a (p q) v) := fun q hq v =>
    mfderiv_eq_fderiv_comp_chartDeriv (hpS hq) (hι.1.mdifferentiableAt (by simp)) v
  have hinj : ∀ q ∈ S, Injective (D q) := fun q hq b b' h => by
    obtain ⟨v, rfl⟩ := (bijective_chartDeriv (hpS hq)).2 b
    obtain ⟨v', rfl⟩ := (bijective_chartDeriv (hpS hq)).2 b'
    rw [← hfac q hq, ← hfac q hq] at h
    rw [hι.injective_ambient _ h]
  refine ((continuousOn_pinv hD hinj).clm_comp hA).congr fun q hq => ?_
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [hfac q hq, pinv_apply (hinj q hq)]

/-- A vector field read in the chart at `a`. -/
def chartField (a : M) (u : M → E3) (y : E3) : E3 :=
  chartDeriv a ((extChartAt 𝓘(ℝ, E3) a).symm y) (u ((extChartAt 𝓘(ℝ, E3) a).symm y))

/-- A continuous field read in a chart is continuous. -/
theorem continuousOn_chartField (hι : IsImmersion E3 ι) {u : M → E3}
    (hu : Continuous fun x => ambient ι x (u x)) (a : M) :
    ContinuousOn (chartField a u) (extChartAt 𝓘(ℝ, E3) a).target := by
  set c := extChartAt 𝓘(ℝ, E3) a
  have h := continuousOn_chartDeriv_apply hι (X := E3) (V := ℝ) (a := a) (p := c.symm)
    (S := c.target) (A := fun y => ContinuousLinearMap.toSpanSingleton ℝ (u (c.symm y)))
    (continuousOn_extChartAt_symm a) (fun y hy => c.map_target hy) (by
      refine continuousOn_clm_apply.2 fun t => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        map_smul]
      exact (hu.comp_continuousOn (continuousOn_extChartAt_symm a)).const_smul t)
  refine (h.clm_apply (continuousOn_const (c := (1 : ℝ)))).congr fun y hy => ?_
  simp [chartField, c]

/-- **Scaling.**  A field with a radial zero at the point with coordinates `q` is joined to
`y ↦ y - q` on a convex set around `q`. -/
theorem exists_scaling (hι : IsImmersion E3 ι) {u : M → E3}
    (hu : Continuous fun x => ambient ι x (u x)) {a : M} {S : Set E3}
    (hS : S ⊆ (extChartAt 𝓘(ℝ, E3) a).target) (hSc : Convex ℝ S) {q : E3} (hqS : q ∈ S)
    (hr : IsRadialZero u ((extChartAt 𝓘(ℝ, E3) a).symm q))
    (h0 : ∀ y ∈ S, y ≠ q → u ((extChartAt 𝓘(ℝ, E3) a).symm y) ≠ 0) :
    ∃ U : ℝ → E3 → E3, ContinuousOn (fun p : ℝ × E3 => U p.1 p.2) (Icc 0 1 ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, y ≠ q → U t y ≠ 0) ∧
      ∀ y ∈ S, U 0 y = chartField a u y ∧ U 1 y = y - q := by
  set c := extChartAt 𝓘(ℝ, E3) a
  set g : E3 → E3 := chartField a u
  have hqt : q ∈ c.target := hS hqS
  have hlit : (fun y => g y - (y - q)) =o[𝓝 q] fun y => y - q := by
    have h := hr.chart (c.map_target hqt)
    have ht : Tendsto c.symm (𝓝 q) (𝓝 (c.symm q)) :=
      (continuousOn_extChartAt_symm a).continuousAt ((isOpen_extChartAt_target a).mem_nhds hqt)
    refine (h.comp_tendsto ht).congr' ?_ ?_ <;>
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E3)) a).mem_nhds hqt] with y hy <;>
      simp only [comp_apply, g, chartField] <;> rw [c.right_inv hy, c.right_inv hqt]
  have hgq : g q = 0 := by
    have := (hlit.def one_pos).self_of_nhds
    simpa using this
  set η : E3 → E3 := fun v => ‖v‖⁻¹ • (g (q + v) - v) with hη
  have hη0 : η 0 = 0 := by simp [hη]
  have hgc : ContinuousOn g c.target := continuousOn_chartField hι hu a
  have hηc : ∀ v, q + v ∈ c.target → ContinuousAt η v := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [ContinuousAt, hη0]
      have h1 : Tendsto (fun w : E3 => q + w) (𝓝 0) (𝓝 q) := by
        simpa using (continuous_const_add q).tendsto (0 : E3)
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have h2 := (hlit.comp_tendsto h1).norm_norm.tendsto_div_nhds_zero
      refine h2.congr fun w => ?_
      simp [hη, norm_smul, div_eq_inv_mul]
    · exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv0)).smul
        (((hgc.continuousAt ((isOpen_extChartAt_target a).mem_nhds hv)).comp
          (continuous_const_add q).continuousAt).sub continuousAt_id)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, q + (1 - t) • (y - q) ∈ S := fun t ht y hy =>
    hSc.add_smul_sub_mem hqS hy ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t y => (y - q) + ‖y - q‖ • η ((1 - t) • (y - q)), ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · refine (continuousOn_snd.sub continuousOn_const).add ?_
    refine ((continuousOn_snd.sub continuousOn_const).norm).smul fun p hp => ?_
    exact (ContinuousAt.comp (g := η) (f := fun p : ℝ × E3 => (1 - p.1) • (p.2 - q))
      (hηc _ (hS (hseg p.1 hp.1 p.2 hp.2))) (by fun_prop)).continuousWithinAt
  · intro t ht y hy hyq
    rcases eq_or_ne t 1 with rfl | ht1
    · simpa [hη0] using sub_ne_zero.2 hyq
    have hs : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht.2 ht1)
    have hn : ‖y - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyq)
    have he : (y - q) + ‖y - q‖ • η ((1 - t) • (y - q)) =
        (1 - t)⁻¹ • g (q + (1 - t) • (y - q)) := by
      simp only [hη, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
      rw [show ‖y - q‖ * ((1 - t) * ‖y - q‖)⁻¹ = (1 - t)⁻¹ by field_simp, smul_sub, smul_smul,
        inv_mul_cancel₀ hs.ne', one_smul]
      abel
    show (y - q) + ‖y - q‖ • η ((1 - t) • (y - q)) ≠ 0
    rw [he, smul_ne_zero_iff]
    have hy' : q + (1 - t) • (y - q) ≠ q := by
      simp [hs.ne', sub_ne_zero.2 hyq]
    refine ⟨inv_ne_zero hs.ne', fun h => h0 _ (hseg t ht y hy) hy' ?_⟩
    have hb := bijective_chartDeriv (c.map_target (hS (hseg t ht y hy)))
    exact (map_eq_zero_iff _ hb.injective).1 h
  · rcases eq_or_ne y q with rfl | hyq
    · simp [hgq, g]
    · have hn : ‖y - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyq)
      simp only [sub_zero, one_smul, hη, smul_smul, mul_inv_cancel₀ hn, add_sub_cancel]
  · simp [hη0]

end EulerVect
