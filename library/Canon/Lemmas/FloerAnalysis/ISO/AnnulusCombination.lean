/-
Integral combinations of the regions between graphs of mean zero in an annulus.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Combinations of graph regions of mean zero

In an annulus with coordinates `(θ, y)`, `θ` modulo `2π` and `|y| < 1`, the chain between the
core `y = 0` and the graph `y = v θ` has the multiplicity `graphWeight (v θ) y`.  If all the
graphs have mean zero, every combination of these chains that is nowhere negative vanishes: its
integral over a fibre is the same combination of the heights, so it has total integral zero.
In particular a non-zero combination takes both signs.  This is the admissibility inside the
annuli in which the curves of a short isotopy and their small translates lie.

## Main results

* `FloerAnalysis.sum_mul_graphWeight_eq_zero`: a nowhere negative combination vanishes off the
  graphs and the core.
* `FloerAnalysis.exists_sum_mul_graphWeight_pos_neg`: otherwise it takes both signs, on points
  off any given finite set of heights in the fibres.
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace FloerAnalysis

/-- The multiplicity at height `y` of the chain between the heights `0` and `v`: one between
them if `0 < v`, minus one if `v < 0`, zero outside. -/
noncomputable def graphWeight (v y : ℝ) : ℤ :=
  (if y < v then 1 else 0) - (if y < 0 then 1 else 0)

/-- The weight as the difference of two indicators. -/
theorem graphWeight_cast (v y : ℝ) : (graphWeight v y : ℝ) =
    (if y < v then 1 else 0) - (if y < 0 then 1 else 0) := by
  simp only [graphWeight]
  push_cast
  rfl

/-- The integral of the weight over a fibre is the height. -/
theorem integral_graphWeight {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ∫ y in (-1 : ℝ)..1, (graphWeight v y : ℝ) = v := by
  have key : ∀ u ∈ Ioo (-1 : ℝ) 1,
      IntervalIntegrable (fun y => if y < u then (1 : ℝ) else 0) volume (-1) 1 ∧
      ∫ y in (-1 : ℝ)..1, (if y < u then (1 : ℝ) else 0) = u + 1 := by
    intro u hu
    have h1 : ∀ y ∈ uIoo (-1 : ℝ) u, (if y < u then (1 : ℝ) else 0) = 1 := by
      intro y hy
      rw [uIoo_of_le hu.1.le] at hy
      simp [hy.2]
    have h2 : ∀ y ∈ uIoo u (1 : ℝ), (if y < u then (1 : ℝ) else 0) = 0 := by
      intro y hy
      rw [uIoo_of_le hu.2.le] at hy
      simp [hy.1.le.not_gt]
    have i1 : IntervalIntegrable (fun y => if y < u then (1 : ℝ) else 0) volume (-1) u :=
      (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo (fun y hy => (h1 y hy).symm)
    have i2 : IntervalIntegrable (fun y => if y < u then (1 : ℝ) else 0) volume u 1 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo (fun y hy => (h2 y hy).symm)
    refine ⟨i1.trans i2, ?_⟩
    rw [← integral_add_adjacent_intervals i1 i2, integral_congr_uIoo (g := fun _ => (1 : ℝ))
      (fun y hy => h1 y hy), integral_congr_uIoo (g := fun _ => (0 : ℝ)) (fun y hy => h2 y hy)]
    simp
  obtain ⟨iv, ev⟩ := key v hv
  obtain ⟨i0, e0⟩ := key 0 (by norm_num)
  simp only [graphWeight_cast]
  rw [integral_sub iv i0, ev, e0]
  ring

/-- The weight is integrable over every fibre. -/
theorem intervalIntegrable_graphWeight (v : ℝ) :
    IntervalIntegrable (fun y => (graphWeight v y : ℝ)) volume (-1) 1 := by
  have hone : ∀ u : ℝ, IntervalIntegrable (fun y => if y < u then (1 : ℝ) else 0) volume
      (-1) 1 := fun u => Antitone.intervalIntegrable fun a b hab => by
    by_cases hb : b < u
    · simp [hb, hab.trans_lt hb]
    · rw [if_neg hb]
      split_ifs <;> simp
  simp only [graphWeight_cast]
  exact (hone v).sub (hone 0)

/-- The weight is constant near a height other than `v` and `0`. -/
theorem eventually_graphWeight_eq {v y : ℝ} (hv : y ≠ v) (h0 : y ≠ 0) :
    ∀ᶠ z in 𝓝 y, graphWeight v z = graphWeight v y := by
  have key : ∀ u, y ≠ u → ∀ᶠ z in 𝓝 y, (z < u ↔ y < u) := by
    intro u hu
    rcases hu.lt_or_gt with h | h
    · filter_upwards [eventually_lt_nhds h] with z hz using iff_of_true hz h
    · filter_upwards [eventually_gt_nhds h] with z hz using iff_of_false hz.asymm h.asymm
  filter_upwards [key v hv, key 0 h0] with z h1 h2
  simp [graphWeight, h1, h2]

variable {ι : Type*} [Fintype ι]

/-- A combination of the chains between the core and graphs of mean zero that is nowhere negative
off finitely many heights in each fibre vanishes off the graphs and the core. -/
theorem sum_mul_graphWeight_eq_zero {f : ι → ℝ → ℝ} (hf : ∀ j, Continuous (f j))
    (hper : ∀ j, Function.Periodic (f j) (2 * Real.pi))
    (hmean : ∀ j, ∫ θ in (0 : ℝ)..2 * Real.pi, f j θ = 0)
    (hbd : ∀ j θ, f j θ ∈ Ioo (-1 : ℝ) 1) {c : ι → ℤ} {F : ℝ → Set ℝ}
    (hF : ∀ θ, (F θ).Finite)
    (hpos : ∀ θ, ∀ y ∈ Ioo (-1 : ℝ) 1, y ∉ F θ → 0 ≤ ∑ j, c j * graphWeight (f j θ) y)
    {θ y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hy0 : y ≠ 0) (hyf : ∀ j, y ≠ f j θ) :
    ∑ j, c j * graphWeight (f j θ) y = 0 := by
  set G : ℝ → ℝ → ℝ := fun θ y => ∑ j, (c j : ℝ) * (graphWeight (f j θ) y : ℝ) with hG
  have hGint : ∀ θ, IntervalIntegrable (G θ) volume (-1) 1 := by
    intro θ
    have h := IntervalIntegrable.sum Finset.univ fun j _ =>
      (intervalIntegrable_graphWeight (f j θ)).const_mul (c j : ℝ)
    simpa only [hG, Finset.sum_fn] using h
  have hint : ∀ θ, ∫ y in (-1 : ℝ)..1, G θ y = ∑ j, (c j : ℝ) * f j θ := by
    intro θ
    rw [hG]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => by
        rw [intervalIntegral.integral_const_mul, integral_graphWeight (hbd j θ)]
    · exact fun j _ => (intervalIntegrable_graphWeight (f j θ)).const_mul _
  have hae : ∀ θ, 0 ≤ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] G θ := by
    intro θ
    have hn : volume (F θ ∪ {1} : Set ℝ) = 0 := ((hF θ).union (finite_singleton 1)).measure_zero _
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.2 hn] with z hz hz'
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hz
    have h := hpos θ z ⟨hz'.1, lt_of_le_of_ne hz'.2 hz.2⟩ hz.1
    have : (0 : ℝ) ≤ ((∑ j, c j * graphWeight (f j θ) z : ℤ) : ℝ) := by exact_mod_cast h
    simpa [hG] using this
  have hsum : ∀ θ, ∑ j, (c j : ℝ) * f j θ = 0 := by
    have hnn : ∀ θ, 0 ≤ ∑ j, (c j : ℝ) * f j θ := fun θ => by
      rw [← hint θ]
      exact integral_nonneg_of_ae_restrict (by norm_num)
        ((ae_restrict_congr_set Ioc_ae_eq_Icc).1 (hae θ))
    have hcont : Continuous fun θ => ∑ j, (c j : ℝ) * f j θ :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)
    have hzero : ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ j, (c j : ℝ) * f j θ = 0 := by
      rw [intervalIntegral.integral_finsetSum (f := fun j θ => (c j : ℝ) * f j θ) fun j _ =>
        ((hf j).intervalIntegrable _ _).const_mul _]
      simp [intervalIntegral.integral_const_mul, hmean]
    have hper' : Function.Periodic (fun θ => ∑ j, (c j : ℝ) * f j θ) (2 * Real.pi) := fun θ =>
      Finset.sum_congr rfl fun j _ => by rw [hper j θ]
    intro θ
    obtain ⟨t, ht, e⟩ := hper'.exists_mem_Ico₀ Real.two_pi_pos θ
    rw [show ∑ j, (c j : ℝ) * f j θ = _ from e]
    by_contra hne
    exact (intervalIntegral.integral_pos Real.two_pi_pos hcont.continuousOn (fun u _ => hnn u)
      ⟨t, Ico_subset_Icc_self ht, lt_of_le_of_ne (hnn t) (Ne.symm hne)⟩).ne' hzero
  have hz : G θ =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num) (hae θ) (hGint θ)).1
      ((hint θ).trans (hsum θ))
  have hev : ∀ᶠ z in 𝓝 y, G θ z = G θ y := by
    have : ∀ᶠ z in 𝓝 y, ∀ j, graphWeight (f j θ) z = graphWeight (f j θ) y :=
      eventually_all.2 fun j => eventually_graphWeight_eq (hyf j) hy0
    filter_upwards [this] with z hz
    simp [hG, hz]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and (Ioo_mem_nhds hy.1 hy.2))
  have hG0 : G θ y = 0 := by
    by_contra hne
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff] at hz
    refine (Metric.measure_ball_pos volume y hε).ne' (measure_mono_null (fun z hz' => ?_) hz)
    obtain ⟨h1, h2⟩ := hball z hz'
    simp only [Pi.zero_apply, mem_ofPred_eq, Classical.not_imp]
    exact ⟨⟨h2.1, h2.2.le⟩, h1 ▸ hne⟩
  have : ((∑ j, c j * graphWeight (f j θ) y : ℤ) : ℝ) = 0 := by
    push_cast
    exact hG0
  exact_mod_cast this

/-- A combination of the chains between the core and graphs of mean zero that is not zero off
the graphs and the core takes both signs, at heights outside any given finite sets. -/
theorem exists_sum_mul_graphWeight_pos_neg {f : ι → ℝ → ℝ} (hf : ∀ j, Continuous (f j))
    (hper : ∀ j, Function.Periodic (f j) (2 * Real.pi))
    (hmean : ∀ j, ∫ θ in (0 : ℝ)..2 * Real.pi, f j θ = 0)
    (hbd : ∀ j θ, f j θ ∈ Ioo (-1 : ℝ) 1) {c : ι → ℤ} {F : ℝ → Set ℝ}
    (hF : ∀ θ, (F θ).Finite) {θ y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hy0 : y ≠ 0)
    (hyf : ∀ j, y ≠ f j θ) (hne : ∑ j, c j * graphWeight (f j θ) y ≠ 0) :
    (∃ t, ∃ z ∈ Ioo (-1 : ℝ) 1, z ∉ F t ∧ 0 < ∑ j, c j * graphWeight (f j t) z) ∧
      ∃ t, ∃ z ∈ Ioo (-1 : ℝ) 1, z ∉ F t ∧ ∑ j, c j * graphWeight (f j t) z < 0 := by
  constructor
  · by_contra h
    push Not at h
    refine hne ?_
    have h' := sum_mul_graphWeight_eq_zero hf hper hmean hbd (c := fun j => -c j) hF
      (fun t z hz hzF => by simpa using h t z hz hzF) hy hy0 hyf
    simpa using h'
  · by_contra h
    push Not at h
    exact hne (sum_mul_graphWeight_eq_zero hf hper hmean hbd hF h hy hy0 hyf)

end FloerAnalysis
