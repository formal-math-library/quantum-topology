/-
Bounds of functions on a wide strip with thin walls.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths

/-!
# Functions on a wide strip with thin walls

Let the walls of a wide strip stand in thin layers and move slowly. Then the operator on the strip
bounds the derivatives of functions in the time, and functions are small off `[0, 1] × ℝ`.

## Main results

* `FloerAnalysis.IsStripTest.memLp_value`: the values of the operator are square integrable.
* `FloerAnalysis.exists_stripTest_le`: **the bounds.**
-/

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace
open FurtherProofs.InstantonKnot (SquarePaths IsSlowWall wallField exists_norm_timeDeriv_le)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- The values of the operator on a wide strip, for both directions of the time, are square
integrable. -/
theorem IsStripTest.memLp_value {a : ℂ → EuclideanSpace ℂ (Fin d)} (ha : IsStripTest α β a)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (τ : ℝ) : MemLp (fun z =>
      τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)) 2 := by
  have hac := ha.contDiff.continuous
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Continuous fun z => τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 +
      wallField m c (z.re, z.im) (a z) := by fun_prop
  have h2 : Continuous fun z : ℂ => S (z.re, z.im) (a z) := by fun_prop
  refine ((h1.memLp_of_hasCompactSupport (ha.hasCompactSupport.mono' fun z hz => ?_)).add
    ((h2.memLp_of_hasCompactSupport (ha.hasCompactSupport.mono fun z hz hz' =>
      hz (by simp only [hz', map_zero]))).indicator (s := {z : ℂ | z.re ∈ Icc 0 1})
        (measurable_re measurableSet_Icc))).ae_eq (.of_forall fun z => ?_)
  · by_contra h
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h])
  · by_cases hz : z ∈ {z : ℂ | z.re ∈ Icc 0 1}
    · simp only [wideField, Pi.add_apply, add_apply, indicator_of_mem hz]
      abel
    · simp only [wideField, Pi.add_apply, add_apply, indicator_of_notMem hz, zero_apply]
      abel

/-- **Functions on a strip with thin walls**, for both directions of the time `τ = 1` and `τ = -1`:
their derivatives in the time are bounded by the operator on the strip, and they are small off
`[0, 1] × ℝ`. -/
theorem exists_stripTest_le (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ C, ∀ ε > 0, ∃ L₀ > 0, ∀ {r L α β τ : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {a : ℂ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A → τ * τ = 1 →
      IsStripTest α β a →
        let N (s : Set ℝ) (f : ℂ → EuclideanSpace ℂ (Fin d)) := √(∫ z in {z | z.re ∈ s}, ‖f z‖ ^ 2)
        let f (z : ℂ) := τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)
        N (Icc α β) (fun z => fderiv ℝ a z I) ≤ N (Icc α β) f + C * N (Icc α β) a ∧
          N (Icc α β \ Icc 0 1) a ≤ ε * (N (Icc α β) f + N (Icc α β) a) := by
  obtain ⟨C, h1⟩ := exists_norm_timeDeriv_le d hK hκ (A := A + 2) (by positivity)
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨L₀, hL₀, h1⟩ := h1 ε hε
  refine ⟨L₀, hL₀, ?_⟩
  intro r L α β τ B m m' c c' S a hr hL hα hβ hw hS hτ ha N f
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  obtain ⟨u, u', y, hu, hu', hy, hd, hG⟩ := ha.exists_path hαβ
  have h2 := isPlanePath_wideOperator (S := S) (m := m) (c := c) hα.2 hβ.1 hu hu' hy
  have hb (t : ℝ) : ‖pageStripTerm α β S t‖ ≤ A + 2 := by
    refine ((pageStripTerm α β S).norm_coe_le_norm t).trans
      ((BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
        (add_le_add hS ?_))
    rw [intervalMass, abs_of_pos (by have := sub_pos.2 hαβ; positivity),
      div_le_iff₀ (by linarith)]
    linarith [Real.pi_le_four, hα.2, hβ.1]
  have h3 := h1 hr hL hα hβ hw hb hd hG hτ
  extract_lets F at h3
  have hF : IsPlanePath f F := by
    filter_upwards [h2, hu', Lp.coeFn_add u' (y + fibreMul volume 2
      (sliceTerm α β (wallField m c) + pageStripTerm α β S) u), Lp.coeFn_add (τ • u') (y +
      fibreMul volume 2 (sliceTerm α β (wallField m c) + pageStripTerm α β S) u),
      Lp.coeFn_smul τ u'] with t k1 k2 k3 k4 k5
    rw [k3, Pi.add_apply] at k1
    rw [k4, Pi.add_apply, k5, Pi.smul_apply]
    set z := (y + fibreMul volume 2 (sliceTerm α β (wallField m c) + pageStripTerm α β S) u :
      SquarePaths (IntervalFunctions d α β)) t
    filter_upwards [k1, k2, Lp.coeFn_add (u' t) z, Lp.coeFn_add (τ • u' t) z,
      Lp.coeFn_smul τ (u' t)] with s g1 g2 g3 g4 g5
    rw [g3, Pi.add_apply, g2, wideOperator, ← sub_eq_zero] at g1
    rw [g4, Pi.add_apply, g5, Pi.smul_apply, g2, ← sub_eq_zero, ← g1]
    simp only [f]
    abel
  have hdc (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have h4 : IsPlanePath ({z : ℂ | z.re ∈ Icc 0 1}ᶜ.indicator a) (u -
      (changeInterval 0 1 α β).compLpL 2 volume ((changeInterval α β 0 1).compLpL 2 volume u)) := by
    set v := (changeInterval α β 0 1).compLpL 2 volume u
    filter_upwards [hu, Lp.coeFn_sub u ((changeInterval 0 1 α β).compLpL 2 volume v),
      (changeInterval 0 1 α β).coeFn_compLpL (p := 2) v,
      (changeInterval α β 0 1).coeFn_compLpL (p := 2) u] with t k1 k2 k3 k4
    rw [k2, Pi.sub_apply, k3, k4]
    have k5 := ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).1
      (coeFn_changeInterval (α := (0 : ℝ)) (β := 1) (u t))) (s := Icc α β)
    filter_upwards [k1, k5, ae_restrict_mem measurableSet_Icc,
      Lp.coeFn_sub (u t) (changeInterval 0 1 α β (changeInterval α β 0 1 (u t))),
      coeFn_changeInterval (changeInterval α β 0 1 (u t))] with s g1 g2 g3 g4 g5
    rw [g4, Pi.sub_apply, g5, g1]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hs, g2 hs, indicator_of_mem g3, g1, sub_self,
        indicator_of_notMem (s := {z : ℂ | z.re ∈ Icc 0 1}ᶜ) fun h => h hs]
    · rw [indicator_of_notMem hs, sub_zero, indicator_of_mem (by exact hs)]
  have hac := ha.contDiff.continuous.aestronglyMeasurable (μ := volume)
  rw [hu.norm_eq hac, hu'.norm_eq (hdc I).aestronglyMeasurable,
    hF.norm_eq (ha.memLp_value S m c τ).1,
    h4.norm_eq (hac.indicator (measurable_re measurableSet_Icc).compl)] at h3
  refine ⟨h3.1, h3.2.trans_eq' (congrArg _ ?_)⟩
  rw [sdiff_eq, show {z : ℂ | z.re ∈ Icc α β ∩ (Icc 0 1)ᶜ} =
    {z | z.re ∈ Icc α β} ∩ {z | z.re ∈ Icc 0 1}ᶜ from rfl,
    ← setIntegral_indicator (t := {z : ℂ | z.re ∈ Icc 0 1}ᶜ)
      (measurable_re measurableSet_Icc).compl]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ {z : ℂ | z.re ∈ Icc 0 1}ᶜ
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]

end FloerAnalysis
