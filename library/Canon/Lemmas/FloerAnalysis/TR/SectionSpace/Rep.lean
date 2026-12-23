/-
The representative of a section as a bounded continuous function on the strip.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Values of sections

For `2 < p < ∞` a section of class `W^{1,p}` has a bounded continuous representative on the closed
strip, which depends on it linearly and continuously and tends to zero at both ends, uniformly in
`s`.

## Main results

* `FloerAnalysis.TR.repBounded`: the representative as a continuous linear map into the bounded
  continuous functions on the strip.
* `FloerAnalysis.TR.exists_norm_rep_le_of_large`: it tends to zero at the ends.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- The values of a section are bounded by its norm. -/
theorem exists_norm_rep_le (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : stripBoundarySpace F₀ F₁ p), ∀ x ∈ strip,
      ‖CR.rep ξ x‖ ≤ C * ‖ξ‖ := by
  obtain ⟨C, hC0, hC⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
  exact ⟨C, hC0, fun ξ =>
    (hC (CR.jet ξ) ξ.2.1 (CR.rep ξ) (CR.continuousOn_rep ξ) (CR.rep_ae_eq ξ)).1⟩

/-- The representative of a section as a bounded continuous function on the closed strip, linear
and continuous in the section. -/
def repBounded (hp : 2 < p) (hp' : p ≠ ∞) :
    stripBoundarySpace F₀ F₁ p →L[ℝ] strip →ᵇ (Fin d → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ξ => BoundedContinuousFunction.ofNormedAddCommGroup (fun x : strip => CR.rep ξ x)
        (continuousOn_iff_continuous_domRestrict.1 (CR.continuousOn_rep ξ))
        ((exists_norm_rep_le hp hp').choose * ‖ξ‖)
        fun x => (exists_norm_rep_le hp hp').choose_spec.2 ξ x x.2
      map_add' := fun ξ η =>
        BoundedContinuousFunction.ext fun x => congrFun (map_add CR.rep ξ η) (x : ℝ × ℝ)
      map_smul' := fun c ξ =>
        BoundedContinuousFunction.ext fun x => congrFun (map_smul CR.rep c ξ) (x : ℝ × ℝ) }
    (exists_norm_rep_le (F₀ := F₀) (F₁ := F₁) hp hp').choose fun ξ =>
      (BoundedContinuousFunction.norm_le (mul_nonneg (exists_norm_rep_le hp hp').choose_spec.1
        (norm_nonneg ξ))).2 fun x => (exists_norm_rep_le hp hp').choose_spec.2 ξ x x.2

/-- The value of `repBounded`. -/
@[simp]
theorem repBounded_apply (hp : 2 < p) (hp' : p ≠ ∞) (ξ : stripBoundarySpace F₀ F₁ p) (x : strip) :
    repBounded hp hp' ξ x = CR.rep ξ x :=
  rfl

/-- The values of a section tend to zero at both ends, uniformly in `s`. -/
theorem exists_norm_rep_le_of_large (hp : 2 < p) (hp' : p ≠ ∞) (ξ : stripBoundarySpace F₀ F₁ p)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ x ∈ strip, T ≤ |x.2| → ‖CR.rep ξ x‖ ≤ ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  obtain ⟨C, hC⟩ := LP.exists_bound_window_of_continuousOn_strip (V := Fin d → ℂ) hp hp'
  set j := CR.jet ξ
  set g₁ : ℝ × ℝ → Fin d → ℂ := fun x => (j x).2.1
  set g₂ : ℝ × ℝ → Fin d → ℂ := fun x => (j x).2.2
  have hm := Lp.memLp j
  have hu : MemLp (fun x => (j x).1) p (volume.restrict strip) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp_memLp' hm
  have h₁ : MemLp g₁ p (volume.restrict strip) :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hm
  have h₂ : MemLp g₂ p (volume.restrict strip) :=
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hm
  have he := CR.rep_ae_eq ξ
  have hwin := hC (CR.rep ξ) g₁ g₂ (CR.continuousOn_rep ξ) (hu.ae_eq he) h₁ h₂
    (ξ.2.1.1.congr he EventuallyEq.rfl) (ξ.2.1.2.congr he EventuallyEq.rfl)
  -- the norm of the jet beyond time `T` tends to zero
  have htail : Tendsto (fun T : ℝ => ∫⁻ x in {x : ℝ × ℝ | T ≤ |x.2|},
      ‖j x‖ₑ ^ p.toReal ∂volume.restrict strip) atTop (𝓝 0) := by
    have hms : ∀ T : ℝ, MeasurableSet {x : ℝ × ℝ | T ≤ |x.2|} := fun T =>
      measurableSet_le measurable_const (by fun_prop)
    simp only [← lintegral_indicator (hms _)]
    rw [show (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂(volume : Measure (ℝ × ℝ)).restrict strip by simp]
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖j x‖ₑ ^ p.toReal)
      (Eventually.of_forall fun T => ((Lp.aestronglyMeasurable j).enorm.pow_const _).indicator
        (hms T))
      (Eventually.of_forall fun T => Eventually.of_forall fun x => indicator_le_self _ _ x)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp' hm.2).ne
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop |x.2|] with T hT
    rw [indicator_of_notMem (show x ∉ {x : ℝ × ℝ | T ≤ |x.2|} from hT.not_ge)]
  have hpow : Tendsto (fun T : ℝ => (3 : ℝ≥0∞) * C * (∫⁻ x in {x : ℝ × ℝ | T ≤ |x.2|},
      ‖j x‖ₑ ^ p.toReal ∂volume.restrict strip) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp htail
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul h
      (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))
  obtain ⟨T, hT⟩ :=
    eventually_atTop.1 (hpow.eventually_lt_const (ENNReal.ofReal_pos.2 hε))
  refine ⟨|T| + 1, fun x hx hxT => ?_⟩
  obtain ⟨a, hxa, haT⟩ : ∃ a : ℝ, x.2 ∈ Icc a (a + 1) ∧ ∀ t ∈ Icc a (a + 1), T ≤ |t| := by
    have hT' := le_abs_self T
    rcases le_or_gt 0 x.2 with h | h
    · rw [abs_of_nonneg h] at hxT
      exact ⟨x.2, ⟨le_rfl, by linarith⟩, fun t ht =>
        (by linarith [ht.1] : T ≤ t).trans (le_abs_self t)⟩
    · rw [abs_of_neg h] at hxT
      exact ⟨x.2 - 1, ⟨by linarith, by linarith⟩, fun t ht =>
        (by linarith [ht.2] : T ≤ -t).trans (neg_le_abs t)⟩
  set W := Icc (0 : ℝ) 1 ×ˢ Icc a (a + 1) with hW
  have hWs : W ⊆ strip ∩ {x | T ≤ |x.2|} := fun y hy => ⟨⟨hy.1, trivial⟩, haT _ hy.2⟩
  have hle : volume.restrict W ≤
      ((volume : Measure (ℝ × ℝ)).restrict strip).restrict {x | T ≤ |x.2|} := by
    rw [Measure.restrict_restrict (measurableSet_le measurable_const (by fun_prop)), inter_comm]
    exact Measure.restrict_mono hWs le_rfl
  have hcomp : ∀ g : ℝ × ℝ → Fin d → ℂ, (∀ᵐ y ∂volume.restrict W, ‖g y‖ ≤ ‖j y‖) →
      eLpNorm g p (volume.restrict W) ≤ (∫⁻ x in {x : ℝ × ℝ | T ≤ |x.2|},
        ‖j x‖ₑ ^ p.toReal ∂volume.restrict strip) ^ (1 / p.toReal) := fun g hg => by
    refine (eLpNorm_mono_ae hg).trans ((eLpNorm_mono_measure _ hle).trans_eq ?_)
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp'
  have heW : ∀ᵐ y ∂volume.restrict W, (j y).1 = CR.rep ξ y :=
    ae_mono (Measure.restrict_mono (hWs.trans inter_subset_left) le_rfl) he
  have key := hwin a x ⟨hx.1, hxa⟩
  have hbound : ‖CR.rep ξ x‖ₑ ≤ 3 * C * (∫⁻ x in {x : ℝ × ℝ | T ≤ |x.2|},
      ‖j x‖ₑ ^ p.toReal ∂volume.restrict strip) ^ (1 / p.toReal) := by
    refine key.trans ((mul_le_mul' (le_refl (C : ℝ≥0∞)) (add_le_add (add_le_add
      (hcomp _ (heW.mono fun y hy => hy ▸ norm_fst_le (j y)))
      (hcomp g₁ (Eventually.of_forall fun y => (norm_fst_le _).trans (norm_snd_le (j y)))))
      (hcomp g₂ (Eventually.of_forall fun y => (norm_snd_le _).trans (norm_snd_le (j y)))))
      ).trans_eq ?_)
    ring
  have := hbound.trans (hT T le_rfl).le
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at this

end FloerAnalysis.TR
