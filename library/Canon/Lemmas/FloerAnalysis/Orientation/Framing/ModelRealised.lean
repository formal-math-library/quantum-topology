/-
The normal forms in their Banach spaces, and the continuity of shifts and evaluations there.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator

/-!
# The normal forms realised in `W^{1,p}` and `L^p`

The normal forms are realised by Fredholm operators from `W^{1,p}` to `L^p` that depend
continuously on the potential.  In these spaces a decaying right-hand side depends continuously on
a shift of time, and the evaluations depend continuously, in operator norm, on the point.

## Main results

* `FloerAnalysis.Orientation.modelRealisation`: the normal forms are realised.
* `FloerAnalysis.Orientation.continuous_targetEmb_stripShift`: shifts of right-hand sides.
* `FloerAnalysis.Orientation.continuous_evalAt`: the evaluations.
-/

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip stripTargets stripForms stripShift)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The normal forms are realised.** -/
theorem modelRealisation (hp : 2 < p) (hp' : p ≠ ⊤) :
    ModelRealisation (d := d) (stripRealisation hp hp')
      fun S => (TR.linOperator (fun _ => Gauge.mulI d) S :
        TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume) where
  realises _ _ _ ha hb hS := realises_modelOperator hp hp' ha hb hS
  isFredholm _ _ _ ha hb hS := (isFredholm_index_modelOperator hp hp' ha hb hS).1
  continuousOn K S a b _ _ hS hc := by
    refine continuousOn_linOperator_of_isSupContinuous (A := fun _ _ => Gauge.mulI d)
      (fun _ _ => continuousOn_const) (fun τ hτ => (hS τ hτ).contDiffOn.continuousOn)
      (fun τ hτ => ?_) (fun τ₀ _ ε hε => Eventually.of_forall fun τ x _ => ?_) hc
    · obtain ⟨C, -, hC⟩ := (hS τ hτ).hasUniformDerivBounds.exists_norm_le
      exact ⟨max ‖Gauge.mulI d‖ C, fun x hx =>
        ⟨le_max_left _ _, (hC () x hx).trans (le_max_right _ _)⟩⟩
    · simpa using hε.le

/-- A decaying map moves in time at a rate that decays. -/
theorem exists_norm_stripShift_sub_le {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) (T₀ : ℝ) :
    ∃ k > 0, ∃ K : ℝ, ∀ T, |T - T₀| ≤ 1 → ∀ x ∈ strip,
      ‖stripShift T f x - stripShift T₀ f x‖ ≤ |T - T₀| * (K * Real.exp (-k * |x.2|)) := by
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one hf
  refine ⟨k, hk, |K| * Real.exp (k * (1 + |T₀|)), fun T hT x hx => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ uIcc (x.2 - T₀) (x.2 - T) with hS
  have hsub : S ⊆ strip := fun q hq => ⟨hq.1, mem_univ _⟩
  have hbound : ∀ q ∈ S, ‖fderivWithin ℝ f strip q‖ ≤
      |K| * Real.exp (k * (1 + |T₀|)) * Real.exp (-k * |x.2|) := fun q hq => by
    refine ((hK q (hsub hq)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _))).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
    have h1 : |q.2 - (x.2 - T₀)| ≤ 1 := by
      refine le_trans (Set.abs_sub_left_of_mem_uIcc hq.2) ?_
      rwa [show x.2 - T - (x.2 - T₀) = -(T - T₀) by ring, abs_neg]
    have h2 : |x.2| ≤ |q.2| + (1 + |T₀|) := by
      have h4 : |x.2| ≤ |q.2 - (x.2 - T₀) - q.2| + |T₀| := by
        have := abs_add_le (x.2 - T₀) T₀
        rw [sub_add_cancel] at this
        rwa [show q.2 - (x.2 - T₀) - q.2 = -(x.2 - T₀) by ring, abs_neg]
      linarith [abs_sub (q.2 - (x.2 - T₀)) q.2]
    nlinarith
  have h := ((convex_Icc (0 : ℝ) 1).prod (convex_uIcc (x.2 - T₀) (x.2 - T))
    ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q hq => (((hf.2.1 q (hsub hq)).differentiableWithinAt
        (by simp)).hasFDerivWithinAt).mono hsub) hbound
      (show (x.1, x.2 - T₀) ∈ S from ⟨hx.1, left_mem_uIcc⟩)
      (show (x.1, x.2 - T) ∈ S from ⟨hx.1, right_mem_uIcc⟩)
  refine h.trans (le_of_eq ?_)
  rw [show ((x.1, x.2 - T) - (x.1, x.2 - T₀) : ℝ × ℝ) = (0, -(T - T₀)) by
    ext <;> simp, Prod.norm_def]
  simp only [norm_zero, Real.norm_eq_abs, abs_neg, max_eq_right (abs_nonneg (T - T₀))]
  ring

/-- **Shifts.**  A decaying right-hand side depends continuously in `L^p` on a shift of time. -/
theorem continuous_targetEmb_stripShift (hp' : p ≠ ⊤) (f : targetSubmodule d) :
    Continuous fun T : ℝ => targetEmb (d := d) (p := p) hp'
      ⟨stripShift T (f : ℝ × ℝ → Fin d → ℂ),
        stripShift_mem_stripTargets (f := (f : ℝ × ℝ → Fin d → ℂ)) T f.2⟩ := by
  refine continuous_iff_continuousAt.2 fun T₀ =>
    (tendsto_iff_norm_sub_tendsto_zero (E := Lp (Fin d → ℂ) p stripVolume)).2 ?_
  obtain ⟨k, hk, K, hK⟩ := exists_norm_stripShift_sub_le f.2 T₀
  have hg : MemLp (fun x : ℝ × ℝ => K * Real.exp (-k * |x.2|)) p stripVolume :=
    TR.memLp_exp_decay (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp' K hk
  refine squeeze_zero' (g := fun T => |T - T₀| * ‖(hg.toLp _ : Lp ℝ p stripVolume)‖)
    (Eventually.of_forall fun T => norm_nonneg _) ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds T₀ one_pos] with T hT
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub
        (targetEmb (p := p) hp' ⟨stripShift T (f : ℝ × ℝ → Fin d → ℂ),
          stripShift_mem_stripTargets (f := (f : ℝ × ℝ → Fin d → ℂ)) T f.2⟩)
        (targetEmb (p := p) hp' ⟨stripShift T₀ (f : ℝ × ℝ → Fin d → ℂ),
          stripShift_mem_stripTargets (f := (f : ℝ × ℝ → Fin d → ℂ)) T₀ f.2⟩),
      targetEmb_ae_eq (p := p) hp' ⟨stripShift T (f : ℝ × ℝ → Fin d → ℂ),
          stripShift_mem_stripTargets (f := (f : ℝ × ℝ → Fin d → ℂ)) T f.2⟩,
      targetEmb_ae_eq (p := p) hp' ⟨stripShift T₀ (f : ℝ × ℝ → Fin d → ℂ),
          stripShift_mem_stripTargets (f := (f : ℝ × ℝ → Fin d → ℂ)) T₀ f.2⟩,
      hg.coeFn_toLp, CR.ae_mem_strip] with x h₁ h₂ h₃ h₄ hx
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
    exact (hK T (by rwa [← Real.dist_eq]) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (abs_nonneg _))
  · refine (((continuous_id.sub continuous_const).abs).mul continuous_const).tendsto' _ _ ?_
    simp

/-- The evaluation at a point of a decaying section is its value. -/
theorem evalAt_sectionEmb (hp : 2 < p) (hp' : p ≠ ⊤) (x : strip) (u : sectionSubmodule d) :
    evalAt hp hp' x (sectionEmb (p := p) hp' u) = (u : ℝ × ℝ → Fin d → ℂ) x :=
  congrFun (rep_sectionEmb hp' u) x

/-- **Evaluations.**  The evaluation depends continuously, in operator norm, on the point. -/
theorem continuous_evalAt (hp : 2 < p) (hp' : p ≠ ⊤) :
    Continuous (evalAt (d := d) hp hp') := by
  have h := (CR.hasEquicontinuousReps (d := d) hp hp' (fun _ => CR.realSubspace d)
    fun _ => CR.realSubspace d).2
  refine (Metric.continuous_iff (α := strip)
    (β := TR.StripSections d p →L[ℝ] (Fin d → ℂ))).2 fun x ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  refine lt_of_le_of_lt ((dist_eq_norm (evalAt hp hp' y) (evalAt hp hp' x)).trans_le <|
    ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun w => ?_) (half_lt_self hε)
  exact hd w y y.2 x x.2 hy

end FloerAnalysis.Orientation
