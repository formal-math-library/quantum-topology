import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Uniform bounds for coefficients that are translation invariant at the ends

A function of a point of the strip and of a vector that is smooth up to the edges and does not
depend on `t` for `|t| ≥ R` has a bounded fibre derivative that is Lipschitz in the vector,
uniformly on the strip.  This applies to the coefficients of the equation in a chart family that
is exactly constant at both ends.

## Main statements

* `FloerAnalysis.GLUB.exists_fibre_bounds`: the uniform bounds.
* `FloerAnalysis.GLUB.chart_coefficients_eq_clamp`: the coefficients of a chart family constant
  at the ends are constant at the ends.
-/

open scoped Manifold ContDiff Topology
open Set Metric ContinuousLinearMap

noncomputable section

namespace FloerAnalysis.GLUB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The point of the strip with `t` moved into `[-R, R]`. -/
def clampTime (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, max (-R) (min R p.2))

/-- Moving `t` into `[-R, R]` stays in the compact piece of the strip. -/
theorem clampTime_mem {R : ℝ} (hR : 0 ≤ R) {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    clampTime R p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R :=
  ⟨hp, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The derivative along the fibre of a function smooth within a set that contains the slice. -/
theorem hasFDerivWithinAt_slice {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : (ℝ × ℝ) × E → H} {S : Set ((ℝ × ℝ) × E)} (hk : ContDiffOn ℝ ∞ k S) {p : ℝ × ℝ}
    {B : Set E} (hB : ∀ w ∈ B, (p, w) ∈ S) {w : E} (hw : w ∈ B) :
    HasFDerivWithinAt (fun v => k (p, v))
      ((fderivWithin ℝ k S (p, w)).comp (inr ℝ (ℝ × ℝ) E)) B w :=
  ((hk.differentiableOn (by simp) _ (hB w hw)).hasFDerivWithinAt).comp w
    (hasFDerivAt_prodMk_right p w).hasFDerivWithinAt hB

/-- Uniform `C^2` bounds in the fibre for a function that is constant in `t` at both ends. -/
theorem exists_fibre_bounds [FiniteDimensional ℝ E] {f : (ℝ × ℝ) × E → G}
    {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ)) {r R : ℝ} (hR : 0 ≤ R)
    (hsub : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r ⊆ V)
    (hend : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → ∀ v ∈ closedBall (0 : E) r,
      f (p, v) = f (clampTime R p, v)) :
    ∃ (Df : ℝ × ℝ → E → E →L[ℝ] G) (C : ℝ), 0 ≤ C ∧
      ContinuousOn (fun q : (ℝ × ℝ) × E => Df q.1 q.2)
        ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall 0 r) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → ∀ v ∈ closedBall (0 : E) r,
        HasFDerivWithinAt (fun v => f (p, v)) (Df p v) (closedBall 0 r) v ∧
          ‖f (p, v)‖ ≤ C ∧ ‖Df p v‖ ≤ C ∧
          ∀ w ∈ closedBall (0 : E) r, ‖Df p v - Df p w‖ ≤ C * ‖v - w‖ := by
  set S := V ∩ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ (univ : Set E) with hS
  have hud : UniqueDiffOn ℝ S := by
    rw [hS, inter_comm]
    exact (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ).inter hV
  set g : (ℝ × ℝ) × E → E →L[ℝ] G := fun q => (fderivWithin ℝ f S q).comp (inr ℝ (ℝ × ℝ) E)
  have hg : ContDiffOn ℝ ∞ g S :=
    (hf.fderivWithin hud le_rfl).clm_comp contDiffOn_const
  set K := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ×ˢ closedBall (0 : E) r
  have hKs : K ⊆ S := fun q hq =>
    ⟨hsub ⟨⟨hq.1.1, mem_univ _⟩, hq.2⟩, ⟨hq.1.1, mem_univ _⟩, mem_univ _⟩
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKs)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKs)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_fderivWithin hud (by simp)).mono hKs)
  refine ⟨fun p v => g (clampTime R p, v), max (max C₀ C₁) (max C₂ 0),
    le_max_of_le_right (le_max_right _ _), ?_, ?_⟩
  · refine (hg.continuousOn.mono hKs).comp ?_ fun q hq => ⟨clampTime_mem hR hq.1.1, hq.2⟩
    unfold clampTime
    fun_prop
  intro p hp v hv
  have hmem : ∀ w ∈ closedBall (0 : E) r, ((clampTime R p, w) : (ℝ × ℝ) × E) ∈ K := fun w hw =>
    ⟨clampTime_mem hR hp, hw⟩
  have hsl : ∀ w ∈ closedBall (0 : E) r, ((clampTime R p, w) : (ℝ × ℝ) × E) ∈ S :=
    fun w hw => hKs (hmem w hw)
  refine ⟨(hasFDerivWithinAt_slice hf hsl hv).congr (fun w hw => hend p hp w hw) (hend p hp v hv), ?_,
    ((hC₁ _ (hmem v hv)).trans ((le_max_right C₀ C₁).trans (le_max_left _ _))), fun w hw => ?_⟩
  · rw [hend p hp v hv]
    exact (hC₀ _ (hmem v hv)).trans ((le_max_left C₀ C₁).trans (le_max_left _ _))
  · refine (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => hasFDerivWithinAt_slice hg hsl hz) (fun z hz => ?_) hw hv
    refine (opNorm_comp_le _ _).trans <| le_trans (mul_le_mul (hC₂ _ (hmem z hz)) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hC₂ _ (hmem z hz)))) ((mul_one C₂).trans_le
        ((le_max_left C₂ 0).trans (le_max_right _ _)))
    exact opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {Φ : (ℝ × ℝ) × E → X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A chart family that does not depend on `t` near `|t| ≥ R` has coefficients that do not
depend on `t` for `|t| ≥ R`. -/
theorem chart_coefficients_eq_clamp {R : ℝ} {p : ℝ × ℝ} {v : E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (clampTime R p, v))
    (hend : ∀ᶠ q in 𝓝 (p, v), Φ q = Φ (q.1 + (0, (clampTime R p).2 - p.2), q.2)) :
    chartA Φ J (p, v) = chartA Φ J (clampTime R p, v) ∧
      chartB Φ J (p, v) = chartB Φ J (clampTime R p, v) := by
  set τ := (clampTime R p).2 - p.2
  have hp : p + (0, τ) = clampTime R p := by simp [τ, clampTime, Prod.ext_iff]
  have h' : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ
      (((p, v) : (ℝ × ℝ) × E).1 + (0, τ), v) := by rwa [hp]
  have hA := chartA_congr_translate (J := J) h' hend
  have hB := chartB_congr_translate (J := J) h' hend
  simp only [hp] at hA hB
  exact ⟨hA, hB⟩

/-- A chart family that is exactly translation invariant beyond `R` at both ends has coefficients
that are constant in `t` beyond `R + 1`. -/
theorem chart_coefficients_eq_clamp_of_ends {R : ℝ} (hR : 0 ≤ R) {V : Set ((ℝ × ℝ) × E)}
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hpos : ∀ (q : (ℝ × ℝ) × E) (t : ℝ), q ∈ V → R < q.1.2 → R < t →
      ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2))
    (hneg : ∀ (q : (ℝ × ℝ) × E) (t : ℝ), q ∈ V → q.1.2 < -R → t < -R →
      ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2))
    {p : ℝ × ℝ} {v : E} (hpv : (p, v) ∈ V) :
    chartA Φ J (p, v) = chartA Φ J (clampTime (R + 1) p, v) ∧
      chartB Φ J (p, v) = chartB Φ J (clampTime (R + 1) p, v) := by
  rcases lt_or_ge (R + 1) p.2 with h | h
  · have hc : clampTime (R + 1) p = (p.1, R + 1) := by
      unfold clampTime; rw [min_eq_left h.le, max_eq_right (by linarith)]
    refine chart_coefficients_eq_clamp ((hΦ.contMDiffAt (hV.mem_nhds ?_)).mdifferentiableAt
      (by simp)) ?_
    · rw [hc]
      exact (hpos (p, v) (R + 1) hpv (by show R < p.2; linarith) (by linarith)).1
    · have hU : {q : (ℝ × ℝ) × E | q ∈ V ∧ R < q.1.2 ∧ R < q.1.2 + (R + 1 - p.2)} ∈ 𝓝 (p, v) := by
        refine IsOpen.mem_nhds (hV.inter ((isOpen_lt (f := fun _ : (ℝ × ℝ) × E => R)
          (g := fun q => q.1.2) continuous_const ?_).inter (isOpen_lt (f := fun _ : (ℝ × ℝ) × E => R)
          (g := fun q => q.1.2 + (R + 1 - p.2)) continuous_const ?_))) ⟨hpv, ?_, ?_⟩
        · fun_prop
        · fun_prop
        · show R < p.2; linarith
        · show R < p.2 + (R + 1 - p.2); linarith
      filter_upwards [hU] with q hq
      rw [hc, (hpos q (q.1.2 + (R + 1 - p.2)) hq.1 hq.2.1 hq.2.2).2]
      congr 2; simp [Prod.ext_iff]
  rcases lt_or_ge p.2 (-(R + 1)) with h' | h'
  · have hc : clampTime (R + 1) p = (p.1, -(R + 1)) := by
      unfold clampTime; rw [min_eq_right (by linarith : p.2 ≤ R + 1), max_eq_left h'.le]
    refine chart_coefficients_eq_clamp ((hΦ.contMDiffAt (hV.mem_nhds ?_)).mdifferentiableAt
      (by simp)) ?_
    · rw [hc]
      exact (hneg (p, v) (-(R + 1)) hpv (by show p.2 < -R; linarith) (by linarith)).1
    · have hU : {q : (ℝ × ℝ) × E | q ∈ V ∧ q.1.2 < -R ∧ q.1.2 + (-(R + 1) - p.2) < -R} ∈
          𝓝 (p, v) := by
        refine IsOpen.mem_nhds (hV.inter ((isOpen_lt (f := fun q : (ℝ × ℝ) × E => q.1.2)
          (g := fun _ => -R) ?_ continuous_const).inter
          (isOpen_lt (f := fun q : (ℝ × ℝ) × E => q.1.2 + (-(R + 1) - p.2))
          (g := fun _ => -R) ?_ continuous_const))) ⟨hpv, ?_, ?_⟩
        · fun_prop
        · fun_prop
        · show p.2 < -R; linarith
        · show p.2 + (-(R + 1) - p.2) < -R; linarith
      filter_upwards [hU] with q hq
      rw [hc, (hneg q (q.1.2 + (-(R + 1) - p.2)) hq.1 hq.2.1 hq.2.2).2]
      congr 2; simp [Prod.ext_iff]
  have : clampTime (R + 1) p = p := by unfold clampTime; rw [min_eq_right h, max_eq_right h']
  rw [this]
  exact ⟨rfl, rfl⟩

end FloerAnalysis.GLUB
