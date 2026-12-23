import Canon.Lemmas.Analysis.HybridBandInward
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Collars of arcs in the boundary of a convex set

Let `C` be a convex set of a real normed space with an interior point `p`, and `γ` an embedded
smooth arc on an interval `[c, d]`, `c < d`, with nowhere vanishing velocity, which lies in `C`
and does not meet the interior of `C`.  The cone over the arc with apex `p`, cut near the arc,

`G (s, t) = γ t + (s * σ) • (p - γ t)`, `0 ≤ s ≤ 1`, `c ≤ t ≤ d`,

is a collar of the arc in `C`: for small `σ > 0` it stays in a given neighbourhood of the arc, it
is smooth, injective and immersed, it meets the complement of the interior of `C` exactly in the
arc `s = 0`, and it leaves the arc toward the interior.  The immersion at `s = 0` is the fact
that the tangent line of the arc misses the interior
(`HybridBand.add_smul_notMem_interior`).

## Main result

* `Convex.exists_collar_of_boundary_arc`: the collar exists inside every open set containing
  the arc.
-/

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A boundary arc of a convex set has a collar.**  Let `C` be a convex set with an interior
point and `γ` a smooth arc on `[c, d]`, `c < d`, with nowhere vanishing velocity, which is
injective, lies in `C` and does not meet the interior of `C`.  Then in every open set `O`
containing the arc there is a smooth map `G` of the rectangle `[0, 1] × [c, d]` into `O ∩ C`
which is `γ` for `s = 0`, sends the points with `s > 0` to interior points of `C`, is injective
and immersed, and whose velocity in `s` at `s = 0` leads from the arc to an interior point. -/
theorem Convex.exists_collar_of_boundary_arc {C : Set E} (hC : Convex ℝ C) {p : E}
    (hp : p ∈ interior C) {γ : ℝ → E} {c d : ℝ} (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hγ' : ∀ t ∈ Icc c d, derivWithin γ (Icc c d) t ≠ 0)
    (hinj : InjOn γ (Icc c d)) (hmem : ∀ t ∈ Icc c d, γ t ∈ C)
    (hbd : ∀ t ∈ Icc c d, γ t ∉ interior C) {O : Set E} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc c d, γ t ∈ O) :
    ∃ G : ℝ × ℝ → E, ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ Icc c d) ∧
      (∀ t ∈ Icc c d, G (0, t) = γ t) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d, G q ∈ O ∧ G q ∈ C) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1 ×ˢ Icc c d, G q ∈ interior C) ∧
      InjOn G (Icc 0 1 ×ˢ Icc c d) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d,
        Function.Injective (fderivWithin ℝ G (Icc 0 1 ×ˢ Icc c d) q)) ∧
      ∀ t ∈ Icc c d,
        G (0, t) + fderivWithin ℝ G (Icc 0 1 ×ˢ Icc c d) (0, t) (1, 0) ∈ interior C := by
  -- the depth of the collar
  have hK : IsCompact (γ '' Icc c d) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO
    (by rintro _ ⟨t, ht, rfl⟩; exact hγO t ht)
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc c d, ‖p - γ t‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.sub hγ.continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (left_mem_Icc.2 hcd.le))
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min (1 / 2) (δ / (2 * (M + 1))) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact lt_min (by norm_num) (by positivity)
  have hσ1 : σ ≤ 1 / 2 := by rw [hσ]; exact min_le_left _ _
  have hσM : σ * M < δ := by
    have h1 : σ ≤ δ / (2 * (M + 1)) := by rw [hσ]; exact min_le_right _ _
    have h2 : σ * (2 * (M + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  have hlam : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ s * σ ∧ s * σ ≤ σ := fun s hs =>
    ⟨mul_nonneg hs.1 hσ0.le, by nlinarith [hs.2]⟩
  -- a point of the cone deeper than a point of the arc is not that point
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc c d, s < s' →
      γ t + (s * σ) • (p - γ t) ≠ γ t' + (s' * σ) • (p - γ t') := by
    intro s hs t ht s' hs' t' ht' hss h
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (1 - s * σ)⁻¹ := ⟨_, rfl⟩
    have h1 : 0 < 1 - s * σ := by linarith [(hlam s hs).2]
    have hν0 : 0 < ν := by rw [hν]; positivity
    have hν1 : ν * (1 - s * σ) = 1 := by rw [hν]; exact inv_mul_cancel₀ h1.ne'
    have hμ0 : 0 < ν * (s' * σ - s * σ) := mul_pos hν0 (by nlinarith)
    have hμ1 : ν * (s' * σ - s * σ) ≤ 1 := by
      rw [← hν1]
      exact mul_le_mul_of_nonneg_left (by linarith [(hlam s' hs').2]) hν0.le
    have hkey : γ t = γ t' + (ν * (s' * σ - s * σ)) • (p - γ t') := by
      linear_combination (norm := module) ν • h - hν1 • (γ t - γ t')
    have hint := hC.add_smul_sub_mem_interior (hmem t' ht') hp ⟨hμ0, hμ1⟩
    rw [← hkey] at hint
    exact hbd t ht hint
  -- the derivative of the cone
  have hrect : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc c d) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) (uniqueDiffOn_Icc hcd)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, ∀ a b : ℝ,
      fderivWithin ℝ (fun q : ℝ × ℝ => γ q.2 + (q.1 * σ) • (p - γ q.2)) (Icc 0 1 ×ˢ Icc c d)
        (s, t) (a, b) = (a * σ) • (p - γ t) + (b * (1 - s * σ)) • derivWithin γ (Icc c d) t := by
    intro s hs t ht a b
    have hγt : HasDerivWithinAt γ (derivWithin γ (Icc c d) t) (Icc c d) t :=
      (hγ.differentiableOn (by simp) t ht).hasDerivWithinAt
    have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ => γ q.2) _ (Icc 0 1 ×ˢ Icc c d) (s, t) :=
      hγt.hasFDerivWithinAt.comp (s, t) hasFDerivWithinAt_snd fun q hq => hq.2
    have h0 : HasFDerivWithinAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (Icc 0 1 ×ˢ Icc c d) (s, t) := hasFDerivWithinAt_fst
    have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1 * σ) _ (Icc 0 1 ×ˢ Icc c d) (s, t) :=
      h0.mul_const σ
    have hD : HasFDerivWithinAt (fun q : ℝ × ℝ => γ q.2 + (q.1 * σ) • (p - γ q.2)) _
        (Icc 0 1 ×ˢ Icc c d) (s, t) :=
      h2.add (h1.smul ((hasFDerivWithinAt_const p (s, t) _).sub h2))
    rw [hD.fderivWithin (hrect _ ⟨hs, ht⟩)]
    simp only [zero_sub, smul_neg, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, neg_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    module
  refine ⟨fun q => γ q.2 + (q.1 * σ) • (p - γ q.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.2) (Icc 0 1 ×ˢ Icc c d) :=
      hγ.comp contDiff_snd.contDiffOn fun q hq => hq.2
    exact h2.add (((contDiff_fst.mul contDiff_const).contDiffOn).smul (contDiffOn_const.sub h2))
  · intro t _
    simp only [zero_mul, zero_smul, add_zero]
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    refine ⟨hδO (Metric.mem_thickening_iff.2 ⟨γ t, mem_image_of_mem γ ht, ?_⟩),
      hC.add_smul_sub_mem (hmem t ht) (interior_subset hp)
        ⟨(hlam s hs).1, by linarith [(hlam s hs).2]⟩⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hlam s hs).1]
    calc s * σ * ‖p - γ t‖ ≤ σ * M :=
          mul_le_mul (hlam s hs).2 (hM t ht) (norm_nonneg _) hσ0.le
      _ < δ := hσM
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact hC.add_smul_sub_mem_interior (hmem t ht) hp
      ⟨mul_pos hs.1 hσ0, by linarith [(hlam s ⟨hs.1.le, hs.2⟩).2]⟩
  · rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
    rcases lt_trichotomy s s' with hlt | rfl | hgt
    · exact absurd h (key s hs t ht s' hs' t' ht' hlt)
    · have h1 : 0 < 1 - s * σ := by linarith [(hlam s hs).2]
      have h2 : (1 - s * σ) • (γ t - γ t') = 0 := by
        linear_combination (norm := module) h
      exact Prod.ext rfl (hinj ht ht' (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left h1.ne')))
    · exact absurd h.symm (key s' hs' t' ht' s hs t ht hgt)
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, b⟩ h0
    rw [hder s hs t ht] at h0
    have hγt : HasDerivWithinAt γ (derivWithin γ (Icc c d) t) (Icc c d) t :=
      (hγ.differentiableOn (by simp) t ht).hasDerivWithinAt
    have ha : a = 0 := by
      by_contra ha
      obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (a * σ)⁻¹ := ⟨_, rfl⟩
      have hν1 : ν * (a * σ) = 1 := by rw [hν]; exact inv_mul_cancel₀ (mul_ne_zero ha hσ0.ne')
      have hp' : γ t + (-ν * (b * (1 - s * σ))) • derivWithin γ (Icc c d) t = p := by
        linear_combination (norm := module) (-ν) • h0 + hν1 • (p - γ t)
      exact HybridBand.add_smul_notMem_interior hC hcd ht
        (fun t' ht' => subset_closure (hmem t' ht')) hbd hγt _ (hp' ▸ hp)
    rw [ha, zero_mul, zero_smul, zero_add] at h0
    have h1 : 0 < 1 - s * σ := by linarith [(hlam s hs).2]
    have hb : b = 0 := by
      rcases smul_eq_zero.1 h0 with h | h
      · exact (mul_eq_zero.1 h).resolve_right h1.ne'
      · exact absurd h (hγ' t ht)
    rw [ha, hb]
    rfl
  · intro t ht
    rw [hder 0 ⟨le_rfl, zero_le_one⟩ t ht]
    simp only [zero_mul, one_mul, zero_smul, add_zero]
    exact hC.add_smul_sub_mem_interior (hmem t ht) hp ⟨hσ0, by linarith⟩
