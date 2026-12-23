/-
The norm of a smooth map of two variables that vanishes on an edge of its domain.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The norm of a map that vanishes on an edge

A map `f (u, t)`, smooth for `u` in an interval and `0 ≤ t ≤ δ`, which vanishes for `t = 0` is
`t` times a smooth map, so that its norm is smooth up to the edge `t = 0` wherever the derivative
in `t` does not vanish there.

## Main results

* `EdgeNorm.exists_contDiffOn_smul`: the division by `t`.
* `EdgeNorm.contDiffWithinAt_norm`: the norm is smooth up to the edge.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace EdgeNorm

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {K : Set ℝ} {δ : ℝ} {f : ℝ × ℝ → G}

/-- A smooth map which vanishes for `t = 0` is `t` times a smooth map. -/
theorem exists_contDiffOn_smul (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ ∞ f (K ×ˢ Icc 0 δ)) (h0 : ∀ u ∈ K, f (u, 0) = 0) :
    ∃ W : ℝ × ℝ → G, ContDiffOn ℝ ∞ W (K ×ˢ Icc 0 δ) ∧ ∀ q ∈ K ×ˢ Icc 0 δ, f q = q.2 • W q := by
  set D : Set (ℝ × ℝ) := K ×ˢ Icc 0 δ with hD
  have hDu : UniqueDiffOn ℝ D := hKu.prod (uniqueDiffOn_Icc hδ)
  have hmem : ∀ q ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, (q.1, s * q.2) ∈ D := fun q hq s hs =>
    ⟨hq.1, mul_nonneg hs.1 hq.2.1, (mul_le_of_le_one_left hq.2.1 hs.2).trans hq.2.2⟩
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f D) D := hf.fderivWithin hDu (by simp)
  refine ⟨fun q => ∫ s in (0 : ℝ)..1, fderivWithin ℝ f D (q.1, s * q.2) (0, 1), ?_, fun q hq => ?_⟩
  · refine contDiffOn_intervalIntegral_of_convex (hK.prod (convex_Icc 0 δ)) hDu
      (ψ := fun (q : ℝ × ℝ) (s : ℝ) => fderivWithin ℝ f D (q.1, s * q.2) (0, 1)) ?_
    have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2 * z.1.2) := by fun_prop
    exact (h1.comp h2.contDiffOn fun z hz => hmem _ hz.1 _ hz.2).clm_apply contDiffOn_const
  · have hline : ContinuousOn (fun s : ℝ => (q.1, s * q.2)) (Icc (0 : ℝ) 1) := by fun_prop
    have hmaps : MapsTo (fun s : ℝ => (q.1, s * q.2)) (Icc (0 : ℝ) 1) D := hmem q hq
    have hcont : ContinuousOn (fun s : ℝ => f (q.1, s * q.2)) (Icc (0 : ℝ) 1) :=
      hf.continuousOn.comp hline hmaps
    have hcd : ContinuousOn (fun s : ℝ => fderivWithin ℝ f D (q.1, s * q.2)) (Icc (0 : ℝ) 1) :=
      h1.continuousOn.comp hline hmaps
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (q.1, s * q.2))
        (q.2 • fderivWithin ℝ f D (q.1, s * q.2) (0, 1)) (Ioi s) s := by
      intro s hs
      have h3 : HasDerivAt (fun s : ℝ => (q.1, s * q.2)) ((0 : ℝ), q.2) s := by
        exact HasDerivAt.prodMk (hasDerivAt_const s q.1)
          (by simpa using (hasDerivAt_id s).mul_const q.2)
      have h4 := ((hf.differentiableOn (by simp)) _
        (hmem q hq s (Ioo_subset_Icc_self hs))).hasFDerivWithinAt.comp_hasDerivWithinAt s
          (h3.hasDerivWithinAt (s := Ioo 0 1)) fun r hr => hmem q hq r (Ioo_subset_Icc_self hr)
      have h5 := (h4.hasDerivAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivWithinAt (s := Ioi s)
      have e : ((0 : ℝ), q.2) = q.2 • ((0 : ℝ), (1 : ℝ)) := by simp
      rwa [e, map_smul] at h5
    have hint : IntervalIntegrable
        (fun s : ℝ => q.2 • fderivWithin ℝ f D (q.1, s * q.2) (0, 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (hcd.clm_apply continuousOn_const).const_smul _
    have key :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont hderiv hint
    rw [one_mul, zero_mul, h0 _ hq.1, sub_zero, intervalIntegral.integral_smul] at key
    exact key.symm

/-- The norm of a smooth map which vanishes for `t = 0` is smooth up to this edge at the points
where the derivative in `t` does not vanish. -/
theorem contDiffWithinAt_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : ℝ × ℝ → V} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ ∞ f (K ×ˢ Icc 0 δ)) (h0 : ∀ u ∈ K, f (u, 0) = 0) {u₀ : ℝ} (hu₀ : u₀ ∈ K)
    (hne : derivWithin (fun t => f (u₀, t)) (Icc 0 δ) 0 ≠ 0) :
    ContDiffWithinAt ℝ ∞ (fun q => ‖f q‖) (K ×ˢ Icc 0 δ) (u₀, 0) := by
  obtain ⟨W, hW, hfW⟩ := exists_contDiffOn_smul hK hKu hδ hf h0
  have hmem : ((u₀, 0) : ℝ × ℝ) ∈ K ×ˢ Icc (0 : ℝ) δ := ⟨hu₀, le_rfl, hδ.le⟩
  have hW0 : W (u₀, 0) ≠ 0 := by
    intro h
    apply hne
    have h1 : DifferentiableWithinAt ℝ (fun t : ℝ => W (u₀, t)) (Icc 0 δ) 0 :=
      ((hW.differentiableOn (by simp)) _ hmem).comp (0 : ℝ) (by fun_prop) fun t ht => ⟨hu₀, ht⟩
    have h2 := (hasDerivWithinAt_id (0 : ℝ) (Icc 0 δ)).smul h1.hasDerivWithinAt
    rw [id, zero_smul, zero_add, one_smul, h] at h2
    have h3 : HasDerivWithinAt (fun t => f (u₀, t)) 0 (Icc 0 δ) 0 :=
      h2.congr (fun t ht => hfW (u₀, t) ⟨hu₀, ht⟩) (hfW (u₀, 0) hmem)
    exact h3.derivWithin (uniqueDiffOn_Icc hδ 0 ⟨le_rfl, hδ.le⟩)
  have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => q.2 * ‖W q‖) (K ×ˢ Icc 0 δ) (u₀, 0) :=
    contDiff_snd.contDiffWithinAt.mul ((contDiffAt_norm ℝ hW0).comp_contDiffWithinAt _ (hW _ hmem))
  have e : ∀ q ∈ K ×ˢ Icc (0 : ℝ) δ, ‖f q‖ = q.2 * ‖W q‖ := fun q hq => by
    rw [hfW q hq, norm_smul, Real.norm_of_nonneg hq.2.1]
  exact h1.congr e (e _ hmem)

end EdgeNorm
